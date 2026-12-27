import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2296210 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359011) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 16644882534) (lf 123705863954585) (lf 123705863954585)) (lf 11732412989545260630046) (lf 106390194929469984315408416)) (node (node (lf 24740957888517) (lf 3342675) (lf 24740957888517) (lf 24740957888517)) (lf 127005875364007) (lf 99135754527527676485877828) (lf 136905372803241)) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 101553901350691461298487312) (lf 111225898279995991999184944)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 6241869851) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (lf 2886000675) (lf 140200551833775) (lf 876643)) (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (lf 97318121824393) (lf 8560262142083443769480) (lf 7584194667)) (node (node (lf 47832447049751) (lf 16107233392) (lf 47832447049751) (lf 47832447049751)) (lf 26941189365801) (lf 12470404365078690807826) (lf 1085498367650955440)) (node (node (lf 85837127663780156267462668) (lf 12482797626) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 104465886920854) (lf 12839366271999406604316) (lf 70927023841377))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (lf 3557105701) (lf 1614019) (lf 108203214782563847118798886)) (node (node (lf 11879456909) (lf 3359083) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 5436448781) (lf 132507057627309)) (node (node (lf 13745439023113) (lf 138548666662936) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 122060287959238) (lf 2072789)) (node (node (lf 2214846487) (lf 14362894422) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239321546787) (lf 98531217785703672605851654) (lf 7047274569)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 663631) (lf 140203907735783)) (node (node (lf 119307280507017) (lf 126455112319016) (lf 119307280507017) (lf 119307280507017)) (lf 3959840803) (lf 136903762043081) (lf 8523833451)) (node (node (lf 14966579355) (lf 2031823) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 1843297) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 138554572243056) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 123710025179297)) (node (node (lf 86321394720901) (lf 3473751) (lf 86321394720901) (lf 86321394720901)) (lf 31338833174565) (lf 99135754527527676485861384) (lf 1080992019110232232)) (node (node (lf 117110136316053) (lf 3211649) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 65425170161703) (lf 6107586587) (lf 115457138711704186634747966))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (lf 11476983971) (lf 106115691421873) (lf 7315431461)) (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 7315742765)) (node (node (lf 100615582834835) (lf 17046757502) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672361) (lf 14832803989) (lf 974931)) (node (node (lf 121506572230797) (lf 16644522042) (lf 121506572230797) (lf 121506572230797)) (lf 31339772715033) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 3557072901) (lf 4899512325) (lf 131407277777095)) (node (node (lf 11879587985) (lf 3244399) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 7315628109) (lf 69826572574827)) (node (node (lf 48932092846101) (lf 12886179868) (lf 48932092846101) (lf 48932092846101)) (lf 106114751733905) (lf 1777753) (lf 8523800679)) (node (node (lf 4228112411) (lf 2031683) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 92919001325701) (lf 92919001325701)) (lf 56628540153895) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (lf 130303739076749) (lf 1712335) (lf 131407411994799)) (node (node (lf 7969714099905612644488) (lf 139649252048936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 123709622493337) (lf 8255135803)) (node (node (lf 8191210140627843104918) (lf 16107864176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 53332690051105) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 140200686117047) (lf 123709622460577)) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (lf 57728186064937) (lf 119310502125705) (lf 7449976939)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 981886983952621714) (lf 109963377180726) (lf 981886983952621714) (lf 981886983952621714)) (lf 93696104730989123407855638) (lf 14967070875) (lf 115457101795695841518534718))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (lf 2751766563) (lf 106115624304800) (lf 1603338648525766692)) (node (node (lf 2214731785) (lf 3506533) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 1794243) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 11216124826914795126800) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 121508719730829) (lf 15033958496) (lf 121508719730829) (lf 121508719730829)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3260675))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 117111478853765) (lf 130857454854342)) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 14027432133) (lf 69826438324327)) (node (node (lf 84628054252196339615170568) (lf 16644276252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8855234388183685070992) (lf 53332287234073) (lf 7986798647)) (node (node (lf 6375858207) (lf 14228717640) (lf 6375858207) (lf 6375858207)) (lf 33538661785629) (lf 140202833862871) (lf 3244303))) (node (node (node (lf 110511187435657) (lf 3293515) (lf 110511187435657) (lf 110511187435657)) (lf 88859811084653856798556166) (lf 40136939708425) (lf 62129453998121)) (node (node (lf 29138736029701) (lf 3416479) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 972865490711117960) (lf 14228488236) (lf 972865490711117960) (lf 972865490711117960)) (lf 11363464596172608782356) (lf 136904298930377) (lf 68726792364093)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 53332555735073) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3326251) (lf 873787397950718084) (lf 873787397950718084)) (lf 8264866511433774596240) (lf 105015911309471) (lf 1013431976714698912)) (node (node (lf 1187975) (lf 3277151) (lf 1187975) (lf 1187975)) (lf 89464347826477860678582280) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 30238650343447) (lf 1736711) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 51129505521677) (lf 131953610063926) (lf 51129505521677) (lf 51129505521677)) (lf 104465886920854) (lf 68725987057741) (lf 17114579134))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 565315) (lf 61029942616135)) (node (node (lf 5436088337) (lf 3424615) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 1679437) (lf 8389500973)) (node (node (lf 6715326495144419672198) (lf 14228324376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030849705) (lf 122610110881991) (lf 13651140118577370775602)) (node (node (lf 8117414157133615939724) (lf 17047224446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466222637226) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (lf 810740302977712260) (lf 954875284410613892) (lf 1071984270166769830)) (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (lf 26941055131685) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 84122774184073) (lf 12886278184) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 136903762043093) (lf 8523849851)) (node (node (lf 12819112095) (lf 1736911) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 140202699579551) (lf 3358995))) (node (node (node (lf 7379382255801213173892) (lf 3244369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059377319) (lf 44535120437257) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 53331750363153) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 138550008840236) (lf 32437539397651) (lf 32437539397651)) (lf 12685058213) (lf 9150593986187843240136) (lf 14020088513050138345532)) (node (node (lf 53328528744465) (lf 139652339056726) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705583) (lf 106389051217826615441096736) (lf 3490077))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 138553901154406) (lf 123708011454623) (lf 123708011454623)) (lf 11732696719070832476190) (lf 123710025212121)) (node (node (lf 42334217805837) (lf 3359063) (lf 42334217805837) (lf 42334217805837)) (lf 8486285992611741450374) (lf 99135164195684672269221896) (lf 132506789159081)) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 123709085556937) (lf 111225344864161882050265136)) (node (node (lf 102815008792731) (lf 16644472884) (lf 102815008792731) (lf 102815008792731)) (lf 65425170178103) (lf 6376087635) (lf 70927023595583))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (lf 87650737709102135901454371) (lf 140200551833759) (lf 811043)) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (lf 128104984289447) (lf 8560262142083443753096) (lf 68727060930667)) (node (node (lf 84023517438318590189256710) (lf 2031623) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695688749) (lf 14832836821) (lf 1085497268139327664)) (node (node (lf 85837127663781805736230924) (lf 14228602938) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 104465886920854) (lf 123709890978005) (lf 70927023743073))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (lf 2751766533) (lf 1630403) (lf 108202919607636519910162470)) (node (node (lf 10805715081) (lf 3441003) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318601250) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 31337759301653) (lf 139648178307096) (lf 31337759301653) (lf 31337759301653)) (lf 106114751766673) (lf 122060287959190) (lf 2072757)) (node (node (lf 4228128799) (lf 15435874371) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 69825498701915) (lf 3178761))) (node (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613411) (lf 98531217821735768159698950) (lf 7047274537)) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 647239) (lf 132507192058031)) (node (node (lf 88520954912905) (lf 131952670539816) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 119311441666201) (lf 8523833435)) (node (node (lf 12819095703) (lf 14363033686) (lf 12819095703) (lf 12819095703)) (lf 103916399599773) (lf 53332690051161) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 16913465468) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 123710025113761)) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 119311039013063) (lf 1117020816129196200)) (node (node (lf 117108525670533) (lf 3244417) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 120409073868947) (lf 12886392886) (lf 120409073868947) (lf 120409073868947)) (lf 65424633159703) (lf 104576584825608357357961242) (lf 115457138711704186634616894))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (lf 93469629776035) (lf 106115691421857) (lf 1603340847951921220)) (node (node (lf 1140957193) (lf 3391845) (lf 1140957193) (lf 1140957193)) (lf 1044928033423917192) (lf 1679555) (lf 8389533805)) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672337) (lf 990910679573102740) (lf 974899)) (node (node (lf 121508719730843) (lf 139650460008506) (lf 121508719730843) (lf 121508719730843)) (lf 31339638497305) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (lf 95119098552483) (lf 11953832472922519257092) (lf 131407277777063)) (node (node (lf 14027071633) (lf 3285391) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 6241755149) (lf 69826572574823)) (node (node (lf 84626873552489231146975240) (lf 14228357148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132504104607913) (lf 53332287348809) (lf 8523800663)) (node (node (lf 6375596059) (lf 2031811) (lf 6375596059) (lf 6375596059)) (lf 33539064438813) (lf 105784551419033653416149022) (lf 3244301))) (node (node (node (lf 110511187370117) (lf 3195211) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137507) (lf 8486466157489704943750) (lf 7584161865)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 130304812884109) (lf 1695943) (lf 140203773452463)) (node (node (lf 972865490711134356) (lf 98967589650476) (lf 972865490711134356) (lf 972865490711134356)) (lf 33538661720085) (lf 136903762026697) (lf 2072701)) (node (node (lf 1318945) (lf 2031828) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 70925010329681) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 140200686117039) (lf 1013431976714764496)) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (lf 89464347826477860678582308) (lf 128106595147913) (lf 7315742763)) (node (node (lf 17044108140563) (lf 12214255623) (lf 17044108140563) (lf 17044108140563)) (lf 12819226795) (lf 132505178546321) (lf 132507057856721)) (node (node (lf 1286173) (lf 14228570166) (lf 1286173) (lf 1286173)) (lf 93696104703966975552176150) (lf 1810525) (lf 140203773386943))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (lf 29140078338083) (lf 869299194305052832) (lf 1603340847549022244)) (node (node (lf 3288473609) (lf 3539301) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 1925315) (lf 68727060930605)) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 103367511432038939215151126) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 16107700336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178115550791936065562) (lf 121510330736797) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 3260741) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063557) (lf 117111747289221) (lf 130857454854310)) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 14832771277) (lf 69826438291503)) (node (node (lf 84628054252200188107210760) (lf 94569274638376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691421747) (lf 1549291054346862616) (lf 7986667575)) (node (node (lf 86441664369572614550798358) (lf 131954818023496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 123710025162911) (lf 3260687))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 110512261177481) (lf 110512261177481)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 136905372803303)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488486540) (lf 53331750395977) (lf 1974385)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 123709622395033) (lf 14020102025499227553884)) (node (node (lf 18143888220177) (lf 131955757547606) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148527) (lf 70925010313249) (lf 3293467)))) (node (node (node (node (lf 1089541) (lf 3440941) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 140200551866551) (lf 1013431976446263456)) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (lf 89464347826477860678565896) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 47830836387863) (lf 1736839) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 8855378520966094717072) (lf 1085498367919587536)) (node (node (lf 85835946946058649289785356) (lf 16644489270) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12752183462) (lf 53332555702301) (lf 140203706269886))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (lf 24741763391493) (lf 581699) (lf 65428391780423)) (node (node (lf 5436219409) (lf 3457383) (lf 5436219409) (lf 5436219409)) (lf 32438747488291) (lf 5436448837) (lf 7315497005)) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607919) (lf 122610110881943) (lf 2072825)) (node (node (lf 8117414155484147122316) (lf 13422362691) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (lf 810742502000967812) (lf 1630279) (lf 130857387475110)) (node (node (lf 5570256915) (lf 3539313) (lf 5570256915) (lf 5570256915)) (lf 59926672416811) (lf 15906611405) (lf 132507192090855)) (node (node (lf 119307280507029) (lf 109962437656616) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 119311441764505) (lf 8389615723)) (node (node (lf 14966595743) (lf 14362992726) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 8265145767599913156766) (lf 3391763))) (node (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005338443943) (lf 57730333745221) (lf 136904835915945)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 62128917192721) (lf 70926084186161)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 8265118743802991411352) (lf 14020102025498287898684)) (node (node (lf 10625473221738958618640) (lf 16644833376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705567) (lf 106390194929471084095537184) (lf 3522845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405495) (lf 123710025212113)) (node (node (lf 9887797112474236461060) (lf 3408215) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486322024707295297670) (lf 99135754527523827993837576) (lf 136904835670185)) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 132505178579145) (lf 111225898279995991730552880)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 8255168603) (lf 69826438225983))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (lf 11208532131) (lf 9371810785588483047582) (lf 7181492323)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (lf 128104984289417) (lf 745549) (lf 62129722712109)) (node (node (lf 84023517546408279781031942) (lf 2031751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695688745) (lf 14564368533) (lf 1007735)) (node (node (lf 88521223397517) (lf 117660227125306) (lf 88521223397517) (lf 88521223397517)) (lf 31339772813353) (lf 139103322218715) (lf 70926889525345))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (lf 3557138469) (lf 1613893) (lf 108203214755541699262988326)) (node (node (lf 11879456905) (lf 3457387) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 7315497029) (lf 1957999)) (node (node (lf 31338296188949) (lf 100066027552796) (lf 31338296188949) (lf 31338296188949)) (lf 132504104607917) (lf 118761685827734) (lf 1745077)) (node (node (lf 6375612447) (lf 16107044931) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 92918464454789) (lf 3490121) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 84672462880915) (lf 3252619) (lf 84672462880915) (lf 84672462880915)) (lf 130304812884139) (lf 778319) (lf 140203907735727)) (node (node (lf 119307817394313) (lf 16644374568) (lf 119307817394313) (lf 119307817394313)) (lf 33538930286629) (lf 136903762043033) (lf 8523833403)) (node (node (lf 14966579351) (lf 15034122336) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 53332690051153) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 17047683198) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 123709890961617)) (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 128107132035271) (lf 1117024664621220008)) (node (node (lf 6641530511650192507012) (lf 3277185) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 981871590655615122) (lf 12214362166) (lf 981871590655615122) (lf 981871590655615122)) (lf 93694038668630720082395158) (lf 14967087323) (lf 115457138711704186097745982))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 869299194305052832) (lf 1603340847951921188)) (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (lf 1044931881915957384) (lf 1794253) (lf 7584194637)) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (lf 62125695639569) (lf 1761367) (lf 1007715)) (node (node (lf 121506572181645) (lf 1736896) (lf 121506572181645) (lf 121506572181645)) (lf 1531963) (lf 123709890928845) (lf 3227907))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (lf 99517145063587) (lf 117111747322053) (lf 128108608413863)) (node (node (lf 14027202705) (lf 3309935) (lf 14027202705) (lf 14027202705)) (lf 129205167038635) (lf 7315496973) (lf 62129856897071)) (node (node (lf 84628054144109948558278664) (lf 117658213859356) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132503030800529) (lf 53332287348761) (lf 8523800631)) (node (node (lf 4228112407) (lf 16912449603) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 110512261111941) (lf 3244363) (lf 110512261111941) (lf 110512261111941)) (lf 56628540203047) (lf 1646665) (lf 7584161833)) (node (node (lf 29139004465171) (lf 3375485) (lf 29139004465171) (lf 29139004465171)) (lf 6936768500368374268044) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 972861642219094152) (lf 100067101294636) (lf 972861642219094152) (lf 972861642219094152)) (lf 93089501971846011145191444) (lf 119311307448473) (lf 70926889607261)) (node (node (lf 18144022470681) (lf 16913170556) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472861) (lf 53332555800657) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 140200686117023) (lf 8302034753247350751392)) (node (node (lf 918828892453707908) (lf 3277149) (lf 918828892453707908) (lf 918828892453707908)) (lf 89464347790445215167578120) (lf 114912455598217) (lf 7449960491)) (node (node (lf 30238247673875) (lf 12214919222) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 132506252353681) (lf 132507057856689)) (node (node (lf 15944730714125) (lf 117659958689846) (lf 15944730714125) (lf 15944730714125)) (lf 93696104730988573316399126) (lf 68725987057755) (lf 17114710238))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (lf 3020202019) (lf 106115624206496) (lf 1603340847951675428)) (node (node (lf 5435957257) (lf 3359079) (lf 5435957257) (lf 5435957257)) (lf 58827026571307) (lf 1925339) (lf 62129722466349)) (node (node (lf 118209782145171) (lf 12886147096) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 2031808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124557991190806554) (lf 139103053652125) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3342661) (lf 40133852209157) (lf 40133852209157)) (lf 810742502202319010) (lf 954875284611965122) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 1053944579064422562) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107194376) (lf 98967321215016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959857203) (lf 123709622509781) (lf 16712016089)) (node (node (lf 10805829787) (lf 16644636744) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 3457357) (lf 110512261243017) (lf 110512261243017)) (lf 100616656707747) (lf 57729259986953) (lf 132506789404873)) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8707709976289488437388) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 17044376608787) (lf 131952938975276) (lf 17044376608787) (lf 17044376608787)) (lf 11363464594523139899412) (lf 136904298930329) (lf 14020102025499227553852)) (node (node (lf 53328528777241) (lf 16644751446) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 70925010280529) (lf 3326235)))) (node (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (lf 2617548835) (lf 140200551866543) (lf 1013430876934635680)) (node (node (lf 1433745) (lf 3375457) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715651750) (lf 6107619411) (lf 1085498367919587504)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12752183446) (lf 68725987057693) (lf 140203706269886))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (lf 3020234789) (lf 680003) (lf 65427854647335)) (node (node (lf 9731940489) (lf 3506535) (lf 9731940489) (lf 9731940489)) (lf 58827831894059) (lf 6241787981) (lf 132507057873069)) (node (node (lf 7896026205551422750854) (lf 131951596797976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 119311441649815) (lf 2040021)) (node (node (lf 8117414157133615890572) (lf 1736771) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (lf 810742502202318980) (lf 56630687899719) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 3359091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307651620) (lf 14832738445) (lf 140203907735787)) (node (node (lf 88520954929289) (lf 14228455464) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 136904298930391) (lf 8389615707)) (node (node (lf 10671579287) (lf 16107823216) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 9371954918371161129118) (lf 3178773))) (node (node (node (lf 1155085) (lf 3227987) (lf 1155085) (lf 1155085)) (lf 127005875314855) (lf 48933166948361) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 32437673615379) (lf 12886376500) (lf 32437673615379) (lf 32437673615379)) (lf 1499191) (lf 6376104027) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 139653010145376) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 106390194929471084095471648) (lf 3359007))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 16644964464) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 123710025179345)) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 99135754527527676485877768) (lf 1117024664621465800)) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 114912724066449) (lf 111225898279994892218925104)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 6376087579) (lf 115457138711704186634747998))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (lf 11476967587) (lf 9371806279240076607646) (lf 6913024035)) (node (node (lf 927837191354318982) (lf 3539297) (lf 927837191354318982) (lf 927837191354318982)) (lf 792726454291169416) (lf 876621) (lf 8389501035)) (node (node (lf 87421443301523) (lf 16912539772) (lf 87421443301523) (lf 87421443301523)) (lf 26941055115281) (lf 121510330671253) (lf 974947)) (node (node (lf 86322065875085) (lf 131953878499386) (lf 86322065875085) (lf 86322065875085)) (lf 31339772813337) (lf 123709890977949) (lf 1729453183866896480))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (lf 3020201989) (lf 5167980613) (lf 108203214782563297027211302)) (node (node (lf 14026940553) (lf 3211631) (lf 14026940553) (lf 14026940553)) (lf 129204361732267) (lf 5167947789) (lf 62129856929895)) (node (node (lf 48929945329673) (lf 102265050841116) (lf 48929945329673) (lf 48929945329673)) (lf 132503030833297) (lf 122060220711062) (lf 138555109834932)) (node (node (lf 2080595991) (lf 16107724912) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 69825498701855) (lf 3227913))) (node (node (node (lf 110510650499205) (lf 3539273) (lf 110510650499205) (lf 110510650499205)) (lf 56628003282983) (lf 7896134315035445444742) (lf 62129454243881)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 130304812884133) (lf 909391) (lf 140203773485287)) (node (node (lf 720660063086346376) (lf 138549740404776) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538930286613) (lf 123709622493385) (lf 8255266875)) (node (node (lf 14966841503) (lf 15436775526) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 70925010329693) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 106115691372703) (lf 123709890896033)) (node (node (lf 112711552868493) (lf 3211609) (lf 112711552868493) (lf 112711552868493)) (lf 57728185999399) (lf 128107668906183) (lf 1925227)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 132506252353737) (lf 132507192074449)) (node (node (lf 981886983952629915) (lf 13087719478) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104730989123407855654) (lf 14832853147) (lf 115457138711701987074490430))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 106115624304816) (lf 13134568226422138634276)) (node (node (lf 5435957261) (lf 3457381) (lf 5435957261) (lf 5435957261)) (lf 1044931881915941000) (lf 1925325) (lf 7584194605)) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (lf 11215841098488869093392) (lf 48934106587207) (lf 1007699)) (node (node (lf 121508719730837) (lf 14362869846) (lf 121508719730837) (lf 121508719730837)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (lf 99517413531813) (lf 112713432342661) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 100344827939109294114897932) (lf 69826572574767)) (node (node (lf 84628054252200188107210772) (lf 131951865233436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132504104607889) (lf 48934106505241) (lf 7986798679)) (node (node (lf 6375596055) (lf 17047249022) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 92919001391241) (lf 3260747) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 44535120453701) (lf 7047028777)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 1958095) (lf 9372026984762365821102)) (node (node (lf 972865490711134344) (lf 12886310956) (lf 972865490711134344) (lf 972865490711134344)) (lf 11363464596172608782372) (lf 136903762026649) (lf 70926889492573)) (node (node (lf 53328528793629) (lf 17047388286) (lf 53328528793629) (lf 53328528793629)) (lf 9298010295745849426076) (lf 70925010313305) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 105015911309487) (lf 1013431976714764448)) (node (node (lf 9961593105864873607174) (lf 3211615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347826474012186542088) (lf 119311039013001) (lf 109412288176133265261609002)) (node (node (lf 47830433718291) (lf 13422362631) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 8855446076609906966728) (lf 132507057660081)) (node (node (lf 51129237069845) (lf 126456051843126) (lf 51129237069845) (lf 51129237069845)) (lf 105015642742935) (lf 68725718605853) (lf 17114710206))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (lf 3557072931) (lf 106115489988768) (lf 1892455)) (node (node (lf 3288604689) (lf 3408231) (lf 3288604689) (lf 3288604689)) (lf 32438613270563) (lf 1053962173398220994) (lf 8389501005)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 103367511432038939215052822) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 16913006716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3326211))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (lf 774711505958748292) (lf 918844288368394372) (lf 127558852591782)) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 14832738501) (lf 110621361578709332567638062)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 119311441764553) (lf 16712007896)) (node (node (lf 10805829783) (lf 1736783) (lf 10805829783) (lf 10805829783)) (lf 68723570745373) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 57729796874309) (lf 132506789404841)) (node (node (lf 86321931657363) (lf 3506557) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 62128917192777) (lf 62129856913489)) (node (node (lf 32437673631771) (lf 16644407340) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608667668) (lf 136903761928345) (lf 14020102025499227422780)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 106390194929471084095537232) (lf 3375389)))) (node (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (lf 2885984291) (lf 140200551866527) (lf 843875)) (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (lf 128104447402149) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 47832446984211) (lf 16107044871) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 5839151123) (lf 1085498367919390896)) (node (node (lf 85837127663781805736280076) (lf 139650191573046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12282282134) (lf 68725718491165) (lf 70927023841393))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 811075) (lf 108203214782563847118798918)) (node (node (lf 10805715085) (lf 3539303) (lf 10805715085) (lf 10805715085)) (lf 10994520702001000833058) (lf 7315529805) (lf 139104396091565)) (node (node (lf 1253401) (lf 16644243480) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 122609976533143) (lf 2039989)) (node (node (lf 1302559) (lf 1736899) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 1826911) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1368103) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 90673421238057828838834188) (lf 8707854109071898083468) (lf 132507192090799)) (node (node (lf 119307817394327) (lf 117659019165736) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 123709622509721) (lf 8389615675)) (node (node (lf 12819095707) (lf 2031695) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 24740957921293) (lf 3277139) (lf 24740957921293) (lf 24740957921293)) (lf 127005875298467) (lf 57729259970569) (lf 136905372803273)) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 101553901283135817486237712) (lf 111225898279995991999184976)) (node (node (lf 50031738740763) (lf 14228553780) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930791) (lf 6241869907) (lf 139104060407996)) (node (node (lf 106113677910169) (lf 131956831289446) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672799) (lf 106390194929471083827036192) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2296210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e961a480a695d713dc38345bd84f61bac32945b98b7a12b42dc482b90562bac3bb4ba3822216fc2a14ba18d360b4a5cfc24b05920bb25cec24b04ee0b241154b9b84f61b8c3294b99869a2e5e03982ac972b0d541e4837497271b8433a865297231d643d0878a8f5323a43d4800490a323944284b8f8e7a26b25c6c11d02a12e2e03a82ac8f8f23943e34b89935a1cf44da4b878dc219420b1c35301de2dda03bc0c3005a058c03b4b85940a1d444cf4b8393f21d4c4cf4b81867a10ba5bfc8b511d92df645a880896f71d7c5bcc59d0eed21ce43984a896ef0dc43f1814a96eb0904336829a9683187c3318b1b168218b25b9c1550fc60dc25b8c35307252dbe27c8486953b0e7c1ce831715392db62a184910a8d2ac61e48ab096d71cc439a877916d322bc3164b678ae21d5a5b2c35316292d8e08c811514612d861208b5f86a60dca51ec3c914792a5e12f839e901f2a5c4074b5d8eea2d6e537870696b309d45394b57823a1d4c1c843b783060eda5aac20b15452d4e22e8644955f0d0c19980a690430cbc4108096915f2abc4574b378aa22cda3f5c6ab0ee91f9647387e48f831f043f547cf8f9e025a1b6c35504820eac1b68b518fc605525a7c45d169b187c31f4b4b94560dd25a4c3f1086906460f081908f7b1ef44074b47825603925a2c27d07352036473880c968704d41cf486d90da12a25a0c8ab10152cfe0988544967b014414d4b3b82620e7259cc3f107352cde0fa805d02a92cd618f842c966705741534b318d061c8a597c5730a052cb613a839a912b08ec14d486f912a1ece25487b310dd2cae13283f3071d0b56188822905a91fa645287e88f7720ac41687bb0f7a23cc4578b298ef21cb43164b27878a0d5452a4b258ce213dc2434b2382620e7a590c75104d20e3a562c75f0f3e0fdc3a68ac50ee92c7e04e8343084e10d2525c3e9085e10dc20a8a4a963b18b439687749637198c1348292963309a43348296962f10d42ea8afe90d313d427d84a9010a21a447487c8910723f4441425d880a0eea12ac2550016097258ac3d306dd2c4e108834908692c463e988cb108d2c3e0ed87dd8192029a07ac00501ea1ea447487dc961b17543cd4a478c2618740ed8a4696171b6c3284b098b9a1502583c12d014d2c1610a861c96072bc4531ca63107d23ee47d88fd104d0ce619c80a6960309f432b406b80d6114424f4aff869e0cec0534afd81920c3c0534afb82622ad257cc6cb0b8a1e3257bc61f0c592bd627d870695e711ac33e846695e31d643ba4aef86aa0f241ba8aed947e1dd2575c8e711e51e3e12f827d1402187c3a486408f1b1e3c392878c95d31d941d74ae78e561cc43c54ae594560dba571c24113050826103820913612b8618c830f05592b7e19e8ace95bb1d341fb839088331fe4053818308320eea3fcc2c50ff12b6e18b82ac95b31b2c37f4ad790d612a23fcc41707711efe3df87f895ab107420f80a695a717443cc4ad1849608aa567c24b054d2b3616483be9547101c5514acb8b8a1e2a55bc1d507760efc0ec8ab695931d0c5054ac78d0a2ae2281c5030c392b163c58ac394d623b2560c413082a029a55fc2ad044a0aba55ec40507392aee13c80a6957315dc3ab4ab78626029a55ac4650a892ace3ac86b90ee92ac63af8776952b0b8454a8774955f236447a4aad84ea0e7a555c73b136d2aa62088796954f1104221849e954b28ac3184aa38812029a54dc27915352a8613a8398953f0c3454ec1d9014d2a6e206839895330cdc13c82ac952f1ef441647fb8f821fea54ac8f5103b236440e4a93866e029a548c8d3115723c44554a8f855e0ab4112825a951b128424f84d108b12a2e1ea859d03452a2623286568fdb23ac3f6496f92de0cf41a089b292df25bc1a58974950f15b407d816c902723ac40949bf937e0062542c91b13b2029a541c5770ada27aa456c8e711592a061a5872094ff28d44044a7d83c2063253dc3f70f1529e60a78833906623f43f046cd8d9a1b1c53bc09709521f3c475886a94eb07943cc4a7387360e7c0f1813a914722944514a718bf623be47788f1113d29be51c88d294db29ac46848b991ce22e241ec7c1107929ae47e88fa94d30774071813894cf16fc3c34a65920220de4738836910f2404418c8e7110d20a63e088308fc720a447887e291bb1ce43bb88dd14c723f44764a1f8822287a530ca4513a9297e46e873894bb0d2c0ff84348f87025c03087cd11d21f0a52dc1830775296604682f48faf216c3dcc0970f721f5a52bc59d0bf5295611c836e94a702340674a5187a6293e122836e949b08a41424a4b8416029a524c203148f085c0534a1f882a0d2c50f80a6948b1cf44e84a1f80de287a521c24106dd29061aa877906e228fe50e88f2947b0d541b84a3b85ea0bcc11382d4947323c44774a37915222d647e88b4946b23f441942578012004c12b4a3383460674040817902ee28c600280970f5623ac3e74a2f8346067404381790f961ebe00287ad8f5e1eb2516c62d145720b4514c8d9115d289e1a98370944b04441c84a23800a12a43d688e510d9288625a85ba943f0ab41578225050928763dd882a94371d7c3ba4a198a2a0d343904a1791e220a2410c7cd11d2208250ac3e9041e10ca509c67704fa0ab2259c4b30031284613686cd0c81283e29987370721) (q (ReplayFast.packedGroup 6 0x1afc3bf4b3d801a2cf2615c5c30b8e29da614c05703f20552613c05d0ce20a6a313c2b70c4e088a612c053052d308e193807f05c11f9e3f38154976f1d3413286cf071e2e9e53287888fcf218c3f34b9b89ea29da5b1c695168f0014592c81705812bbe02e8b24918b005c46247ad84ca2bba2c3c5870f592cf600b801511252bce1598a3095df098455b4ad78e761cfc4c24a4d86521c1a50fc707101a23524e7c261045e0a5a271c4e30fae118a4e5c09b06a1271e11e829a93831d341c749bf83ba038c09e498f87c6023417649378dce1a7248ac40507b610b45d98aae921f0cf421648fd86a623641b888f1942e20d2475c41b078123a607d8b4691cf061c5cd48e586ae0d643d748cb91960eea471c065019d0ede1ed833306860eda470c62114bd049e2e185c510e61ecc3ea87b70c46297a072c127031203921dbcaa3076e029a46fc17102ce156c09e48d986a60e4246bc353071d232e0c584b0918b005445248c385e60bb435e8017001a0962460c413143d10661f1841891771d7c57740a5813e029200cc9210031226e487889a912724944494891922a2242452c91b137d222e48e888a909324a442444eb89d62bca221c04f088512de0268a4c88d713ac235446789d6119a234c4eb08d1118e271846288c3138c230445f89c6117a231c43b08c5118621d846088bf10ec22f4017802e12da006c00d096d005600a84b68033271c00c489b926e0062449c9cb003122464c780189117270400c4849939e0062258c4b10031110e2218018895712ac00c4441888200623dbc8490f6d20664248818900f212440347f590921fd2254c89b0951025e44d8096800b226c00247f391361fca3d8c8cb0f61214e46588528a432394290480591ca201242cc8e510b1213e4758ad68f5723ac3d5484b91d6213a3e6c8e90f9920464258810903f212c40f487591ce21d2430c8e710c121c647888708fa323c43e8484191e221023edc8a50fb52206452888a90cb229443247fd91b21ff2267c8d9099d21fe46c88d690fb236445d486391b2218a400c8fd1001162e47e858a844723f411141d391fa074a06ec8fd01b91ce6471873890eb238439c487191be1ce234bc8c30d2d200646086968ffb231434b458b9122162a3edc8930b15148643e85208fb3220429047d590fe1482267c875099d12a643884a88447200411141d38ffa074a06ec7d901b91f463ed80dc812f1f5404b47cd8f9a025a3dac7d1012d00163da80048f631ec400247b78f6e0012519c3cb146511be2a5846e86cf0d9c59e4b1f97562eda0b1c3a702c52ade0218b6290d313844344aa781362c7a435c4e710d502960528ab6951b2a9c54647c380821f0a57cc7a315f128463a88a10973710145d34b998d062e62035c56d00d52bce2218af295bb0d6c56e4273808a09ca137c04504dd09c602282708a4310f429046d789ce1b5a27fc4e109fd1b5627386d48db3139c36c45cb89ca172a225c43908950186020806080bf010402f4463808e118a230c04708c1117e023845e89fb138427e450189c21402092c0430249048e0218122961f19dc5cd4afd89de2bf228dc4ed161d01ee024807a80f3012403c44e989d2146a28cc4e90a31145e27485168277012c09d413d809604f209cc04b027129361888a4c8507013414146ed89de1bb2142c04d0509177627685dc88ab110422a44578882115a377c4ef0ddd177e27685de8bb713b42ed446b888611aa233c44308cd1bc627786f088d3110c2344ba1862a2e8203bc04900ed29a60258a6898431b2c60fc61f0c81307620884349837174430b4c1988ca19423e9c7d3012d2c463c48701064a1e1c38081d1065a2c442004c1784f60c724d2c11d13491eae3d58004982b01941534c1380de2b7a608c269052d303e0888544908b212c4224c0d8762209c41fc8fd107d2a7e0648a9e98171cd43164c09826a0e72603c73506e5297e47e8a5e866b0d1c19a80a6980b0b241dc4a5380e2294a601c2cb04551eb60c080050f5a1fba435c4a90daa21ac47588c689bb0c6c053403380de2eb40b884dd00660252600c5bf0a812ffe09b839c97fb0e6c13c8a4897f7136c26e82f297f3003c02580070092043c0b34bf784a20a9a59ec0e706d62cf40b84bf5809601341cc4bf380ea05c25f8c3e317df0b341dc4bed8dba1e5a5f5c4d309b61c7a5f0c34f0a2a1c7a52dc3dd14b62f824a3c3d50792251a52dc40b07ba296c57f47ff8dc21c72237c5f708de14c20fdc09703f61f3447487fe97d31d643bb440388062c4658880968fa7232c3e94be786a62c825f2c58f0775294e2898a5297c71b0438f4bcd8eb21e2a5dbcbb717991166220845897c3102c2194bdf8cea1b843904bdd83d610ca2ddc1930b752f6e36e8bd98d7a1c7a5ebc12702d52f56407829297a704ac2a1465989de13ac32c4abb873a0e6c0968aba97a32efc1cd4bcf84f20e6a415c75910552f36390872309b61a6425b4bcb840e08542dc4bc98072043a5e3c3f10d8a1e225e2c1e3014d2f0e2c685409783135c269849894cf1b145334bbf881e10340534bbd96d61eec1b74bbb86a629525dcc5d10a812ede220844309312c365608b0c976b0d245494bb3825a0e725d8c4210846029a5d7c13102dd2eb603780ce944312bc5104bab89de13a43904ba98e4e18b25d3c3dd0775) (ReplayFast.packedGroup 6 0x357a426c7a9109a112a6cac6eb08261e5a6c9c12d02dd36460b881d702d9363e318862d098a112a6c6c8050f69362e17e82f90c81362611b87ae9b0f090431a4d7f841635fa6c2c6db1831360e1a582a89b031b6c3294d7f83fa029a6bec411086210bc6a28afc9af71b843ca81e70f2d02d605a80b10bfd35e669689a8961b0d3c57f8711161935de56187889aeb0d0438e451b86920cdc56084310a361e62630c65f18c135ce3558af09ae322bc5784a3184ca09845184d6d8ea204742a7845d1ada14d439b8733072635be67186449adb1d444468889107a21f41c987350c8935ae3398b869ad3163458f4d678e6e14d26b2c0e90f5d0d761ae839298c330ec3658c60974f1d3432b865104be1b145d388d69ac715943ab4c538c56314c2404d618d021d5a6afc75d0eed35763bb8775099216544364d5b8ea209a458c84710c8935661f88bdc9aaf19cc3ab4d5583ca04f26a9c4111552192c1cd4d518b3a2d6a6a7c32916b535363628cce9a9703c44724d498d5609045ba880b142e22ac605cc0b06dd2bde355824115ed351e3888aa89a8b075c1ce4d2b841607f45df8d2a96b72d6c3bd4d438cf62c026a0c72d0ee52c5e20887990c122c5a69fc4110f3214ec1ce4d3d8f3e2bc269dc66d04820a4a15fc2bf100134e636786c914ed29c653887769a6f00b401c82aa9a6b13dc3328ad89a6707d452b4b7f8d5619ac5ae4b4f8d562d3c5bf8af09a631dcc47785f6969b197c3a486cb1699308632f8c20969f1d2c3658b4e9a5f126c222862a8927124c108816e99f733ec29b4d2d8e7a268a695caaf085d34a627b85fe94f329e446c4d118a8a15040f280df0271135e26b8458901b20ec41b8881120234423f2c80d0fca05541b5829a9a4f08e414d4d2588d615842344d238f9a1f240424d218a7a195a68fc7610ec629da68ec5c51856138c22384808e0b0144243448991fe241448188ab10ca21fc31884890e0a08b4028831f054d346e29887330c7d34663b187869a2f22e44808786973713ec5cd4d15823a15345ab87370a65344e454861f116a18fa59bc0ef166d315e1208c569a2314cc3978aca9a1f116c29b4d0d88ba18fa685c6af0e0134261a98a429a0f18fc45e88b9110224042988cbd8e5e333a56cc7a315b12a4e6838cbd177e07f4549842e9a0f082c682c349086d20ce1c9883302a1340e1948c269a03203c6134cff94be209a67ec1f5029d33ee44088bc99f30f041dc83dd031933de43a88f299eb15642a04cf3862e0c643cb45058a0a137a676c31119d933c6124837299df06141dd4ced84520b4a19cc34d06712ff65fe8434977315745dc4ceb83d6185a674c45f10b221b23ebc7d708bd339e208879899cb075c09c4ce390fa20e2670c5ad0a12187266fc5a30b9e185a583cbbf07360e741408b0699731aa465c4cdd8a3a147c5114cdb8236045c518435f847a0ca43578b4086bb0d741af87aa90971b942e88a490c351f16225884b0f892f8e1a3850d17c508ee1d4823a99b30fa421b4a6d8f0e29b437f4c8b87521d4413486410d8a322c1c74cd795e229be537870099ab0d141f4843299a71fd435c8cd1945223d43ba4ccf8e9617143c34ccd8eea332e53786fe939f1aac1208775147e0dba11dc05d0cd21d441348b19139e0e4c14c823b064e2ada664ca3f1561331e1a283e5086d1fd635c8c4e8d270ec406b83af07621a4c0c087f510e53316359832916b9330e09a8ab4998305dc0f6819c8d9b1c1c38084fb09ea1b3265fc4650ca2195c6238319096a1bba65ecbbf086132ee1fa83f30f6929661a18a58997318846274cb7918e1b52655c2f9195532d6368863e96570d6c5954c9586b6046464a4cb38dba1e52658c86d0c461eba640c84f1912320453b4caf8cea209613f865286631f3c04b87ab104a0cc464c4125824a054a656c3f70f1132ae04b8ca9904a0cc23f6c7ed030107261d983af03920602653c1f10232054a652c6c90f1121be2168bff155d168643785a0994710441ce4ca1838e0ec264fc05d090d1ac63588772993b138427285f68463188c1184c79886e31e4218489580a622523d6c38f0f5a0e4264dc05304860a6a64cc29b043a0a6264bc273053132561fa8390992710441cd4c918b7e1e2a462c9d91189323e193829a952f0a5c0888a96991b015c0f9815499170fc43cb4c8987fe0ff43e74231846218b24c6cc8506b6263244bc4e109ce1c120e2c8970b95070e0e181c50f15321e27384e50f0d321621e843f14bd319e3b285c718cd320e3b283f919031b3c3c44c7f92ce31f639d896498f7240c43e863e98f3103c57f4c77802604ea63ac25f073531ce2b886790ead31c6402827298df1b2c3a4878698db1a84635c6210c5931a636486a10e01319e1fd878a98cb1d2c4fa4c638526097c3294c6194da1c02462c00d1189317e21b8431081e2aba62ec53d073d316e42887ca988f311c2a24c5990fa20b262bc61f0cc618b262ac4850c62314e455885e98a328a43164c4f847a18b2626c39b073e078c06f813a989722ac3164c4995221c02623c1370bba1502622c7651595310e3b28c3a98831e1c61fc8870a6130f627c84f318552b2e3a58aca98771d24365878898731d441348663186530de3378296986b14e43ca4c338c3e1912618c25f052d30be3628652985b19e4329477f87d6))) (q (q (ReplayFast.packedGroup 6 0x1d5c2bd850d0a3614f439b81371a8610d41cd8dcd04f2032c053473786962f245d5840d177e0e5c1568657018e1c8c6e587208a370e7c39b85468a1b1cec340834b17922eac3ab853b0a722a6c1ce839f1a86103c5df8dcd0bba031c28680cb096a0abc21b86f10e3a0b9c3614421971e10842b5873f12421a041a58de10eae2f2439e8dd11b9e30d42bd851b08d2260439187211a7e2c5c14282a9055a0b9c017825a962f026c0098abf0272030c2a389dd8f2610d24c0c34b018e032c1568abf183a0a12490ce0b09db1cf44f444218e7e2e3c7058ddf162e260449089dd082210841cd8bfd09da0a8c3ab4b178d020d2c3ab8bc90e7a374458b8dd49c1b28dc31f47398a6a220439c46978d8e0ae434b4d6f886e10bc2098d7e974b1d446b7839496971abc1228b4b1ba513b6208879909da18242ea8ba51839382e39e873b13da1cf42b589d10d56374439f873d1bbe246c4d68dd5084210445548799073a35f40f283c3150a0d245fe8de313ca252c704c55109ee1e946ec4e0787a609141ba4e058c921e5261acb870dc230d42334df39be6029a28dc6810a36368c6f084371b9e032c0618721055a2afc37082849c0316fc2fe4df1809601341cf4dd983ea167430088ef91de1dea210c27908420e6a668c6ab19a237725b3c2a9005e0ab24fec33f00ca26c612882ae8ad736e42b586851c0227f45b389b10eae10442b08dd893fb37c44fe4e018d0a1d5c39e856b13de15842f08db90e7a376420889ac9bb31a1439e87991ba22fd41cd839d0f2e33cc13e81e5014e11ac09d85db00e6002425684b508b21bb4289849c9b73377c6dac73f1bad25e639e8de48ad7377c39f856b1bad25ae4b58985078a25e24b5c3c9079a25aa57ccaf9073915ae39e856b13592be612e865981c636d22b5c6850e761cf46ff87810ad638046ec8db904fa2c041cd804f0cb22be41a48bbe9b7327b44f48c6113cd2be63c08dd91c021a143ab85610a921cf42488db904be278c4f48af913cd36e65e48db89c0701cc5df4dd98d0a0d2c5e48bab1bb20e6c5cc8bbe9bb30d2c248868517562f2413c8dcd0a263762700c73b0e7a1e844f64dff8d0a37f65b38dfb8e7a27926fcc40507ba0e741cd82791b7a0d2405381dd04b931863a486cb0d56197c630870107e223441cd88b504be3712533c4651832299c2a04df78f0a17f26fac27d14e51246342875704fa350c24882ac9be72ec453a839c98c31d643558c609be31a145b34def87ee31126f6c6ab19ad379e3558d711bb936f61ee8d7f08592be6365874b1b8a32f445c811112020e741f88af89b730ab40398bd0933f097c43e8dc4930f261c1d3899e8df30c4c169456b8d0a377c3ab856b0df21cfc6ea4bc98092013415646f98d0a1d5c2b08db9063e1be46968ded17111cde13e8d248df3379c3af86850eae15ac39b85610ae215246ef8db9045a0c7c4ec891b13ca278c6df89ad1bc60f2454989ef07d21e842e2897115661ae447688f7117629ac4518145199e17fc36286f909e21c844f447379bce1a143ab85710ad636e46de82ab13ca1d5c2b0856b045a0c7c6f787371a5a37b44d647378e5e1cdc3ab856b0ed636fc4a589ad07aa2f242ce8dad06ea1e843d28a1d13de27a447984110f3237843bc839d03ca2a1434f85130e4537be116831f13c636fc4f3894b0e9e187c6d689ad1bda34b43af8b9506aa33fa6f6c73f080a0e6c1ce8435085e08940eb813b07b6002412d4deb880a10ba6decdbd0d0a1d5c2b589929b7b1a143ab856b1bbe0e9c6de4de98e7e370a6f3c6850eae15ac6f2c73b13d9378e208839b086a09e46bf4de188261b943cb4ddf8e7a24e26eec6ab1ba5376e3a68c890f9e171c3c54dd38c3e197c3164c218e9230826dccdb90d0a1d5c2b589389b732e2439f873d0d0a0c7c1548db912fe27646e9804d04f237665df80a71a8a10d26ebc73d1bab264c1d3897e9ba70e9c4c94dc78e92371a099cbbf0265370e6e1898a826704cc0534dd189de13b43ca4dcf814e2b0421a81db0f3126064cc83a71301373639187210632372e34c86f09b9328e45594dc78d9623b445a8dc4997b17143658dc5117a22e44408901197a14ca6e2c61f0cbe19026e1c97d074e24d2099c1330739370639e89929b7f1cf46dec73f12fd36ee03a82ae9b731a146dbc073055d2e6e5cd86f910011fc63e987f114ee06043b383b09b6b077409d405581e201540aa42bd90da0af43da4db38b9e1e626d8c27f073d01ee03d816e9b5f05ac016816e9b571934234495992b20eac49a4bc986aa36ba155c67b04fa196439e873f1602194c1cf839b009e0c6c0f180a7055636ac094813100de119c1568577153e2f240b842ab855203141554dab8cf609f439f8b010736194c18d8659009e0e7c0f180a70eae29ce027839f0a7a36ac53982ab055a0024009833f04b536be1e38dad06ea28744798b7b13d936b6077893894e316745384b798eb22de26d5c49108cd341e50b8a3906de1cc43bc4c418e5e1e1a606c45d0e96152c2e28d070e5a1ccc62047dd86aa1d7c6068b1483ab07543ee4da980ba15440aa4da786260c5c1154da587960ec26d1c411085d3686120835901d60dca6cfc75b0d4e1dd2658c621196136761a48337177e029c1d0c12d0741366e0948a869b3304c42ad85449b2f2da45594d5f8b2e) (ReplayFast.packedGroup 6 0x83451044678c3e198431641dd8782077467c43658a9215442a5893f167e27d20c5c18b0026002425a88cb0df20efa165c3c9059610144d442cb87860f4c216833d12ed04ce6eb8467123625940998a02828b0d246db413393be248c4e489b5027e04cc23684f70cd605142df85c513ea0d9431b827d0d4226a42478977067a0b2a247c6af048a171c2e1866b09ee15443d18355078a1ab440086ff0e0e1b3c1958d1d1856217c24784471156188c317480191b6234c41488ab06ea18b431a80eb0c462eaa356c7650d5e1b243108c6d05722004454448f8d5e0914335886710be20a4455837518da18d40758baa859717144fa813f08da13dc33585bf06ca09f45a1855113c224943798781073e22e44d48355091e224c596824b15be0fc45df840d0456014406182b105961bbc32d845b090e217441f8ae9078610da247c27d13c2249409a8bd086cb278449286f3140211a43438e291aba18a44bb833d151209d44b98892828b04cc3d181450aa224144518d2903ea25444f08925136a37e44d4835506ca2a4a1dac10b11250d962a88905114634a40fa8951136a0f0c1f4848f048a25da0a2c365026619ac27b855108da278449289b50f461bcc0a28977067a22e44d4876506aa31bc500827d133e0fc45df878d188a1b144fa8b43026a224c1258adf0cb608ac02880bd0186116c158848710ba218441f88a115d20ed42fb86ad078e05cc2c981b912a1267e3d186f308da22e44d4876518de2d1450048b9867a2784492840507b610b40eb825d07721fe407182c9014e224c4fe839b04fa1a1a0a2c1330cd613dc4da8e29140209f40a289a90d4310141cd41458d5e091433584f70aa21e8c3b28355078a22e469481450d420dd41f8882d0f1628a45d448b9878a227c51c8ab30faf27ac3c7c74114151a861aa89b503d607d40a2895111760dd4505882d07da21fc216831f0e0d0d961b289b4891f154448389051052228c1ba81451a510d963d18abd13521d941cf825f04fa28043a486cb1a2e371209ac251182904ce4da87a313aa04cc09a8a010d96197c1b288a91c2e25dc24789f50d420e7c09f87a3026a2804365865f06ca22a470b8977091e196444e89f50a9a1ab4476825d135227ac3a08a0b079235ca356c3e907d625446998a0a8d4315343d187490d96197c12f878f197a22e408889010f0e1d9455e89a8891f28043a48a990f1e22e448089210f1a282c1f88e1286cb22d4535878f16721e3209ac9e1124a09f433e839b177e01cc1a482ac826727544ef89230b8a171c4fa8133026a2a644bb836513b628021b2c7a30d96197c70b8e29115222b427d88b511aa2d3448e87d6826b17144fa85bf0f46097c13e827514021d24365865f1b8a22dc45a88ab147223446e98e170dfe1c04116836512ee179418f877b14160fac09a889300da0abc2478397085d123e5558546826b04d46ae8b6d0a86123c15741338b8a27d42e385c313aa278449289df13921e8c34f86ab0d5e1ab43508a0b12ee267c43983eb13b628045a688b9153209e413a8af91202224c3a489e1124a277c491813502662af405489a919061ee257cc279067a094417a808b17fd2aae247854295330cf44f0892516862a64449806d17ed2a665968e0315bd2a265b382a90496224a501c4671305276e13e867d1511267e2e285c319d1247635783230e01246e1d5898288cf387c2338e18917b0f7c21844898cd613dc2a887a30eb21aac3b98d3111e623d447b85c710c221fc45186ff0c021b2436781f91a39119e6eb88bd09120e7c6f8873d1c2211b44f3867b0cae119c33d853d0ead12266df8e111bae276c39e8665091218dc27b855108da1e8c48d891d13da33d42348e2903ea25c457c8e13113a0fc42028a6b133d276e70886651b7e13dc7138aaa917b280c4ed8dd704fa3844236804d08d2097c6df88bd1531280e4ed8dd704fa1cec50148bd8cd615443d187490d9612246e288bd11462be40fa873d19eb27b44ec8e1512952be669485bf19ea379254ccaab13b736fc6eb827d1c221cf448e497393fa2ffa48ec4f713ce19947134629953209e419b8e21005e0aa2244c4f70aa21e8c09f87490d9630344ed891d1c4e27dc70a894d01de2be4696876506aa0f1c71489731c260fc43c4890712061224414887f06ea18a456c4e298d5e385c5488ad895f3101457c4e278d961e8c3ac86ab15b2333446983651c4b22ac6ee4e23809e119a710c09d00f22a625ffcbbf17fe029a20bc279082e0e6a70fc3ab1b7d2be61ef8af89c3b19641ce4e119c2236fc70dc3ab1c331cf44ae4cbf8ac232fa70bc2450d5e374a70ac3ed1525384e1f58b809c2304fc2b58a449c1f0d2403282ae9baf375c705c983074e266a4cfcc431a59122630f8903133e12224aac95712f60ea44aa4957874e0eac4ab4c0d8cca1b2c3d18c0c9b9b09dc3294dc99b9223fa619c66118652d660098b589b73220c2984d5d826a151a0ddc3e3030a06ea5a9c6610c3e2d4a62ecd9f1ab92ff61c286449757111c2248a22962f0e7c0f1839a9303350c13e804f18ba119a286c73d0a1a26b228dc51b128124863ac87a10f0d1cde38e872109aa032c28c450d8ad610842868db88a370e9c4ce450d8d020d2c5e48bab0eae14342ae8bfd08ce2efc6a187370a2a37341cf450d8e7a1a041a58bc91756)) (q (ReplayFast.packedGroup 6 0xa5c3fa81c11955330e4ec85570cea330c2328ab50096306432b86e304fe2ffc449851308a212620ddc9d91c5a0d8c571874d133626d41d587270e4a1cac3368e2f0f3e348435589cf01ce03bc31683c307920f4c4a888ad1af225dc47388f3080a258c3b98bf10b26288404981bd0376082c4498007083138be618878f1c5b1cf46184e2b8e5620ae415836e9c530f244e74e038e560f540fa8b72997f1fa40a84c4f905a1ef414b4c318e92279c4d68c4f0de627ac1d5874b0e9a278c4c98cbf13ca380c39d89d11c4e27b402e879f186132fe4d689eb0e9a264c3a589e3189e1bcc1d587810bc21e8c65f89d100ba19c46188de49c4b09041d5872b105220441b9836f16ea03bc1e1831f129610dc217820b03fa10345424c3184821c9c392872b0d56273c31683c9116635e44088c310d413486393872b048219b43558a2d06e532fe33c8cbe989f26b43a48c4f13cd33f62b08cfc989f1d344c989e913b227ac3a586730eae15246f88c4f13c6348412f828117fe0d3c54bc9d91be20eac395824113a201743378a9701de252c14b8d7f1016285c21b83c306dd3486690839e952f0eac3958373105e20b43f487bd152e0542627c56113c5038639380e08b6307ac0a744d58cda18b2070c6af0cda313a016c9d9080a2fc44738a210126258c10785b1037a06e40708893000e00e401682f509aa033c20c4e038cf215743ab480f8e56203c14d4ded8e7a279a6c7c7271b1d20362e2880c9b8703ac07887b69b1b11742984d099b1a09ca3e3c23906ed017e02f87c70f693126127837a93830d6c4e049e18ab615024ecc9d913c12d061d28b40980309041d2829697cf0e945f349d98e7a27625ddc3db085d2e8e1d28bba96ab09045728c5695ab1abc70b865f18912b2e6f68dd292fb20b450e8a2911e62c724b1c97d12c5116622c8aca959b0e944cd497d92fa004416483e3076e10da4bec3e3002235fc2038c048fc71f8c0a7496385d226b244cc8b514d62d34637845b1801172e5d1878a85d31cf43a08a0b05920ba41f1897d05e61a7c0088acd0e8a258c5ce88c315aa2a7c39e83f11392277c4918983140e19b44da8e03080a2a8c506899b0152082c3ac879f0e9a0e941a98bb716aa20d447f88d711b21e2c3c481cf0d921f4c3dc88990b961dcc47c88f3105222b459c8d870052034c51845cb839e277c4e485930afa06f443981030b3224fc08e85ca96ab285c51c8b390ee6039c2c981bc95ab0f8c60242e987c60ba46024a9f8e7a25924c7c2f305da1a7c116862c92c70f8c4b18c0492fb0044164873d076e26d24b1c74112c6263c0ef80110e7a25f24d9ca070d56282a4bec9b5155e0f8c21b496387c6004456682c905d21cf43a28a9f12c60bb4461822d16aa0fc46848ad5083608144b289b3140225f44db4d0987e226dc4d989b90f3e28043ac8c3b1c4a23fa4becdc312fa262c68486669597128c24d867908d527fe3ac8aca931f0b241f183be884b0d4c5ab42e98592004456683e30126023400b8aa315aa0efc0ef8419084a369c18d82e90d39258e164801107c6092c4c783bf1b4e077c05348c385e61b04461496192c2198c33689fe92c3258c32f89609a130d4c6848b209c4f19b433789d29c431aac31a4e1f8aca15dc7114e138e4a1dd24e0c3f713812b361f18187159938463d5880304e5380e20583b89bf3101c1de4ded8d9631226f4c72109aa1c723eec3cd048a1f726f3c3551c0d374635c823d1529373e699897a9b571e2c18387869b4307e402b81529b0b025c4664d73886e10c41a78ac09abb35244c94d5b8aea1d5a6a4c73d1335351632e871c9a730d2c21b4d338e7e266a695c75f172a28fc3bc4089841602240de4bc58e76266a22ac25508aa00fa186c049086e10c418680c51789349602485d10c36031c5604d1d8ba22f4a68bc6b70b321dea248c491130326043ab49c78cde271a68ac73d13d932f61d282410c3e0d4c3a88269072620d441c88ab0f7a21f465e863099eb198c67a4d09907a22ca67ec67f0ead33d630f875104d22ce462c8644985f097c6174ce9859a1af436d869c99bb15d46b04cdb80de059a093cc85024d13863a684e0841b0274106484b8cda3522277c4ef109532061d28d088317003c0c54b11809a013c32a412789ca049a44bcc87162113866438c80891f1384247420d809e0832366c8970d991eb61d487ac99af37446e747e587561f9265ec6691ab52eae21c8baa987b139461e4c2b87d234aa60ac4e71a7129e61d38a78941f1d4c5074a31808a28c25fbc7531a292f460218cda97531e7c66b4b9b89ca30aa57bc79f1bd9199e3338af6909b10e44264b7b887a337254ecdf115392db61d58da096c31e7c6f34b5980222d6259ec3cf16f5108e2118d4496730e945b0462786c2189a317c3a90c5d04d619f813495f304fc6f44a5987d22962271c04709c5029604d80a49237246c4b24aab8cea3612510c9e11679039607d80e4940701346d549fd809e3492275c04f09d511ae027846a88d3013c234422984520a0a4d4c2c50771267e30d858d0bbd203e407836e92e70b341df48cb8f4a1dea45cc11d0a9a33f242fc4f70cca120242ec8af0ef118be134862e900328fc3bd46fd813601bc37cc13d02dd1ab622482490c6118be3348d6c891f1bf45cd420d8dda11a4288861b0c26) (ReplayFast.packedGroup 6 0x2e3c39e844f037631cc4f48e270df627b20ddcd6f0e7604fc1e181bb079235e420583bb1c3a34a20ddc9270375113e39e873b089e27a439e897919562792227c3c3136e31e4227448b8ce61b845c38d7b0eae1e54711848b0ae2176c5ef871b095a12d43618b11066935be39e8cc29a531cf46924cab8e4a1cac655444f87860f241ea8d79089e102c1dd8799030e060c2ed4d2593c61d4c4c94ceb93ce27a44f686ab0f4a3824668894b048a33861f489709987003c4f74ac195822a8a655c7a5139d329e02e89e913da1aac393872b135a275c4de82410c5a22cc41487c1102238941b98b6d05360a5c4c980f1065a329c5184c79955237c46be49b7924e26dc0ddc1bb18a335f45544c2b905a1a7c6284a0581ce111461549f9940a1d3c4fc4c71809e30d262fc9e70e9e278a623cc710f9530c637086528df71c9439589d10df6273a4ecc9930ea2279a4cac99513b11bee02e87270e5609041b7880f105a1bec6284c2b8b2614aa4cac751132927664cb875313e126563a7899492a70914120895292c727644b1430d93b20c325ffc9d91a492ed64ec8bb4918727644614bc193b235ba5dfc9d91ae50ba64ec82e8976327646de41d593b20752586c9d91b392c1e4ec8e14960727645ff4aff93b237ca549c9d915252b464ec8de2958327646154abb93b22c32557c9d91afd2a8e4ec8c5e953b2764583433993b20ce2437c9d910dd29ce4ec8c78801b2764006401593b2005252dc9d9155d0ede4ec83b6802f276400b491593b22452525c9d9177d29264ec8bb0948f27645604a2d93b2296a4edc9d915750cd64ec8334935f276454e498b93b22bfa4a6c9d9149123064ec8a4a8833276420c48a793b22a8a450c9d91181029e4ec80a68fcb28b41b7474793161d4c4d74559801e26e2271c9d90aa2017433883c3155e029c21980a903d634a445388a10f8221843f28ca715de0c94271450784821aac316444f928a1d4c4a641bb933a1d4c4fb406780ce113c28384a282ff042c229852a801f27641b187270e561d243a6874b001e06ec4b28a0113ea266c13e8df107362c5c0bf89b50d4210345df8bb51af229245238a0b12be1d1c2aa89db14e625dc70385590d72091407380ef11e6254445685af0c6611142954a738e9228043a6899b04fa1d2c4fa8b4314160e6c1f8872b1512137433b82b1140e26cc574879f1605276e3a6899b0e92280413e839b07e21d2c4fa8b430e4a1cac4138a1d107e23cc1d78559056213744bb45598e9627d4392855515661ae43cf8779140e164c28a861c89bb04d4568889282ff27643a681bb133637c43a48a01001e259413e839b13f626d45df80a90d4235e45238a0b12be0fc43a589f513b6275449189c913be1c9c392872b14e623b447c88f3107e20a445683af0762137407880ef01d625442ac89770d72091415b82b3057218cc3d587cf02fe2eaa539c9fb14161e8459e8ab312a215644bb4a47837628563a089ea92bf0f244da870f8d4235e22acc9d904fa0e7c1f4804b152513761b18a3d172a04cc1168a070cee360a018c03108ad06ee3a684dd03761d2c4ca8559132513760dd874b0e9213744f8855913cd13764ec81bb027e0d8c387867b04fa2c043298df107362c5c53984dc8e1f06ec007874b12be15644ae41bb8e7a1d240dd89e6866319ec4c042c7818e033415641bb8e7a06ec33d87568377003c4ae410d8cf619e44ad400f8e9630c471689f5001e15542ab89fb0e1e2752007c9d9001e164c7178e2d0376281c1b18ae30e9630c43a6899b13ea1d2450089b507561cac198810d13aa017438789fb0b5a16bc2d18a2112a21b6c1ea836f101e1eec416831f0d3e1ae43de871f17c225dc14b860504be15042a1804f026e2efc05382c706391c3e00785931c5e06ec716836315c61d344cd89b51246277c61883ab0f4215446148e2b01de0f241e989511af225dc2d485b3080a2fc4510410d955619d408643318cba19bc4ea8aab021b11942a08bc10b1a2882007ce2f1c5a06ec503836315c61d2c618874d133627d43a48a01136a248c4ef87270e4a330c4ea805d0cde003c2a485550a4a27ec3d08c2901e203bc0758951021a0f4c669410d93b226d449189c913be0eac395897707d204341b783c91af210144b1825d0ff233bc4498183000e0224053410d875620bc41687e90f7a0a6c14b825f05f20044088839e802336840a981f10661003e7168c31136a1d24500874b13ea1d344cd81bb140e330c4ea866f00ba38bc1b18ae307561c9c3958c47001e039c077852b12a21114107863119c222cc22b8829006e0dbc1e181bc801f0eac09f83630e4e1cac1b9882f105a1fa43de8a2905360a5c318862d0fea0c7c12f84450d3e25dc2958011142a1c3c007800702191c3e4ec8cab0cb61b8c3878a46995727643248be1177e0e8c088853f19d6052a50ac9d90ca61c8c32b86e30a2a013c5df80a7026e0e8a008c9d9041e285408580fd0c3a224c28a8011177d00b61e183d5079225440168d78988f38b461889b50e9228043a589f50e9a266c0dd8a0719862754337805d1c5e0d8c571892313be0eac3c087270e5627ec2a88c2901ce03bc2958951088a18c445988b1105221941b784850792116c6bc88e7188d30a6337805d07561c9c3958373105e20b43f487bd145230a40a881550536)))) (q (q (ReplayFast.packedGroup 6 0x1a1c3d284f719a2384c5bf8ccd045a23cc18f863b055e21843824507800e06ec3a8899b082224942ab8507069607846d18683155201cc2898723028a1b7425182e7089a1b0a283c1bb000e1d444cd8a0b05962494392872b140e26cc3d28cd11c26091447c897710522a641b8827901de254455783e910dd0b2e49283d50596257c4a88279155d13fe4fa874f14010e362838421041a001c0dd87270e4a1cac4ef892313f61d0450584ff13360bb42de834b0cee1b843ff8de90f2e1e5460c86530d3e0fc420585d713aa097c6bc8a210d1e1af44bb824514a2209c4168a1d146a20fc51488f3071a0ebc3198779022a0adc2ca8baa8b7b06ec003874114160bb427f899b124a248c4e4852d0c6e0a1c392872b140e26cc3d28e1311f223cc4148861144e29441b780f101de03ac4bb823712a20cf41f487b70f56216c41184630c7a155c232867d183215042de8793155e10ca31ec9d50aa213dc3358b7f090e333402c82fd065d0bb649283c307aa0f241e989511af225dc2058b9d19de0cf4449810b04a2024417682cd058a2abc3a381bc89ff13fc003450788420834281c007037627d43a9899b09ff09f4649402d89861202003c1bb12ca108400384ff041a140c2c9876b03760d8c392872b15c6249401684110816291c4cd8d790ea20f24500836f143a23cc3bc869f13661b845f0402d837600b2281c421000e08342818411082606ec492899b129a1d4c4fa8c1b0aaa27aa281c007041a108427f81bb06c62b8c016c02d15a627d2016cdb303761d3c3a98a011336141c0778951041e023c510802d13aa140c4f5402d841e06ec393805d0cde00b445980890fea281c66a8976805b1cac414881114a20dbc14d8977063e00b2283c75313361d3c5008d210df5140e2d685670a0510661a1841889ff06ec3eb42e989fe17da0bfc015002e1102047c6e715510226393850680230fb44a84007837627ec49189df08420d8c4f58089011e275402e85510e82282c0bf8ae30cde30a407880ef01d6254400781bb141a281c3a08a0b124627244ef87270e563784003836f101e20bc41687e90f7a28a414b87f504be0be400881110716266c20883a2800f0f0c1e483d31af225dc20582e919de33544498007155d05fe0dd89fb13d60224047874106c6282c3d289d50ce213dc379855100ba1c9c57189b30d1a18b445988b1115a204443288d5052e2bbc37f825f08b618f436286551401023e0dd89eb001e2834210855709221d043aa8a0709c6280400781bb141a1d444cd841113d6155c24887410eaa281c331836315c6282c23687270e562aa40f0817f0f321b74054851316aa0dbc2eb8a210d3e1adc35c882f105a11344bb87bf1452023c31884df0b66254407781f5151600940438c5b1b1d138e23284e28eab06ec505800f141a0d8c39387250de61e9457189b31a4219b465580e701de18b41e183c907a625444568d7912ee23cc20582e90ee6164c2958cef08a21102044c4210e8202223a3c5a90b6628820bfc3c307aa0f241e989511af225dc17488e717e233bc51088930b6605fa044c1bb001e28344fa875313361d3c50089fb01121bee50385598dc22aa2044c1bb1416003c506841106c61c9c392872b0de61e9457189b3139e3484336862d07860f541e483d301ce22b44a88d7912ee23cc174825d19de1fe43b9818317ea224c2c98089014d13be4be836e809f1264391871b009e2bf2271c675170d122e228852a884306ec4da420d8376003c50641bb801e04fc39e81bb041a10844f7420d9c3606ee0dd873d1ade13bc234820d1772317a106cb8f1ade06ec39e84e30ab237ec27181bb09de11a45c7820d0a8a1504248875703ca2ed4106868109de2e3c1068d6f03761cf439d872513b227b44e88411091633ac21744ef841a1a143ab856109c508366b781bb041a11a42718bb909c62e3c6b781bb0e7a37ec27785599a7e2762277c20d1ade2e3c0dd873d12ba27644e884110aa21d5c1cd86891a8e097c6798a96841b06ec39e820d0ac2317a106cb8f1ade06ec39e873b0ab2138c2488ad30ba2291c2a087950a2213bc10645598e7a138c24889e512f22e3c6b781bb0e7a25744ec8aa90eae35f433f83c3195627a2271c1bb0e7a317a248c04b009e15120f0ca490f321e5c2ec86e5014d06ee007813f06c606ec0f0867b0eae15844c084910842261a248c1bb03c22e3c33d87570ac21cf4248834b179230d46614491801e1cf40f08b8f0cf61d5c0dd855d0ac227bc4bc85bd0e4a1cac4f489e513a21aac3d2866b09ee122c704877516ba252c47c831f10522f244608a5112e1122e1e183c907a635e44b8840b170107860dd800f027e07841d5895712b225a46a98d3f0ead07860dd8d6f03c215243aa855d0ac2122c6388b8689171cec39e895d1c4e274465389e483c32e3c6b781bb0e7a1cec3ab865d0ce619e44f6895d13d227446a981e11325113e5dc85d11c09078637d8d950a5a18dc09f83c307920f4c6bc840b07762b4c3cc8a6903c216fc2a2804f13ca1e9427189708377003c09f81bb089e108424889b8889f386c0ddc73d001e04fc1b181bb0cf6122c24885bd089e3492248c67b12522e0c155827d09222a4c214839a891706ec33d813f06c615642de8747089f19ec3ab8df115fe37d46a141bb8e7a25746b7873b0916) (q (ReplayFast.packedGroup 6 0x3dc07f88a482b31d64538412b849a094c449408f99421a4a044c02f007a1272036cc65141901361518798801701146844007800e2e24005893f02b2001c005893f124a2e240ad8a0d009a3654007404d8016001c49f8089036a0224005815b141a001c49f8925171201344cd806d140e1b845df863b0786023c1f8840b0826291c2148d7906ce27541c1896500de04bc33b816f055e2afc09582ec8707002c0ad8a0d0dc20e0c50583630e4e1c943958ae3190219bc413882d107e28a41d787f50c5a0ac44bb869f17c616d21b3c51317bd023e047843480db002c044815b141a0e0c5058007127e24945c483630d560d9c2058a471af20f2403689fb0ba2347460d8bff0c36164c0b887950a16039c3738a211a562c2466f85a715c6193c324810f1a6e2592036c00b0706282c0ad8a0d0d5602243d2806d13d50d9e00589eb0016056c50680890706282c355806d0f4a2b4c4fd408f931617643cd40898016056c50683831416001c49f892517120d8c39289f50ea6266c208808f086210d41e1831f083225942ac8a0713662b8c3368089115a23cc46a87790eea164c3d289fb1b6628845978e230d1a1944362870309e20d9c30e441984fa2c320adc00b000e24fc3a589f5036a002c5c48007127e1d344cd874b13ea04c40ad8daf02d60e7c13f889301f627aa1c1c00b14290d9e39389eb150615a44ea89fb0cd613dc3168a910e050bb601c88928547176405341bb8d6a020c17041b58ab627aa0adc9250422292c1ce415989fe28043a48751141a01344cd40c184fa2c34156406d80162e24003893f0ab601344cd89250e4a1cac036896505da1dd447688f9107e20a406080e7020e03ec1b88e0711260e0c4bb8277173a2b7c19e8a89182635e40ac8a47075e15142a182b10c92176460b80a68183156c492816b025e1bac209827b0cb614fc3ce406d800e002c49f8b890e4a1cac566866d0112273c69088b307860f244088d7906ce102c59a406596d21dd2026c4111675003e10881ff014d002e5c48007009a003c20c80650aea356c10a800b132a17445dc861b091a11a2005c575042a356c39e841108a630746f8839d15520e6c1518abb061e04b434486ed0506029c28884af001601c422c406597121064026873d00ca159462f40658832001c026800f0e7a1d5c4ec84111be20e74554839b0f3204c409683190bb6029c25a82110dda351c21a400f801e00fc0dd856502621d5c6f8839d167e292c2498468809b019420c804d0aca1d5c2278979083201342b287570ce619ec032806d0e7a27a44c989e512ba0e9465583d508aa081c4a5404d80ca106439e83630e7601342488d250aea10446ca8aa90f32192c35083990096056c0af812d18a210d405385db14b603042c68591036a0fba248c0650e7a01b4692445587860f24218840b1a59013620c80650e7a0d8c69287571c3e195c0268d951572356c39e841109be2bfc13f8799073a026c108812902b605842ed8435095a12c452d80c108a910660038dde80db354c3ab4065800e1d1c39e80650aca24e2032c7470eae1cec32e867b0ce6124403680650e7a27bc3a68dc080db001c4a1806d127a25043cf864d07860f241e983d51a5a24bc49584191bd51d1e39e870593de1d2c4f1464d800e250c326892c8df704c455e464d81121aac6b846438cee35d231ec9770d821af4510463b8bae1e52097c16b02e204bc03780a6800b1b6400288cc867f04d419f8acf11250d1e1a3820514a516f638d80cd0e3916d649b8a208a5309fc32b45039be229244ed44df8cf62b1c4c044538aba174409885428597278c2a589d080c7018c0b8420d80e2029a0f0ca6f0ee906ee5c287490e9a265a036c9430e9a24c2033c67b0d0a11a2032cb230c9a2cfa01fc9f90e921d2c4f8400f92861d2449d400786c6003c0dd80071c1628344da8411041a13fc56981bb13d6001c0dd89b506c6246c1068e0b001e283427f8a0113f60b2c3a0806713aa15442de834b183a19845058411165a1084492872b0f322aa46f081e10bae1b7455780bf019628844a880ef0b3a00fc116825106ea25dc35c87ba807f114c0328e0f007e1c2429484de80cf104459684210aae11442088b2d084201b449287991552175c2ec86c5176a140c0f086dd0d06019c510450394161c9c3928a0713661e9432f8ccd1c26334427888ed045a126c45a82a708b618ea165c2cb0f1d10866048892841b003c0dd8007141a26d41b18e0b08222d1448d4007884208340dd800f141a001c27f8a010ba21d44673899a800f06ec4f58421041a003c0dd8a0d124a001c09f872b0a061d042e8855514161504176846513aa339c31e895101de0dc42da86770dc22864523879a8b6b282c50389b30cd616d231ec555041e16bc60d45b58ba215542a187270e4a20b450e8a2911e618ac3bc84450b2614ac60d80df040604e2275c65b09d6194a1dac0fd076916ae4f683c91345083610681bb13d5141e1e1892518a10e362d585b5144108360dd838d09fe1084106800713f628043a8899b0e82282c165850713aa154433085bd000e0d2c0dd8751133630740f585510596104449287270e562aa40f087990d8a082c2df895101de16747018371104e20bc45a87e91146053c2fc811108e60e6431dc25f0c8516f650089d50cc2282c3928a071366) (ReplayFast.packedGroup 6 0x1fd442ec6b910b92f2645588710d5a1142450c3a5182521ee4b483d511fe28e44db43678e761cf41b344518a3e14745bd8bab10f50d9e4f48ac706961a0466e89d117921d5c6b184511c3e278c1b38de90e421c7428c869f058e01bc12f82af045a0b9c36187051616279a382c981146e119a1b3cac706961a0466e8bc908a227946b186c511421c141b348a18d020d2c5e48de10dc2003c450843486cf0f0c4f689ef0f420d9c47f8a39136e2bc44a58c398d72338239bcc7b0f2111462178437001e0c6c39b421f848a0f445528375088e11244138b7b1b71048e1c9838f039a048a10ecb83004e2ba41d887890d2a087c06a8b4681a72e0c01383f715ba2704574878901a608745b1415782ae037c672444d95f60dba0bfc451089a05fa534ce0b023a29a261ac25f11ad095612a822509d513be22582c310322152249c6bb05c2131c31a406589de124c39a806485330cb414c45cb87ee172a34ec76519590c4e189869c985f1b143814c298ebe297a3a3c7a10e8d306e1e98746917303bc45c4b7d8cd226045be829692df08b4122896f055d3066003861f0cc6383462b4c13967220b451487bd0cde090430f8cf5163211c43184aa5954a0dd24a4c5650eae19cc33f8469167d0f861f0894897ff22bc2464bfd83ea05625fbccf70ef12fc6196832514ed2f8e35983d70ef521e6428887897c3144c3904bdf8c5e278a497c963125d2f562e28536935308e41a983a504d22f5458a478b880e26a20e5c3fb0762072c3c54bb986aa09141e2836e976f0f8c55782c51bf129e635c8ab311f223cc41488ad14f20dba5c3c73b16d12e160598c0097070fe41d783010f111cc6668897d0e612e061ba88ad16f31cd426a4b69895a12d43614ad386522b4a3fac66f0fe92d4e09e895e96a31ae458e4b4f8ebe334209dc1d702752d064578634966b08941cd41cf839e2362598c00f17112a66120829a89cf139c6c286d691d72a644754b2f911a22fc68d47e38fc6289a567c251159d270e0778a2693771aac704485f956228fc51e443b887610e44dd885f13852cb635c8b21848a119a565cacb144d2c461248d88961b0c5c1424b099a8218b256bc7730e5a1352564cb0915ae2b22584cad7130527f62a189fd0a8d2bfe2898b30899b068c266877895f70d4c1aa898894331d4c50c4a8d8ebe2a32577cb2119c630e2573c41b07350c5634d83150dd92b4e336823d052508be11782630c4d2b3e04582f0959704743f14abb86721a043914a7d8b2229f254ccba10f2d2a5e34d8cec95230d8415b8ae8951b0d5467f8a3c92db258c4b642338f5e23941198b14838b321c42781c505452a1e1c7839104da09ac55b4a798e6a18ca538c45b0935203608e854d0b8a20324a6c0ad034521864db80ef129920364068b5710c22fda537c0ef10ef2d441bb47cd848a137a280c7cd10ee140250cc11d14311c9e3a68726943328d44418a1894d303bc47e4a53821606f22e5ca6b146a1d942e58adc949300dc2954a199ace2d5a4ffc57d0a3a14c226fc6b91b2d03ee07d84de8917041c24549f994d636aa4d0cc8111e22f9a031c10700c5226e07e810b113519362d985a90c991dde331861f0c6222bc3bb498d808e0114322487b8d6e18aa407c9a10eca2632138c35b0eca09c44e046a5865221ea0acc7a102b11a5e020880e8c9f1a9434b45ff8ea217fa174cc9d05d11396272864e8eab1d3c3aa49f78f3e3182332c665169d27c632f8aca90f7198c43d43838e520e0a0acc3d502b1273e1fe8bb68f1b0f4c3c6480f8156203a4e6c43f196112463a784908d2f1d9c34b49b9800e29e247ec00711f917fe33185fe936f1e845bc499784822d024cac6691979261e1e48d2a93031d3c5a9464d87c619324b9c55715f525a63d089fe92bf084466d48d9800e236246bc00711ad13661f28c48806f136401b413786b20dc2025c04b026e029a4accc99192d09c61d7822104e1255e21c843f0c55253651f837692871a0c19c893b04f20aa249dc683067236dc0534421965a108249bc06f02e124a612f8294924f10ec21f863e9117029c18d8720910f1b2c32f8af690f708f43578aca90df04ac4b24727946a29ac39389c090d70d6c6bc4861910e2b9a407c01d1a45200621f84390c650ba63dc8b9b10f60ba23fcc3030c8102d605a81528fcb23942908a5e8f3b19ec13e82a88e631cc41ba47638ec6170c3c544c98986132431a478d94a21ae4400475588ba198430f88710e7222dc5fe474794a228fc559472b8f6e1f62393cc2f0f11139627384e50f191c96355866d0ee622bc6c346b58b7e2f4a349c9cd0eb232120efc3b903be0efa327cc151a3e1e220efc1df03190bb613082ec8c9b06144b980148bff09a460f449f951a00f424f4037806e115a22ac0b708a90996132886a8b6b09141bb450b8d02142a2acca87020e110a285c3390559137e083889289271cc439687e489232d4c2a5845d19f5041609884591b620412246c61f0cc61fd222cc13102da05ac06189ae88ab02ec2ff445390ea210a227cc0d13d10066606801884df1eac401826e87071cbc6488546862325442b7894a845327d42b789e2841b0ee41cd831104510126024820c86cf1e243c687590b8a27da176c0d301e9056e081815a820b03e40828892854736ac4358786836b03dc07f888a82b7))) (q (q (ReplayFast.packedGroup 6 0x262a66ec55b08b1304e370879484bb155c49241d587be304c202825d08620cdc0ea4cdb952216e22acc55908d2366266cce230cad335e45383ba99ab29cc217840d001d330e5a2806f149532f652584348a07104428145b587a216d261ac3f1186932c609680a6995f0f1c1ba4cad874a0d7a5e3c27f104a2f1c1cd489994d6158444c867914cd1cde08b815087f31d941fc86d30e6d2dbe02c8b6e99570f544db430b880a37ac064c4310616075c06480a680bf09a41d28353000e0e4c5f381cd1636300417d80b300bd329e62d899503fe296a650c3491759077e00982c912c6077a5d3c5c517f9026604c8ba698e30264638415f8132057a62dc09918b52b0604c8ac0961b0264586488b8132222a1a3c099068d125e04c8496809b02640264b2981322ca2598c099166105fe04c817e932b02644ca4abb81322aea49dc0991275250e04c89428a170264285441981321062007c099001d04be04c812e818302640604bb581322ed25e0c09917812efe04c8bbe976302645d841d581320752583c099160d2c0e04c8b02993b026466b4a9381322a4a568c09915a12abe04c8aae954702645514a9d81322a7219cc099067129ce04c8a7294b7026452d444181321102258c099096112ce04c84b2876f02641db44ab813212aa48ac0991229292e04c8a4a948f02645234a2d813228b24edc09913b50cd604c833495fb026457e498b8132262a460c0991181229e04c88a6814f026405349898e7a281a2dcc3cb0b711f1e1e887c692db1aac4f44945931225b44a241c38b8e070c2fd4c998aae15020a5c0510295325e0778c3f87aa289a31bc5bf0f21125e31b8496955b18dc61f43158c6e0c52500caad1401095612a8a00986330c450049fd8c6e27f221dc63708751c9e3938a0096172c2c5004c939b9a28023cec79d1401083631b820c92e725cc5004105820a280220cc419140113fe31b84fe968b2d1450049d98c6e2762321c643140100fe31b803e89c7138c50045298a522802060c0c1140113ae2758a00821b04345004c2d985a2802198c3311401258631b8960992333a45004b9d973a2802533ca6714010aae1558a0095572aac5004c639b02280260bcd6b14012a7654e8a008fff1ffc5004b93995e2802412c82514012c3e6318a0096032c3c5004ab5982e2802542cb011401284e5c98a00924b2ad450042818502280213dc27b140109de13b8a0084ff09fc500446588ca2802371c6e31401192e3258a008dd71bac50046e78dce280236dc6db14011ba63748a0084fb09f450046898c6e1a22324c649140119de33b8a008cf719ec500467d8cfa2802345c6370d1519e633c8a008ceb19d450044b78c6e12da141c63705051bb631b86ec850b18dc142465b8cb6280232ac6551401194e3298a008caf195c50046518ca22802370c6e1140111ae31b846a8de318dc37846878c6e1a1a234c63708d119ce5098a00814319cc500409f88161e5a04cc9250132028404f873d1509321e5278a2b1c2d304602e8c10816b07e405a4c7b81e233c263cc3c107b60b4a53cc24514f131ce35c87bb16d629525d0c7970f3231cc5d083b898e7004c53e83ba98e301d409885631536003a0eec12903b931963b280d2843b0dbc3b2821c98c313ec196870695af23dc4588ad698bf1ed462f8a7682bf003c0af8a9a98bf2c446364baf962221b22b1c563175d316e21b84310686229a628c3d30d66353a5dbc35507920dba586c3dd1116082c55788a7176d222e218888b086d1d1e1e9874691170d3c4534347840e0d1c4538cd490c30f5443044978d060d2c2178437092e2afc58682ac892f0764061849711150136523804c8c9b19340db4c499a960dda500cded140130fe289809d0d061c846e58afe8a072c4c2814c1387be37aa607c35507651f9600387e497f3154402e8a6e97eb1d742ca8772912b0ca444a402f805e033a53dc76514f52fa608c81ed029d2f8e3d1880c8df3026c06286f8976f0cec2174ba7886e10c42078bb494c70ec4531877494a702445294b2987c62edc0dc49f98eb22fa44fc88ec960b28e4455823d16a12bce4558a3916512ab633a86db0e3904de07581368ab301d42ad81311b322ab42ac816c832316440c84aef800e0d543b28a5e93cf16743d28be290bb21742464995886e10bc10888a68e6f1cdc3c88733187d16e63b283b115d205dc0bc8af286cf0d9c276873d0b7236fa03dcdaf00f516e62dc89ef132a10445fa89e51a8e30746f0800e93cb2fd43ab839d02be04b44c58434932b267c4e8895d13260e941a9899513c6388c5778d6b13cd26564cf89d10aca1d5c33989e708d2303c4ca45b992ba267c4e885b913260e941a989e50ce6279c234899515de04444f185650a8927961a983a5133e27446ad875713ca159470f89e315de279c39d89ed0eb21e845d34aef88ba2bba4cfc67f157116e64ae89d10e7616e238cc211086d16e6337894913c627b43ac85b912e20f4c5e589e50aea355c4f3861f0e32164c6094719842a37c46ad8575160a267c38c8a4b08692f2e3d08dc912d1267e1e987570ce6279c30f87cd0f42279428a8b048b7327b43c083450b72267c1038cd8933f25244f18363129621ec4f28575042a2c1421a8bf90a2a292a2dcc34512922f2c21b843507d2103420785b9150a15d428a899e9827) (ReplayFast.packedGroup 6 0x274405f8971009a0d3c11e8c1d0e7e07ac557897f17f2252a05fc67f13a21a044ae80a10b4a0d1405f8de10b4d02fe1a28d1b086e368c21789391326102c52384130c5e032c05f89e317b628ec31d8d968b4f23044a583c307ca25fc12085a703d6003c5fc89388b4f307421a899307e226822d2cde113ba16942e78d9712e2351c6ca45a59bc227743cc87951966291c3858b87042e169c2d2894a93bb1bcc4ee879918260fc4523841508220d9c1a782170a2a264c49c87230c362aec33f855d17be25724eec5d51316029c10b851513ba1c7a6cacde105ae2e1c65985d51316029c10b851513ba1c82659c79919661e5452388c50e16085c26d861897bf2f7c4e84d479bca19fc4e8868112ba028435c8dbf047a119c45988291b2a268c1e28b2717460eac4c989391a8e085460e4d9588161e5c6ca86c513c6117460c45a58c3216944f685930c361a7c6db89eb068a15d4663893912fe03bc1ea8a411b0a268a520c75f148136de1a286f3086a331c1f8897f13d60d9c6d9c9391b6314346cec3ab12b9169e10785a70c31365e36086bd1189356e3418d5a9b2b17443cc4d8f86721c8268ec5750ead217e39d89ed0b3a36b449c88610f4208b4120824510be25744b889a30d0a051468e4d8d87aa2b2a415c3d50b3a20aa6c4c0e701de13644bf4d8587b6316c2178217114d2a9e19e87211bd214640658aa707b634e2696c5710aba388a185c9ad0d420c2c55e48c991921b5203dc09b00f52cee098821502de01c45258b3a9a031d7c42e4c99842e080c6964aab88ca326433a8aaa935705e4074819c8f8b03bc68044c18ebe26aa043c44b10a221b2030c7c500c1007600e84c1010d2ebe3d787b493af275c5d74a8793ae2a1a02fc9d700bd317e4eb8c5e88a3275c228400b93ae002a5f8c9d717e12f264eb8bc88b73275c2dc4a2393ae288a280c9d70a011d464eb87508d2f275c34b49cd93ae27320fdc9d703f520864eb8820857b275c15e4c5d93ae31725d5c9d7175512264eb84888fe3275c3f84d8393ae376a518c9d71461348e4eb8d22811f275c0474b7b93ae2dea201c9d708052f464eb8bd08477275c11d4cbb93ae32ea3d6c9d70f5932264eb8c8894ef275c53b45a193ae1682254c9d709511ece4eb87b2909f275c427487393ae21ca3dcc9d70f711f4e4eb87d28f9f275c3e7409793ae025a436c9d710d91ed64eb87b4956f275c55b47c393ae1f0a519c9d714653606284861c9aff085c5254d7d94fe30426bdc5490c3926964e08393134a24ca4e5c0a3139534061d58329047234043e34cd599aa29ca6bac34b085d35ce10180a68933143c24c4d7182fe128a6b7c5ad0c392aae28785670b9a1194555817f093135ae10a816a9acf119464c47098c2e032c309463b8e1218ea6adc50f0e45355e309861d03b6085c696c0a713161b8c3904cdb8ae6085430e421f93ae087a632c74d18c92a1e1e58cda8ea31d44543427187ee09c2534c36314d129be1d58a6e87f31d3c1fc4c73847231ca5fcc3ab17f12b5e3558ad694c71d7c5314a7987a629e25c1c7651705072e3b281ca95970e9c5654ca18ebe38a23f1c3a70fc530463348c1084df01141374be38e9a2f8a597c74f165d2a360038a8c8f9b0f4c3e6480d8ea62032332c79f0cc921e6205887896df15445b74bd58e9e363259bc3ab166d22e61d388b88e971d2c5ea48eb883623aa598c6831a5929ee1088ca08d3b1d3434e49fb8e9a29ea212c3a70849178604e8b30891715b424545798bc215e210cc5e1043116de2f085b68af717842bd45198bc2146228bc5e10a2d17762f085dc8bb717842ed461b8c3627ea30ac61513f5186630c89fa8c2f185c4fd46138c2627ea30ec61d13f5084e10989fa842f085c4fd4201840227ea101c20313f517362e689fa8b4f169c4fd45a58b4a27ea2d1c5a313f5085610a89fa8c1318244fd45558aaa27ea2afc55f13f515ce2b989fa8c0f181c4fd460f8c1e27ea306c60d13f5184630889fa8a2b14544fd460b8c1627ea288c51113f5143e28789fa8c0b18144fd45d38ba627ea2eac5d513f5173e2e789fa8ba317444fd45098a1227ea2d6c5ad13f516be2d789fa8c07180c4fd45698ad227ea2bac57513f515762ae89fa841f083c4fd45678ace27ea516ca2d1bc22aba6a9c3df069626526a7c34b0865352e23286569a8720a459c45718ae227ea6a0c0a1182e387c3ab4c598cf22ae24efcc8118b217fa4ebc9df0e7a275a576c3d315d934de1e88a4e9a5b0d2c5c54d2b92ee1cf44b84d2991aa1bfa692c6cb115222b453588d5112d1c9e1fb8726994f0f6c6534a6f84820f545374d218d5619b4120806499c32dac6704b33801e09e45998a9a8ce7330c3394d1f867a0f942174d1d87b60cf4453842e8f170f6c3c5464d830a1932679c6ab1a79034e1aa83c90ebe001c558885f105623b451a883f14d6034a5d0c6831b75066e03e819a90f337846798ba089fb12ec225887909f930a61ad8c28926f084449b4d1b977e10bc1088a4694cf19f45334d0984222a7267fc95f14960e7267dc67d00ea030267ac6790ead33ce5578a2c99e309f45cc8cef94962d124fdcdfb13f533ae3ab8e1f0cad33a6370879696530f4c1a98835142e293a1dbc3b714b60b8c0c18b2880f704b403d4ce58792286a670c7bb06e9335666a8cdf83fe)) (q (ReplayFast.packedGroup 6 0x2c344d183550b561e843ac8919137a24e46d9823b104e23b41b781371622317211dc3550eb21c9c60d838e813f1e843ac85490142064c1ea89b711da23e453588290f82027c49c8dad17fa17144f1856113a22cdc4ae850d0556289c4c9409f8aca387c4f18d4d0ca1013e6df804d13de1bcc027836707e2027c4ae823b13260d4c1fb83a513462c34653894b12e208e424b842f086a0f7c10a89ed09c71e844154497809e1bcc1b3804d13de08ec4c983f71346329c4b8899f13a2027c4ae866907e236fc18f898b135207fc45e89ec8477013c379836707e208ec1c8cbb3131508ee6df804f1292278c4cf86f306ce0fc402689ef086a07ac10a8207059617144a581591bc9027e379836707e2267c1a586811626297421a87571a3a029c0b28ae11bd21464390404f9b7e24e46d8809f07e224e46df804d13de02fc4ae804f13260fdc1fe89a3161a252c6d6823b12e20d145dd423b84d20d4c00389bd0f8e209c4168a350f7a0e4c11d811d13a233f44f1404f813e02fc4ae83f11b7e013c4a58b0d13460d5416d8971078a2d5435c89ed07da10bc21881fd1315013e30f809f017e25743318dbf04820fc46d683910e7627b41ea8377105a28a462b8631091a1a7c2228971068a10d4101849713a219fc2b8850f009d125e04f83f1017e257439d89ed1b7e36b412083d506ee20b43de86631272017463a8296872336fc04f80bf12ba090449c804d13de21846f240bf87e224e46df804d13de1bcc1a58681085e10d43ab81eb017e264c1ce873b03ae0e6c4f68279155e029c4a58217018625bc43040bf8a920f0c49c835307ee268c1ee83df129627b46d68b73159601444f182af0aba08b4430409f927236fc02689ef013e25741a586810a1a1d5c05f8aad0ae215844f1839106fa203421284970f4220ec4f687e907da22e44a543918d021d5c2b8850d069636fc02689ef1326292c1cd843510be09e4557894a817f027c4ae850d127236fc4e880bf12962c344d183550e7627b42d5839113262a4c1f48971149e11365158b2c87232744330861f009a27bc58689a30eca36fc1aa86810eae0d2c48c837d0722278c2ae87a10f9a25c41f48aa71a7210bc18d8aae8723198430f800708ba10946b68835107209ac5e4887d196902fe6df8dad013e257434087570a1a0d2c49c804d13de1cec4f68283132618a405f87210e461a6437842838e7627b41ea88fd144e047450e89e311e626dc2ae40bf8d021d5c286834b0de618a405f857b0a2a184465e40bf8aba2c0c43080c712dd027e49c8dbf000e01344f783ab0e7627b412086630c3e1d641c889d108d201741418993013e252c6d683d510c202fc1bb89e3104e20b42ae8a6b0f7a28a42a082971532315c2df825f063e1a7c3c8839b0d8a292c28a871e813f01344f789ed0eb236fc1d58b0d134616ac1aa809f18722d521c8c73b13da24e46df804d13de19fc3ab85710ac2217c3d089e312961f34406838f92e2264c16dc3e915810a0e1d58d7d17cd027e1aa805d0756001c120809f13262b044b883c5164e2d54413882d107e1ef41d782db138d02fe02e86691b7e0eac4de845d0a9e090430f8c5506ee2df443b8449105e099c13181f317a232fa04fc26906b60ea46088a7f071d01366df809f017e257414184111326013436289df0dc101361418a47069e02a405f895d089a24e41d5809f009a169438e869f0e7627b412083908507113405f895d013e01343ab87991bc233a43cb86c513be264c1ce8d3f0736079463b8282889b02fc4ae809f009a1bcc55c83671a8227443ab83f10cd215242b2879913ca1e5c4f185bf13261b1422e8c8110522cba05fc6f30696378464e80bf12720d9c1f88b12817f013439d89ed0eae15241a58de1193a027c2d2813f0a1a02fc4b888c1129616746c481f5089a0fc420584111346264c5208acb13721a7c4f181110b7a1ffc3c989fc889b026c1a5842f086a0f6c06589a315761a7c52040bf827e14341a58de1193a026c054804d0e7627b404f83630b4a0b5c35c8245072210bc21a8797017e032c06186dd07de2aec2858a8f16d233b40048cf88723001c48c89bd07e2102c20889a313262bec226875f104e287451a883f11e632541c888d7075e1de408a82ff0b3a138a05fc9ed013e001c2d286f3123226f40c98a2d07d2268c4b8875f06aa02fc4ae834b1bc2327455780a915a21ae4122843513260fc41b389390a1a2edc4138a1d146a20fc4798c950722235c1d78779022a0bfc271c5950b321fc205fc3e912e227b402686f3017e24e41b38d41040e0fc421a89e50d720c7c4cb8992817f28b44d183e912e202fc4e8823913da01341d5805d164e20b43de8a29091a19bc14b825f186102fe4f6875f013e001c2d2899f12720eac5938827105a28744418a2911e61ae424687790eea305c27185e70bde116c4f18537022204746518992813f1cec4f685ab07aa28b44a5404d817e25c402683c310f22efc4d183cb12962abc19d8bc0809b1bcc6f0804d001e0d9c1f884350e221e5a026c0bf12e219fc4e8868112ba028449c804d13c61174317873b0e7e264c4f6897f15521ae43628c18809b0284340895d0cfe274405f897100ba08f430f865d009a264c4ec826907522c644048a35116a190464586c506b6027c4d1404d9bc21694340895d0cfe) (ReplayFast.packedGroup 6 0x140c5064095807e0d9c12889770036006401a844f022215244fa812913d615a4143886f1306117449189c902be04b45da8c0d0e96281c4468885108a22ac5968a0b160e354c21a83111af20fc4525835501522a1a01fc44f025a00640af8161012a00d45da8c1d0aea15bc0da803e812b2ed42858397086900fe114801984aa006410882528033006452584c080330d9c0b88039089e04b45da812908da00d404c803f0032224c3438abe8033026401f836702e200e4227812d176a04a41168035183a087c14f86a11af202540818101160e0064125896b09890256227812d176a0d9c01c812908da043c127824d09560252087c3670072113c094873d021d025628b80951759087e55f873f0e7a0064087403f82e2113c0968bb5183a358401a803f06ce00e4073844f025a2ed4094811108da11a4116837d050e272449189f506ca21bc4498a0d08ba260c10d824b157e17143a589770cba2214444861f092227ac455887d020618b4356863f12a21a44369821f06b209ba04cc171089e04b45da8129098210441cb82ad01321fc43408515067e18740d7803281330d9c236822d006a1a1c39e80990e760f0c262c9ef13da2d844f444bf94162d84506444f9536003c14e816f089e25242278a9b001e0a740b3846d0a4a15e2227c56f089e15d214ec367053a01bc5258398889f0134651803513c606d622789ee803318a40da80f700310d9e3398933098a05bc1b38229126619cc262816f02ce12fc13a856501f10d9e2628673126605bc1b388338aea2522262c4bf0ce601bc1508cbc86cf00d433980990a0613141b38ac7106610d41a58a069067292c2148aad140d0d9e262852d126619cc419894f07e2292c037816f06ce15e24a7c933073920ce41984be926712fc13c8932897f19cc04c84bf176a10a41d048338e7a19cc13c827501f620cc0348167126704b41cb8b13014d20ce2628673140e224c094834b12be32f2262c503006a131439e8ac713de30344e844c58ce620cc21a84c5149520ce3398bb5025a026421483990542059c6c98aa10a5a03ec54185788ce720cc59944c1898210d2262c0350a06283460689d500ea08441a48b13054e0e5c541816e8983364c5da4419801e24dc658816a84ab01bc129ca4b13b503e607d89ea81830f145a5403584fa106401a8cc3054d00d666184190ce609f454e809d006a2d1407c824d04a62c8c208894e806b2a7410880c10cf609f45a28b23082200d412582550d8a27ac3a080c10cf6197420c8673060633ec04c83c307de040c0b88569098a24cc4b78a0b19e613043f5496f941623d443f86ab0dfe13dc4ea48e3930635e450589b3117500d613e8b23168a10441cf8129153a084404e80c10cf610643398cfb129e00e401a88e302e225bc37784af0a2e25224b7c27d09d5254e506879f1415253e25986ef09d525262b489ea926710643398a06898b281c3d18a0c897f0a9c599806f197912e625c884c8903131425f8480925f084c10080a6925720a45db48ef8426144430d48c184be044438848bd8ace226e287861c90f315cc5f9471b8a1e1c6a1dbc94f12ea0edc4d3485f8a3e047c29945fb867619dc13d82a883f720340fd85fa909324cc495892f11350f861ec83e090670cdc007480d901a17ea32ac25f070e343c32a482b80ea15b40b8480d817217da404c21508691ffe04c833504062ed421747f186960cd421747bb81ce381a393c6b90e4d100e3d28aea860709f435040b1870e0c0c0778a27105e1fa45f481510fc602c4201423f847e03c45af418999ae062405347858f7632023a8c9ef0e7a2832121c24318491c9e12280648e23001c5b8429980ae0a6237ac3f117cd19fe2ce83d511de295a32ccb01014d18ee5258bcf160518de391871f0cee1b1422e8d1308cd18be27886f51a5d1786341850f0945158e2b181310bc226ba07cc0f9025233fa015c02b00520dda314c0ff01ee2122141c28313d118462738b851635179e2ae85408b931e9469045bd90fe28a431a84fd0e0d16e62e78c128b4f0d3455645a58d060d2c58f4587879a286a2bdc0a90ea1125e535883f079a1d643cf86af047a0ca43368cc519a637440708cb90462124c31a8ba90e6a1ccc0578c83004a072c60a8d230b720c2c2cb87850b1502962178431014a2ed21c7cb7b0a650dbe5da8434866b292c10b8098861705e40bd8a228557388c328428393d601344d6423b9b7e27aa05fc3350e3d02861018217014d027e39f89ea809f04441c386370a8501366df8007009a27bc02780a10e761d5c4f68549013e34742b88d2d0aba24e46d989d11616195c32889e304be0c6411d894b1b5a0aac4d1830b13260d4c141811d106602fc02e895c8617101455e830b0a52196463c42ab929636b449c8007075a0d5451e8827105a28d43de89a513260aac4ae805d048230da11dc04f01421d5c04f8d2d0ca21b1432b825f0aba278c6df8d1d1b6624e42b8804d13de1cec4f68759000e24644de8193161a268c2d583550476264c1fb89c1023a20d441b88fd142e210448080eb01e20dbc1d88791046e17242c3423b93a20cc416d895d12e2254c02e866f189e2ee204fc04f0e7627b46df80a10eae01344f786f3013e252c58689a304760d9c1f883f713ca264a11dcdbf009a27bc02780a10eae1cec4f6809f1296))))) (q (q (q (ReplayFast.packedGroup 6 0x1294426426f826a18ec4fa4255930627ac3a08255141505664ea855108d21e8400380ef07aa04d42ce81f502b226dc4fa85bf11da23e447b8547116a1f04451811118660534239860084ab28343f887a10eb2187c003842f1bd62a4c1f88397149635e44a3895110f6169c1aa89b70b3a27d423488ed11ba29ac1c1425392ca01b400889b500e627ac13c825f0f1e281c506898304a610145d8895107aa0752129c9831af20f2450681d5140d09462aa8544845715542a041d59b8e33ca0e4c3c3079210b42028d78823712d4376410f821e25da03cc0791ae610d2039c07313d5045e33087cc821f0fa44a840b98d4e1adc4eb407380e61e3a03cc217086901ce05e898312ca26d4008806d035a24fc491807312ee0e6c1f8840f149610442068405015228346bc83c900f2072410b833507d22544087861901de18742df85490aaa159c4fa85df13aa12d422e80b90de2045c08d81d5055219741fc87b50cba248c4e486870c3e2c4438f8c2b1729075617380bf0cca281a087c10f058d07264bb81c90b3a0b6c4a841c9941a1e846bc83c906aa1d640e4897680f310146bc83c906aa1044506875912ee292c1f885930a4601e43d081c9956223b441f8a6b075e311415881c913e901e62c98411141a1d642028d791496103c1f880070b5a168c10b8a2103aa2ac44768a6b00f21e2450386c50a2a2f620eaca0d0f3e281c28a86bd0c3602fc2ef869b03932d0c26e40b9826a03bc1e4875f06aa001c22e8537111a222441888290f82218c4808375045a0aa4153865d00a20fe42438485029a02e425d81ed0a021e7c63741358a9a2e9a03cc3f10822310c506407393060f4c003893f1246272430f86b900f21a846bc83550ebe01cc45488b3115a20fc52f882911e6379c3bc80ef01e203ac2bf87e50fb21fbc6e182b7039101ce4c182450c3e0b5c590862d13aa19741548b6700e62cd412d407993060f4c03c8135073504ee35c861f07a6001c2e287cd15e223b44418a6b0a6e18e4490413587e210445e58a0c80f30b5c3b5807908222b9c09a407993060f4c122852d0d720b5c3b58007141a2d8450387f100f2103c525840508562e6428a83ef13aa16bc33086190c6e2da42ef4079873210d409d821703ae0024009825b054e250c03c4135886a10bc10783ee817b1d144f54011936a01b40d6893f12ca0d2c19e8a0712ee02f409a825f0e86260c00380111c2e283445488b515521b146e2413592ca2c5c5da401186c6385c12288b303aa20a40088d78817b02f45068bb5018f328c2078a74817b282c1a58a07063e27da036c9b512ca027403689d4813b09f433e8b4500e7103c5258bb5172d01b64b281ad045227ac3a2806d12ee24fc4c18245168a0c0c6bc8411141a1d9452580a907e219ac35789231392260c1aa83c500e60044413882d107e28a454883b118da18d4583844708920c2c4a8401193060f141aa8bb906ea04cc07780110ffd01ce4c18d7906aa001c50686f312462724505895304a234f4471862311da03c4075883f14d61ebc5c181cb0f6901b667786f300e619f44ea833d04fa24fc04e8135073e0e6c208806d1686224c19f824b1806030c05e80c704561bbc32d853f0a7a094c172830c84a71bcc52c82f512a20f0c1f58a0b1366382430d406d860635e413e839b082228343b283f10de6313403684d9130613ac3628a15141626cc4a98d7719c909463798a0b1366254c31688af19c901ce19e827d15120ab45a1839b149601cc66c422992ca09f4503867704520d044da8cf115122d0c128422992ca281c33b827d04522c5c19c82a910de2d0c4da867719e209467118a84845325dc4b28a070cee09f40d6893f124627244c1800713d626d41818cf1069635e44ea82ad05522d9c5a2835500a201e41f88411015228343b28251078a08b45a182291126154410d8529104a116c362825306ea03c407587af0e82282c3d08c5d15862f1a129c765104e20bc41f8a6b10ca2ba43c882b305722e6c61e8447090509465ac825a8453155433b827d06961fc45a18b67168a10ac449839f0c7614a4163853f0c35022634183391276029c54785130111084e1a08ba0835b259400c89b482b730c437086751c46196a067c15b129500ce109806f019e05c401981ad0c39043e288810e844f201c439422582f605dc53b421f8e6a1cb41d841b5846e28ba0b0c0691361057e28a861c821f145434340c1881e0e8204cc355018100ce019861c812b111c35d8c52806b08542b481708033006404a8a4506ce00d403a8c710d0a1cf42bb846b093d025604c8d7913d60a1c1b3809510de260c1aa801913aa00d408780e701f208941258b3112ee0304503410f803227542b68419126e10344ed4099812a00644ea83670132224c4f580390ada105c20c4099880a0d9c00c89d5045a00d4113822507722cc457383c307be12fc50340958032275403a8d9b13d500fe1aa8cae803300d400c855902622a6c14e800f02de15944f5401988da0d9c116803506fa0a1c2278111025204b45da80190a92057c0b0803f1392248c4fa84ff10de11744c1861f0cc227ac2b480951126086c1258abf12ee1a1c60e8a0d0b8a1d2c2488885111222ac431887d0c5a2cb435684810c7e1aa450586d316f62c1c6a9826f062235e41ac80ed02f21f4204ac03f012a) (q (ReplayFast.packedGroup 6 0x34aa29fc9151a5514f65cf8d2a8a732fbc695452995be34aa292c2d7151d02360468d2a8117022c69542e385c634aa199c3331a550b361668d2a85d70bac69542e585ca34aa291c2d70d8502460488d2a85930b24695433d867a34aa1a8c2d706a10b4e16b82d285e30bc469542f385e634aa049c0931a55096e16b825a85df0bbc69542f585ea34aa1f7c2d707dd145e35e8d2a85cf0b9c695424b849634aa1a0c3411a55093e1278d2a86870d0c69543e987d234aa1f1c3e31a550f961f28d2a8a171cfc503450780ae323a281c3f10af6229a276c4ed140d140607783a711f913fe0fa8bf8858b0b146954307846e09245a34305860a0c1c46b41cf83a2073a273c76119490c9e194832709cd037e0b780df02e113ae10a84dd998e34aa00fc2690bfe090445f8829107a204459c801f00bd025e04b8ca8812b13cc04a44d98652342a24fc6af14991246525842e88e728ac2da43eb878a321a1edc50f0cea32621c6c70705fa1bfa1a3c50f08e50d164ea845113e90a3e3c58aae85170d141ed843283b313042c6861a81970a2c0ec80cb0cda013602689e885171cf40654219893213120eccb8f01971244145828f0cba09a412f8045141a26d4336866f140e275424f8d2b068a02f44c180cb127e285450581d90a1e08542b984c11ad2186a0ecc3531a5626d44e484e30f42254426283471af1032e4c189b5068a04fc26c84dd14161dfc1f586bf085e280439181d9071a143c065821889bb26d41a284eb1a9613744fa44eb87e20fdc21783db1af113761a98b57106a20dc50b8901176e25a46c28d7889b326d41a2837d086e10d41e183eb07d20fc45058951093229a44f58aab13e90ed64b183b514a6193444944c5976e034c2ca808e8983143c66d44bf8db62882258c7590d721de224fc49f095702f44c1449f84d219741478491141a19b4503866f13aa127c3eb44a598c6288224fc353136a1d6460d86b914a20f4c3d08a1d0a1e23cc64c87790b2622f44f5449986a6138a047ca1d11e6209c41f8a3506a61e843ac83f707922ac46728add0b32023a00bc6b315da2c5200acbb7147e3392006c017001a0054221449799922eda248c49104d2097c32e866d1862281a248c66f0cda09a432e825f09221cf450989e8892330c44e944658ac2119433c89251182195a242cabf0509120e25584b10b6d1206312864e88e724bc30d445182620e742b180711495113e6df898288471664358442186b60fdc57444199b5620343e7435d8e9a0ffc6448a3106b9105e2b589548237046c2ed44038d56100a206c3451a550fe62a7853287bf0f6c6954299870e0a641218ab687431e8c6674397872e25421cfc3eb1a550e5e39e894a870703bc2da43679106147452f858517a90d962c1857f0bed0d662e18d18867f0c1c3fc42298452266a19cc5550b950cd61e587651b4a2a44185431186562bd216dc3f1080a2f8c4cd42d5927215ac6ce42c78e820ac639d89ea85570d8c48d893e853f382c49f429d84be1c4213ec011133509e6122863484eb09ec5c5426f8ae608540b842558e6611420f7c1f703de2082129c56709310946225802900420552101c1091055075e02c8ab6836b31945db40278eb61d74436401f803e009c14b40bb8e0202ec37f41598862056421740c9819210ba0d6c1d7014d0566101898a82931a3415540bb8176208206cc6ab01b1050e12f8c1f04f9043e1348667146e308206ccb6d0cda22ac06c84d50c6a08c4426873518f5036635586710f4a285c4558a3916da08c46c38c6d17ea2eaa063c2690e21030e3ad86c703c1022618f8b4880e70f3467988ed11f223cc40f88ad092d01b62b48d6a8097036408e8520807b00f41d885810b122fda01ec843107e21d4476857f0ef1006e1ec83b8802302f44b2807304f226d4008806d035a24fc4f5810f082200f400d804b00f21e6404d82790bb612d43768aa88097259403989b504f2043c06380a6803709e400d80a7009617642a385430aae11a200dc411085e02a420884210036281c4c185071246272404482d707d60fa41ed8a0b12a235e40778799086a16fc2e881eb0f4a167459e88f911ee20a43fd88a3007e17f427a81b48113026c13a8279082230243cc84350bae2abc0c688eb0e820fba01ec41104ea09e460e8d750846029c06580c302861a0c57f894305ce096c01e808919ce128c29c846a8287260c2088d7504f230745578423014e187c49f895101de01e4003827504be275433081430842302467385d714fa2aa436286dd0c82288445f8829029225dc4758245007e35e20a4c3db05aa1b04567414393aa10443cc89f50b7e12440888ca2821f25940d6806d002226d4039893f021e094a09dc4a30aae11aa087c9eb130609543c7861f141a27ac13c825f0276275423481430f42056408b810e82870f0c12f89231392028421a83f1072e292c20280a90a2a35e40a1895101de052412889f482930d5433087590c3e001c4c088bf116e20a44228871172a0ec4574851d0a3e08dc5888177057a129c5e4414387d216bc4bb861d0d7209142aa870513e904ee0a4807908da283409d814312a105262d38a4a828728342d3826e82771e841e1861f124627241ee83e91af225dc1aa8ab30d72091460d88ed11e622ec313814902862bbc45680f101d6370c09d86330fb2) (ReplayFast.packedGroup 6 0x15341c485330d8a31021c4c883146a04742e28be307121c42303c5450bbb07942ee455d8b7e1baa033c55d0ba21d5c03385408bcf17442f343ef8d461b9a1cbc5670c0e1c7c391868b0ca9064e0c983ee831b064c0c6418f8326063a0d9c1b3072d06e60dc8396836f06dc1cb41fd83fa0e5a046c08d072d06c60d88396812302441cb40ff81fe0e5a085c10b072d06be0d783968417082c1cb4205840a0e5a103c207072d0f761ee839687db0fb41cb43e787ce0e5a07bc0f7072d03f607e8396820304041cb409381260e5a2d9c5b3072d061e0c38396835706ac1cb41a7834e0e5a0d4c1a9072d060e0c18396834b06941cb4185830a0e5a213c781084d17763c085dc8bbf1e042ef46f78f2a1d42375c7990ea11b9e3cb87508dcb1e6c3a845d58baa1d42370c6e70ea1107620e8750883f107c3a84415882a1d42209c4130ea11b7637587508817102c3a8441188221d42351c6e50ea11a6e36e87508cab1b843a8462f8f261d4220dc41b0ea11066120869a844b0f2c11243818386106214cc3810531017e120805e87171bdc317404f8716013a242c729090900f63ae803c86731d3419c42db85b626d21c4c3890ca90c1e122830686cf1d3c1b340c38d46030a193c37d14d10bf617e8326822f187c08b485f879229023e3c3d318e518a61aa8ca087d70d541f54501874e325a21cc74f0c5106ee1e881ba810f10e404344038cd6100a24fc66d093d136633684d8868f15cc1a344238f4a108a11fc3d50a0101861d5823e8043008403043b7881a0eda393c3d30e4d1b0e1d587c6818f0e94063434d869a1b0a20bc4171c150f663a9885e814b0f6405248ef8ae62cea31ec57311dd16261ef858889af189431e40ab86c6135a00ec0ab003923f639f80bc91d72be44da430186022d8a473c9d50c4a274a266c59f099923864918625123d173e2e7875091bb24fc312893c9193272431289c4918703cc0768a2281930e6c064839c84a7187c233862d0c66275432e844504a52306007855b01f604ba10ec24507a62d9451f84b083b329ac41f83550792001c10e8a3c808b15cc287821503b1010e02180450e22244a1f1c3e3072d22fe01188689137001c3af83551909226667b8774911b010402282968ba317443a8488b8696201a3e3c0ef0f8d16e6227899b1c16289a1b0cce509550a3611e8623056e0d841188223051a0b722d4c751140e16e431e409b940e026c3a88515017e1c8c34586e0837b06f41cb449d87be0ee21f4c39707d206da0acca731afe056209dc13b09390e0e227891b070500563d08287089e246c5718861072e16a414788e7002a35e2444c3a5190223c44e044c58e8a113a147c3970f42266c49189c9089e2b8c56684c505ae0a3c6bc42d789320e5c3d08923139213141f482d71af122161e68d7890eb389c312866f13a921be2d4839690c70f4c5d141b586a60f240da8a3c8e0b0b14050843085830ebc1d882c102f61c123ffc3c90ffe2eda422cb89081a182c21a423387a604dc1bb80f104651136122844d16c9056e3a88c81104e28d45f683f111ae268412f815a90871b8c38e483793c604744c9483181de25fa26bc62505560eac26b4825856e0ae451141ad87360e7414081ac8dbf24bc2af812e86271b7c1894807842a10da3ffc827107e10823fcc34b1ab51fc6206843689af135c70547ef8c421aa43164225875e369415982248fb3189450a47d1930a349c4b347c382e2059c29d8d548f1f001c3a6897a8f1726744cb89668eff14344b24767914e0ef23a5c98b10111cde39f89648e6316e43a846f99b56232206fc0df0df11c1e414803e8e0b12a440b420984120e5a186cb391902039c1e18171061a05aa247c2d90b8e123a0fdc1c303f51bf603780df0df91bc64df83be803f0e9400f439f867a0e7c21b41d183a202ea377c1c907a6155a081c103072d1bb61f483968da7008460045798af20e5a2d7c5af072d08e632f86ab0e61005e1aa875f002d06ee194823903751b1e2b383db1135083e1078396860b0c9413942fb860a1c0417c82fb11ad1b0e3418be08c87190c0ac46c18582303a35fc62d0c56091c11a884c897b1f0c0a9402d93fe168425e802c804f2c4401346bd8dc60b1455a46b38ece2382352c79f0d491ac633c8dfc8d37285c4558a3906e6361c50287728d230cf42ff468786a6306a340c6ab0fd622bc26a46738cd6256a338cd090a7d03661d5824101b103a607487368cd315542d185cd0c2e02842a08469160119961fb89a08c9f0d4c6ae464d87ee35e2321c8a7042e222a013cc5d1a2e009a31bc3d90c6d18e60288a988c6f18dc4ca834f114d18de2188cdf1329007e331801e8c5319a468644858c3e198c4c6845d130218fc131869116f50ab624282ac8c4b1bcc286461981de3632293c7a50a1b1cf4026c04d1711135e28680108077149c01d84d6876b22644f1428f851e34aa145c28b1a550b5e1da8d2a82c30584695403385ae00ca109c2131a5502fe05f8d2a8bff361469545f785ae272a2eccca71a55077e0ef8d2a8baf347c69545cb973a34aa2dacc911a55169e3218d2a8b13316c69545858f1634aa2c1c2d716d1095e16b82568af70b5c54b457992c634aa2bbc8c31a5515be4c78d2a8adb3014695418b85ae062a2b1caa31a5515664878d2a8aaf296c695454797f6))) (q (q (ReplayFast.packedGroup 6 0xdea324c6950dad12ce33a8652868f1d041a3441b85f6106c25983c088b321d433984ec87df10741f7412d8ea2116208dc4110c4a3164228839d073612c43cd812d0632046a03dc07b080a1d2a019c5690065189e2ea879a8c3710445e780a08c2700ec309460399aa1d2c0c9812d157917ee2e8879a8bcf143c33a871b0076355a0d5c6251a3a1a240d586490bcd0c3e1ef85bb0bf6180a137c20704fe104425885f708620e6c18780a70c96033406286890c3a06bc13744f3869619dc2794585841e151e20583dd08610ee620583dd07710f8e1f1808d005e06cc062817102ce15944df4491841607f42c280a689071bb4248402f811a06f40d98187030a16dc2a3802f0c350b8e10386ed085a155c0c183bd05920b8c0d981b901fe03dc241461b8592120a30ac6ed0c1f081c0c8c437086210542ab40e38b5e15a408182bf006e05c40b581b7092a038c0c886148c1b060c39440378b5e15a408180368c07102c37584330baa155a2fdc6dd0141177e13586268b77102c37345b18d8a12c22aec40b0ab9158e2e7879a89b7158c6bf84da8b1f262c38c458d87ce081c2188437082a262a2bdc5b3012606f22b9ccd70306029a279c6550e42145422c40c988220322248c56303fa082c2ab849089bb082c05344db885e10c419980a0899f085c68244b586920aa2259c57b073509d620e827485d3203417444b188221b9a22cc2a905d5110e27984ce881f288c18587691b490f6e1f98cbb1aca28ca09cc1bf02710bd62aa89f48117281c33589d4805f022c26d84d3005e0bd21a8c34f08690d1e39e8a0a86770bac37384350dba0d42175c6550dcd09fe208843484eb0b141dc425b84ea003a127c5b1085908ae2d78555041e29240de4037857e00dc0de40339012064c4538515006508a633b8c6283c728740f141e991f223cc41481e3915a302a0d5c5d10ded063e1228bbc820b1744115403b8c0606ac3ec86251416041426d8a210d32135c01d869f0b262e241e9824502b22ef44ea86610cde063c4b241ab8fb21894505810509ae00ec34f85930de626d40ac89d511fa113c1e98245043a08045de866f0451056631281e30c4a1f6450588fd089e143c01d84db0d3e164c37984d7144209141e98699177a04f432e89650e42198c4c583db02b223744f585af0ace0e0c30d8a1d0baa23cc25841598a1e136c3128a210d32164c34f803b0fb2282c47e844f09ae0f4c1228bbd0cba1c844c5833b027a25941a381e70baa08740d5899a820b18940f1403b91fa00ec385870d0d32056408284db0fb2189414f89b5111620240f48a7b0a460baa0f4c6250636085438580a703ce07a201dc62509b600ec51081e38b4627aa0d8c5a3144100ee0ac810509b61f6431284b500760a7c127834b0b1e01e610783e7086d00ee26d8105096a056401d80790a2e078c38a871303622e243ec827f111506c608284db0b261f643128b891116202410a83c304b615a42dd81b1175a0804154c4150826029a12dc2150c3600cc0f3825a83c704140ac803b0a2e12d403c84db0b261f643128b890696222c40482150e420f0c28a860d114e09fc0c981af02d6078c12dc0a70826080650589d5089e12c44578b2c80771a0c09e824f040200ea09ec6830a1e2a0201dc57300ea21e401d85e08073002403482a7007205c40b3855f0279093e4758934840308043078d8e80f301e428b84b5020a19dc0ac84db0fb2189412787170c1e14543068c93136a10dc21a88a7055212cc13f829f04b6064c2fd80f717ae029a154cb6704f6029c0f18daf053e09fe2c783e6849f19dc3128721069626d20c7c6770dee1b9c30281e71b1d01e6082867709b6063c08287d909b6148c1a0867702b2189412782a904f609dc4da85ff014201e4390842709ba18340f1829f01f205aa127c159020a1894173824f053e222c4da418f8e621aea0acc105050e1894008406399aa08543ec84111496103c28a861b0b1a177c22c81af0b7615a410a84111496103c202851500c6063c30d85df11de2cfc59188e908d209fc22141058c4a26d4312896502b204141d2860391fa113a2c7c7450b75041610a8625133606ac5258515020a07a64a4861a820b1f643128a0b035610443ac8405081e33541e185930b1a180c26b85df08b221740d78105032506ae66a83c3042a1f643128a0b09b6164c404874b081a0d3c38b812d035617543ac885d153906ae30d81e90ad206ac2c785ba82b31f6431287991046246c4b283a9136a266c0ac858307c9208e312893e8f37104437547998c4a136c3ec87990b7624fc312891b12ca18941d489b513360f9c0ac47998c4a0aac26247978caa262c20a86e68f2b221450547939af20f1422746bb801a19422eec33b1085166e12e85dd1acd133e35d859b0106111c26747858f5632da3c0c207086d1d4633a8be08e9f15542e88542893b1c1424e471b8cea1c6a394c1b905c60ef22f8c24115ca361a2f6c2410f09108e2ce84f718a10cbe36286cb05f7106c37342bf820616bc29540218d561dd43b9842317ea339432f87270c3e1bfc27d85ed0be20afc3f088a91bba18ac1b5802102a90afe32f87010c3e001c51a88b505f63714197826b1046204c15f884e83a31b2c47688f5116a29ac43f8a1118de074461d47238a9e2e321c4ca6b11061e8c003811d0b8a) (ReplayFast.packedGroup 6 0x29da062c6e10dcd02ce2d68d80813f0df402188d705260a5c1fa80b2813725fc2d58c80805b027c3a28b89032200b404f8a0b0136037c062899b08221ae44b2844f070620b4514811e818b03443a280c4819b159c37386eb0dba1b842ea85cf0142029c51085111add032e1f8840b10d62d5a062c96507520f5c35c844f0706001c1a98827105a28d43de8a290726032c13c85ed018a32e42cb859f0199037e04d81911416027c0168b89127e037c4cd8745042a104421a84310c06064c2fb8abd0836158c094818c81bf24fc2b480df098904e6154833a81bf0f5c35c8965047a2e241a983a5162a06ac5aa882d140e195451485e710ea031204dc1911416259404f802d1712037c04d899b082204e42278ae312360f540778377104e22d40ee869f1366103417582430ace143c38f86a30d36028430e85ad0361090e30f896513aa1a2c234871d020a1b1421c89f483bb25945c4899b02722b8c22783d5123603bc1bb882d1452104408fcc57023e0bac503413987ca032208fc9650cda27242278ae312360f540778bbd06ee165c2cf882d0f7a28a46c3823118da213c401811f010e090c1828c9a823f01746138305052d026e04f809b09890346088811d0e9e27d204dc19112ca037c1d48a0b1246027c0168b89000e09041ea8501104e20b451a87bd01a21a7c35586a7136610342ff8d79192a2cac04d89df04d2198c308409b9712103414e86550ace0e5c372809b05510346280882d14520d4c1ea896507522e245aa81dd12ca0ea41a983d516aa14044168a290f7a209c51a8241000e248c4e48b890cda388463685ed0462165c2cf80d108da021c64d831f17e217fc64a8d7881a31bcc4b2824107520df409f89231392275408f8c2717561d3c5f880d10271037e0c88b89127e085413780df133509be0168191141623f422783d5000e027c49f856912ca2b8c49183a51902209c4168a35116a1ef4137869f0d5626cc14e861f04d2268433180c716360cfc60081cd016702cc04b429d9712103432a85e70e3e026c15488450dc909be4b288fd089e0f54640882d14520e945718b8918ae06ac0eeca07018a16a420686551a8906ae4b283d5190220b45148c57104e220c51a8007171224fc10a89c90de619b471084d518da17b411887330b26165c2cf8617109e16fc2e88857111e27d408f846d08c2154c298411f93ea25941d2892313aa1a347118bab0cae047c14e41918e7a027a074ca35023a1c4421280ef0a9e02c40038a35192a0d4c212872307e6016453b8c5f0a3e1aca066c7c5112a021a062c8c904820f5403285ed0c5a1e9c2cb859f0c42213c484409f93d61cfc4f6809f089e00b45c480c5019a257431280e90d850336016844f013e03145c486251272264c10a8d1d082210c41cd86e7073a158c0c9864b062a0772062c0c5074e140441687bd103a28a44ae8245009a1f143368895037638843e387ef0b2e021a062c95d06a60df435c83d117120e945aa8939042a15d468e8c590cba03143e381930b26102c30e833b019a10d204fc02d13da2e2404f895d089e0f54312824103220eac418837701d320bc41687e9145227a41d5824107aa19b435586671c422ef463682311326165c2fd89e30d6224644e8870b00ba03a45d541919272264c10a80df8c4e09fa04fc95d089e18945c4809f09da0e941be83d51902209c51a8043105a28a412080070cda1aac6ee8bbd12ae31b4264830f0b2e35e44278b2b192a1f3c5f880571095027e31289e9089e0e941be83d51902209c51a8043105a28a41208353171219b43558ddd09aa2ef42f8895718da08c4264830f1272316439985971af227440d588c308922eac4f1830b023e0372016c02d0e8a00b42d781911712083c2278245013e25944e4892314161ae406f815b127e0aac0298a07117a275443a805d0e4e1e9c4858805046620b43de8a29052e271c246823105f209ca029c6b907a609143368329031e078c425881b00ae017402982e1099602143e5885111ca112c2f8415b8b5e083c2b48103057e187401a84d1092a00c206fc6b9089e0f4c4918965048a001c2d78b89041e0e944318827105a287451a87bd103a28a447980df0b0a35e43af8587165632543bc815b140e1e9c45e890d10ea141c3e9415b8cda0ca428388950992348c17040df874a16bc49f8569057e187430b844509a217442e78d87144219b40ad8a06813f1cf4016cb89005a027c1b183e70192373a04fc9eb12ba027c227819117120eac4f6804d07a60ca4425858500ba35e44e883eb0d61027e01681910c4a2e2449c89930aea09bc68e402d813e27ac4f6844f005a0e9c3128353032209141e986b914a220b43de8a2910fe037c236895d009a2d543368329112a19e413c8507161e13f461740df848a294441687bd09da257468189d0805b06444f6802d127215c435c844f0c4a09145c4820f18b2187c4b0862d116620a4186895c805b1ae422783d30c4a0d4c0038459127206ac4de895d009a27444f183a5174617b419485f1104e20bc416884b11062194514847d08e232e401640c5971215d40d58431086e0aa406280de83232e2410786ed0321189e31385568e1b120c4c9470b8a9e274236bc3c91a42257235dc6550cee1c821f0c3e106f606dc0c2812a8c27143c3098d5a8d1319542d346738202)) (q (ReplayFast.packedGroup 6 0x35e40d78131141506be1e5859d1a0104c63a1801e823710542c782a881872e2439f858d140d007e0748b89005a007c06140c7818e06bc66a401f8c3e113c003824507a2007c357865f1c2e22a445988ad110622d440f88f311aa26344f38c7f065232b40dd82e101020734208811b09621e6c36285bf15aa3714381825f04c617d435083991af204440988481071e27d20e6cbc50f15007e22783d108da04fc470877f003e031408d8a070357031c35184b0818f104400783511766029a00fc24506a632041d2801f1342209c4168b55146a1ef435480c71636073417e40c381d22e2401681ab0cbe1abc103844f048a385c45988ad103e23cc46a822506fa104408d827d040a272450583290f4a0f4c11c80c317ea127c45f82e0844b113c10b8cad1ab9085e70c896483572e2407481aa840b0fb421841ab88da2384276844f040e18944b281ab141612340eec8b31052218c4cd8411072210d20d5c625089e04fc1f68cd51336007c36286e7089e0fc42058793134103e608880f881d306ac276802d17122b1c2558ac701d2385c45688f313ce1f5a0d5c02d171203a403a801906961a0c08282ad17120d2c2178ba106f22e2456386a306961a0c38e842f00ea14940d581af87de064a0d5c77d091627aa0b1c103105503a60c6801900ea081c0b184ed158e282c3d281ab089e0f9c10180e90ce61e546bc822d169d06ae3d2824507a608e4073882b13d5063610383ed086212d43c0418b840e15240b880e70202113c04c85471af1058e1a58683020a10d204ac8b51302220c41f861f08ba02541ad8367070a0dfc29a85370e5e147c2f583af18a61124412412b85be06541d941098de6022c4ea8a0b09ee3542082cadb055903e612f839481d304041bd812b049a062c0c283bb077e107c20e82d3014e12bc10285b707c103460488892819b27d431289f28197061c51040c5933618944cc402d805a1d04158802d805a01e2058c33d023d01e668a8a0a80cf085c2b486fc805b00b405886ea805b00b41438b890162019c008827d07e2102c20a82a91af22ed406280cb13ea133c06686ed00f2113c705842511e22ee2065c28700ce09f406580cd817a113c11f80d113d5032e4f585550b5e1c22062cb890552085c01682870162019c008893f018a252437e40c5971200b40588067055218f420a8bb5100e01bc20584130abe1b7c38481af01f227ac55f8109020a064c501852880cf1e6c37582a900ce36d4062406788160aa426780cd00ce1cfc0c940678196019c137818c819b032c15484cf00ce1cf4376823b13c5032e15480c5842e019c39e81ab127102e633d8d1d127102c60168b890baa2ed4058861b04fd02c60ee80cb017207742ea85d1005a2e245da828701d209f44fa811d044a1ae405883cd019a27ac14987450ace0eb42ea8bb50b9e113c0c98245177210cc41681eb0142182c5148163053a01442768dd301890a4e5c4802d03ba02e407485d10baa2ed411280b113ea03344f583ad050e09f44ea854f0e8a113c0c98bdd0c3103365c4802d0b7e17442ea8bb503ba02c435c89f5041e10cc1f3844f048a2ee44f58827105a16bc4418a29052622f42768dd301990a4e12286b9050e09f43a9811d171227542a7844d0a6613cc399808b0c5902c635c89f5050e09f43a9811d124635e4052844f07a60d4c12289eb149e209c4168a3514522d5c1c982430162153c4ea80cd08d6385c12984ec8487083c1ee8432844b17445c4802d03ba02e407489f5050e09f43a9811d124627242ea8bb50b9e16fc2eb811f089e0f54077832706a614044f58827105e20b450e8a3511061fa451488f3072608946bc875f048627542b38293014e033430f826b1852147c14e84ed1366197c6e9885f0c5609242cf884c853b1a8c09e40c5818a19f46b84293842e144430e85930b4a26cc3bc42438ea604742a7872307b214cc29b805908ea11c43998cbb162218c2112c3df093903a62ea8bb50ba2143439e8dff06de10bc107860907861d5c32e867b0e7e36fc30f883101d235e434884731c2d03a63558a8d147a217c21e857f104e20bc416859f0fd228a44f18993123203a44e840b983ba02e4065cdb5017a382a05ccb89081635e405c83cd0d721d7c15480a907e2077401685d5176a0a1c121823b1392248c13e80cb06b620d450b884114722ee41d78779089e0ae403c859f044908ee39e899304762ca406542438ba2063205ccb890552077401680b9099e0f946eb40b997120aa410b840b1af20fc40ee85d10b7e00b41438243031a09bc4e4892304fa032c08e875306b620d441d888113d60f64299851d098a285c0c880b9176d09be2058d790552085c1f8850d0e7a1cfc355844f15f6064441a8b571325090e5c4840b1af21d7c15482170c5e07742e8802d050e15240c6854f048609f44ea89eb019614441a688350c3a26cc51c85930b5e0f3c3bc42438e7a37fc38541dd971200b42ea81dd0822186c1b741dd971217540ee836f042a065a0eec5d10552085c0cb81ab90661bf20cbcddf127d06461e4875f142e210451c8a3d07621de40738173032e164c1f4418d93ea1cf44f141298eba1d6c043411f841e1bb421940df847a1ae41be835316ca1f1c39383d3104e20b43b68d790be228d441f8a29190a0ec426180431656236465c81c70b02) (ReplayFast.packedGroup 6 0x8c27b8869068a03d42ca85c100ff03542c5404997120eb4103801f003619545c48287000e12c41758139159a266c1f88429015204b443a80de8003085c00082c7089e091400d8b89005a012403f850d0cf61d5c357873d0a9236b44bc89390a4e16744c381f50cfe15746bc407f889e0b1c000804907a209140168a0b002209f414f86b90b3a0d4c683878d106a0292024c01b005a0124286867b0e7a2b1c3ab86af1c3e1944362897913a2149c4f3866b09ee332a024c3d1048a006c5c4802d1392248c505827d0d720d4c4f580491af2102c17584ed13ce1e9447c88f311ea20a4456887f06ea039c07980ed00122754045810909ee31b431683230dfe00163118004809327ac1a9859d0d72248c4e483d1048a1d7c4c3877901ce03cc07688ed11f223d441f87fb103e04ac15b82b90f5e00244ea8443081e0c2c65d81f700fe067a004c0750cfa2a0c4158d91176a096a000c217089e091400d8b89005a000428681310e7a35e400489791272149c00b856b06623752004cb8900361cf433d820719d6358c13b8009086a1bac1b782a103ca033c0b340099712006420a82a9176a01bc292800901fe2d4a000c2c7089e09145c4802d1392282c008827d0d720f4c0248101053e209c4168a1d146a207451488f3014a161c3ba8b511a2e367c5fa80008093282c1e986b904fa006c5c4802d040e27ac08181630092275404584ed09ee1e940438d7908160f74216831f176a2d6c0c18593036d021e1a983d3048a1ae44be8375027e248c4e4875f06c22dfc66688ed11e60c8c195883f115a09e4636862d08921b6431188cf01ea1ee40be83f5043d012600d8b89005a19dc32a834b0d7637a4096871d086a14642c1841512be24dc37b853b0bb500063968d7910e618cc024881909da19ac0438001004a0b8416f832305850296505801b171200b43d28a070cee19541a58de90e3a148c1148c3505d50266004810711bd006e0168b890036026406381cd014a0d8c28580c915922ffc4f340c9805a2e2400d8099018e0734052850b07ce032469981bb07520d7a0ddc93f11ba25043578527091a04c44568d7911e6161a052c4ed0e6e02940dd81db07961cfc0fa865f0d5e187c4e48923141609f43d289e70b3a1d7c1ad88ed11f223d466888b50ff621fc11a8247142226ac18883db0f56298c0bb87ce83b71cfc49f41bb8e6e0f9c0dd8349176a0aa40fe8430814b35e420580a4839b189405e809883770f9c0c6c42f086e082c15440c78e860262024c34b0091026600d8b89005a113c04c8663058e031c0dd818d1c2e22cc456882911e61b0c4f3894083770a1c50582ab0b3a1f1a063c663018e06343578e17195a22cc456881111e623540dd83ab07d62b4c6bc825f0b761a84362899d0a4e13620ddc941031606be0988d78831b189449e8a090756149c39340c78cc60a1c50582ab0d720f4c3938b550f4a0d545038d7907ba01241f7834f0ae50266227824500362e240168099125a25943bf86af0cbe385c45688f3018e259c29383d313ce062c0328d7912aa102c1ee820c818f31f404cc44f048a001c00d8b89005a0b1c06383d10252143432f8e17115222cc45688b5105223cc4f3894101de02641bb8d790a361a8419781428253113c1e882450c3e09f45058011053e24fc08086b9089a16740fa80ef105e20b450e87bf145223cc0d186330ef202040418128818f113c063811b0a1a1abc70b88ad11e604c46bc8d150317149c672413188160f742dd86eb086210bc0ed8afc8237113c13e89d51416004414f844c818f113c122846d018e13b470b88b3105204042b583eb1af20ee418a85ba8203113c13e8a0b00220a7c5b240c7889e091430f86f30c4a0d2c47088dd04fa282c008829f0d720f4c5b28827105e20b450e87e9145223cc31980c701d603c408d875f0ef216642ef884c818f031c080811b809235e2080c00719ca30a44c3857f0b3217cc3f18acb04a2045442987d4818f01246bc8ce50ebe17bc3bc404988160f741f784330dd6076c26e401b91fa006a00fc11b085e337c218401b80362e24016844f003e0a1c33182c700921abc70b8329115a2354061873d13a213dc20187030b621e2a024c663089e239c2868a071416012435c83d3040e031c2ce8acd031d01265038a0b03ba2cb200fc44f005a012470b88ad11e6007c4f38095858e01e200fc01b171200b404a82170032007c074cdc104f9007e1038e17115a235447986af003e1cf44e889ed0f4a100c672831f1af2102c21a401f9c2e22c443288ad11aa03a421d865f000e187c45488b5131a2754505801f063e100a074c2070a92062c03782a9086a0c7c1528757018727542018a0a812b2e240c68c7c8093113c00d8b89005a239c46488e10efe1434276827d0696007c1e88a1514161ae4596859d115a23cc3bc875f1af2102c52e8b1307de029a00fc3530cc2001c30f8207031a1e0421a8a0b07860f741f886b9165a11346bc803d115222b43af883f185223cc1d783b119ca1de415c80db0bde16643d980950fa9006e061865f0d5e2e2400f873f01d200b44b289c9124608f4194813114161e946ee88ad11e623544f38bf50b0e136410383e702021b346bc86c506f606fc205801b04ae10b410686e5061201243e140c381d2007c0618b890e7e00b44b28a070c6e)))) (q (q (ReplayFast.packedGroup 6 0x34607783d503ea167428688c9140e1dfc06285b9104e20bc50e87e90f7e23cc45c819d02e6034407ccd790816037e1ef83ba81a303bc0fa83d50b3a0674003875f1356217c0bd84cd0d3e1a9c34487b30c3e1f5461440c3834a0ef202ac00100aa2e2204fc10b112502163d286ab0cda0eac12088d111b6234c51a88290026010c2cc80d880ab1bb402a843103fa155c21740558dda0212009ca3911562c22002c013032e113c120809500022e2401680550b3a0f5404f866d0d561e943bd8af311e6234c45689570cce18b439680c30e7a31642ec89191346274427b8004818719b404a86ab048200b43d2859d07aa1dec47988ad0c5a1cb41188e210cce255c67080ed01e62bcc4698d2100022e244918acd0f6e19c442a8d79018611b422584f5000b33341c680048187248c33680950d56090401687a50b3a0f543bd88f3115a18b4396866712ae1dac4ea810909ee0c940028ccc813f14345c48a07089e015404f81ab1599027e5038b890356014e4cd844f00022e24503840d00a635e420583df085d014e503807d000202541ea8c81143a23cc41687bd104e20fc51a802d0b3a0d4c4e48241000e1d7c59587790d4e1adc04f826904c2014c160407d80022e2443a8663018d00f637683430aae0ccc0c1818901a206ca009c107089e004c0cb401f8e7a24fa009cb89012a00040168013042e00045c4801f1af2102c1ef855904ea003a00fc09507aa001c1aa801e800b1aac4c380ed0d56261c636862d01e6001200fc0950ebe2e24000833d005a167435588cb11ee228c47a887f11da20fc3d2801f0e7a2b1c48c89d10cd613dc03e8b7e803f02543af8b8900020cf4016859d0d56232c47b88a311ea21fc47988ad11da22d441f8a350f4a1dac491827d13d600f400f89d5018613dc03ec38d0dfe1b1403e84350dca07ac700407d87e20aa41d880a902ee208200fc9eb067a01d4541801f03d6084400782a900fa19f412d407d8f4a187c6ee822d054e097c18c86450c821b9422d838b1c01007e19e882b003e03e201ecb8900020cf4379865f011603fc004801f849603ea009c50d09da1dfc46488e104fa00444f5840d003e17646bc801303d6084400781ff08561a8c37285bf007a197433b868308d2239c03e869f0e3e146426984ad09a2176c2ad854502ae14aa03ec61f0ebe0f54003859d0ef223b447c88f311ee30a43fd88ad11461ab4315862d088e08b411b807d06d20674517817902f613e43d887d50a9617e203ec59d0ebe0f543bc88ed116a28d41a9800710be039c07680df0f62097c3ef8981024500f638e87211bd20b9c1098518802717646bc875f06a6007c20689eb11c223241ea80070b3a10d41f882a9015201bc082865d0cee1a0c30f88e7002600f434f86a70d6e04b43fb882711521ab403e80e702e2257c2a4855b022227d422e8755174a09ac12a407d86ea08b411b82a7061612dc0d0807d05e104b630f875f107e22d461483b1075e05e40bd8177057a29dc290826d130100f63af83d5000e1de401e88ed11e620fc45683b1075e18ac316817902ee111c58882bc8027103400f8435055201bc08286830cee1974209841507e21d7c1ea859d025a1a9c35b8131187e2edc073822d11be037c00982848263187c1a98827105a28d441f8a2911ae0ec4356826b061504b61a9800710be06440738835144a257a07cc43507e20aa403782a701f205ba082c105055e0b9c344410780022e24376860f031a0cf449640ff8cfa36ea06fc01f067a0a9c03782a9086a003c0b286a3063a0b9438f851909a22fac29540c991ae0bb446c40c78caa103409640a58dda0cf43c04087856227b2042c4150aae063202acb8900021852029c3f105d5012650586251411000647e80008037257400c8992800300b422780010092014c02a801b0a1a02141d58dde810b19b435783d1048a07a44f38d1480371894143801b005a1cf462c804d08b227b44e885270845015639d805380920004143844f142a282c02982ab089e00040248a151416014c566802d0b3a1ae449183d1048a006c5c48055140e0ca433689e70f4a27ac67088ed11f223cc0848c5112e603cc076881f115a11b427a89f50d7e273417085c10e5a1ccc0ca858a80ab195400f82fb0325014e016859d0d720f4400d8b89031e21d43368a070caa1e5c0964049971206bc5c4802d0036113c00082c70092014c1e2850d0d5e0ca433680550a4e1d7c31481e107560e9436284b11261015633683290d5e0f141438245000e25041d58bb903c6209c416881b146a1ef4514828d05c20b7424987d115a6225428382b30d2e021464a8c4680a70a1c4e48923141624fc15580551af2102c1758053140d01561e986b9050e0aac49f8923139209143af8bb9104e20b450e8053103a28a44798a07051a161c3bc86550b2a16642f985ef00aa239c096831f13160b8416e81bf05660ae434b88731b860db202ac6b917722874479858707a61d7c3bc85ef0be616642ca882d145220bc3f48da90fea015407589cc80930b1c000828700362e2401680490c4a1cf462c813108b235e43c9850d0d5e0ca44f685270ebe2d7427b89d080932e240d7844f058e282c1e986b9124627245c4813f0002091401683ad0ebe012450383290cda1e94314836111c6334c54a8b5d159a23b439986210c46) (q (ReplayFast.packedGroup 6 0x45c48a07089e002c0168033009600ac3b588e11192085403580c5159a08742c989eb0d8e15a443a805480d7335430184050325015600087590d720f441228007074a218c2f681e3104e20b42c985970b3e206c4808a351452185c6118cb90b7e213c64488d704ca1e42022c569042a02cc02284bf0bcd012e0158a070d720f441228001171232ac2ce88f911e620a445686c310c624fc062804b0e6a2dac54e86330cba21d40388513088a2a0c251404b800200ac65588f91052218c06289eb0d8624fc47988ad103e23b42ce87a10eb21ae41e88245000e23844648d371c0e039c07980ed0096013e66e89f4809729ac00085c5199e36ac0258291046232e43c2404b94d60b74170869501060654151851d0b1500ae1438a0700021d6435c83d111c223245c4848d10ba00ac45985930b3a35e441489eb0d86218c49f80c5098208542b4807a8067281c000802d0eb21ae43b5800b089e091447088c917121dfc13e801106a627ac027803311ba040414f8827105e20b4271821d1836220c3f4881d1452164c2cb859f0d8e239c02a8733009618b202ac67707a2001c000806b1aae015428480a104f61774631852280d7001c2a4855513ea0c9c08e87830a65015633b86171aae16fc28a805513ea04741fc40558ba61962025c0ef06a60f44122800714be18cc23f847b17d221dc0a881f30332012c3da82df056a21b2019c04f089e002c016827d06a627ac5c48a070efe0d2c3b5803300022e243ac89eb0d720f44122800711c223243d08cab0b3a23b447c88f311ea23dc5358829115a228c70380e701e603b400488e70886014c26f88990c6611dc23d8d3103860d9430085c503d607dc4fa85210f6a156c17b812e80a729ac00086210c46273409387af0df20d62027c44f001600b4000875904fa27ac008877f140e1ae43b58245000e2e2430f805302522374080811b053e03bc413882f105a159c09e87f9116a29ac3f48a290d8a1a6401d858304a605fc45e845b08d617840f58647009e052a029c9eb06961dac02980338066222a029c61f089e00041a989eb06961ae43b583d1048a001c3d08cab0b3a137c47688f911e623dc100865d146a22d441488ad11462a0c03a8b31055a381c319852504be028c073844500d602640b6813b08b607ac08884f10c8e37dc1ca402b848a315c0158707116500ae07680f306aa00043b283d1048a315c45488b3107e08bc40f812b0f5e308c1598a8707f61ed2012c6650001002e286844f005a009414388e111922e2450389eb0056083c2d788bd11ce21d40ad88dd05560174029837d00aa002c39a83550fea35e445984051022090c18f89c680170f4c35c818f00ba09142f88a550892111c413882d0f7a28a42838297138e1fd465c823106421ccc2d0800b1c22160408980eb01b901561e986b9091a2d544598355102235e44e38405063e090a029c8dd00ba0a1c22782ab07a61ae412280071192031432788630be2209c4168449146a1ef428389c701121eb2015c3d30d720a1c12288e1119200043d08ab311f220a440f805311ba0aac5b682330e8e29e43938bb9102a0d5c015866f109a129c26382e105be0c84161405387a600043d08ab311f220a443180c511e622b42468a070d7223844648b890092239c43a87f51b0e111c35c83d300021e8455988f3115a361c103813f11f2204440f88ed14d620fc122800719aa0f746bc83551176319c1468b83005203d406a821f07e210d418f898b05c2030434b8928809327ac0818207150605c4018c071153900b61638048804b113c1228b890a1a13b43bf827d00220d2c1a98025009200b410789eb0b5e22f44738031162a014c4138d79146a090c1ee899507e2229c46e8515084a0bd430e40318b5e22f414f8569020602cc295803102e1014e00083f707a60d4c1228b15043a11343ff87dd104e16041598a35107e09c456e880301ae071c3f6402d889e009402483d300021d64286827d06a62e24276877f0696004400387a10e8e2acc14f88ed11f223cc103883f14d620a44568e0713d6058c4738b2d0cee00b46bc83dd1a9e1024453806f01321492016c3f70842072c34e8b8307621d8c15c86d501aa06043f988cc804b1f64276401d90de16440db400191fa0004227400582aa053c02c811d022a1f4c3ea4001800a02540008b89005a01541ea801d07561724002805501de02541ea802d0b3a07d45c48001003a09041d58377105e1efc0ce817309fe239c029841101be2384464802d012a0f541208377105e1efc545859d033a2874479882d1452209c3b5800117121d7c59e885f099a149c4d986a700fa031c30f8631004a03fa029c005005a2e24000809500aa00741d5850d00a5007607783d503ea167409f80ab0d5626ec46588f910521fec280819d04fa05cc06880f90822041c00e80df81be35e200ec59d07aa1aac46588f91052140413e80ef03ea1fec545819d11da001c44d8b95135633040bd8249046e041400e4107922215ac48b401d8b3a1aac46588f510fe23e43e088ed116a26ec3d281f50f521f24083810d0eae0e742a481111bb200740a641078c3e1b346c580ad1041041632f873d168a257207cc13f082e2642068c85f01f102ae09f850d09da004405580d081ff22d4003835502f60c2c427826304460aec46386490c81) (ReplayFast.packedGroup 6 0x1640fc87e716dd01062a884f70cd60d4c00386ab00021e843ac8a6d0dfe17a446888db14d620a43e0878918f62d7c0a7815507fa08dc0eb40058aa213dc3358353000e1aac00087a10eb2002430f86cb1a6a07445368ccd11a2236c469877317ea171c45a8a5f0f8222ac2f48a111bba0dac002403586fa27ac286800100121cfc0178b89010e113c49c8133067a1e843ac89d10d0a00d40248041106e278c025813517c617141c480f10dda0fc41ff83fd0fc2227421680b503d612f2020c0070ac20102025c37d0012000441b89e3026a2f8c1c486ed07e21f841274049800e1e843ac85490a9a278c020c46514ca299a01ac9d10a1a0004004873f026626f448c80070d561e843ac861f0cbe1b2c0e8802111a229ac1d083b4805f257400080870f421d643b5800911fa113c5c4833d003227ac28686ab006a316433d80e902c224644e8866b09ee01042e5802f114a0f54655859d199a2dfc47b86cf03de228c30085fd0a921ad416540418cf61e843b58d790b562b142e289e30aca0102017c2070dda156419e85cb114e229407b802e80831d643b58d790b562b1466685bf0d8a2f4c64988a4806b021c4f5850d0d5600045c48009067a1e843ac876b11fa113c30f865f1232006c0e88cab1a7a1bb410385ab0ab2229c046802f0a7a033a015c2770a51008e30f80010d961e8c6e989f1115222b445a8a6b11aa2d34493898d1b160d6456c845f09ea13ec025400b842a080a004c02b1b7e00045c4802b0012010400580350f3e1d643368329047a1abc3e683d300921cd421f8af11ba23314582897d0e7a0dd447988f5015e202c01188ad04f216f423c891913260a54039825f0e1d0026015873f0016000401a879f0eb20104336802b0012113c1e98cc509ee2912024c3a50e4d0106020873f0055010601580090002002c357844f006a1d643cf83d315e223e441480410e7a09141e98cd1009225741988992809309141e98cd116ca0e9c05c895c808300ac39e844f006a002c000879f00122e2402089d10cd61c9c00d81331271010600586af089e0914000879f07a62bc447988ad1002012433589190081012600489d0806b00ac39e89ed0e7600ae4f584c5124627243eb800b000200ac0398d7906521a94143879f00121bcc0458b8907a6348457b8acd05561b1437d8148805727ac3a280490fae259413e8011001600043cf89eb00122754379808b124627245c486af089e026412283d3022e0d4c10a856912fa2bc470388ed11e6039c41f8a6b115a00d403689370c6a01a4222844708920afc295802b0b4616b46bc8a21114e01fc09780a7137e03941e082d1112501fe19b827b059e1ba418e40498fae09f400589eb00122754379808b124627242628041801613dc000879f0eb21abc12283d30f9a0d4c578897d16fe1ccc310862311da23cc7038323065629ac4568d830c6a111c2248b9b109e1eac2ca807e802f1d346448bcc8013002439e80090092002c357800101021d643cf83d70fd623b447c88f311ea23dc535881f102222b443f88a3010619e400b823d065219b46628c2301c208c465c84d905ba2004249863509e21b143678445185a194412f82950082014403984a30586152469688130b3a2e6c1c04017802e0022041c0010eb2002c02483d70f3e1fac47a887f11e622b44768a6b116a002435786cb0c3e197c3a4848d19a2221c637898d1c2e3334493891d0c560cac16c844f09761ff439b8b9b1bfd02066f28009809211b400586af0002272449187d70eb21e7c1eb87eb11f223cc47a881f115a21fc004823d065219b4039823109b2374416e8cb90c6a124c367808109dd00264f587d700920f5c2368083001200043ac800b0f3e1fac47988ad0d5e1b2c30f865f19a2221c666862b048e0cac27e408384fa27ac3eb80010eb2002c02483d70f3e1fac49189c9010600263a287d712ca09f400889eb00021d64005804907ae1e7c3f588f910522e24227809906a61eec004407d943a2e02024c001001602543ac879f011201246ff857100fa1a9467a407d8e6e113c12283d319a233d2024c0011712002c04a879f13d601244f58095171209f4008807d027e1d1404cc00b00021e7c227829f0d0d0226044873d0112002c000809501321a9462c8dbf001600043cf83d305aa348204cc089002f025439f800b00021e7c3ac844f048a0f4c3f58cd111f220a44ae8b8918b21e7c2b5801716ca35e418189928113002c00080950f3e2e244f5808900931a94262828707a634841558049159902264f58095171209f403e874500160004227813306a61d1a041c0010e9a23d443f88f3115a23b453588b500161e7c3ac86af0d96187c32f8ddd18de284438086ff06b2123a03ec965127e01ee103816280971e8c42b885b109e1ee43b085c718dd002e005804a80df167c2238b410ef1002e0058625017901ae10785af1179015626081590ff100ae1e5835b07ee1084015869c8097142c0054033886e10bc10588a680571a5419a401d8b3600746b3400b8a1a000401687590d72113c00583d1048a23844648b89140e00cc143802b0096015446e82ab0706209c4168a1d146a1ef440e8a2911e6308c3bc85930b2e167c4f586c711ce21d402e8231197209e414b89c7175621b4190880514ee09cc0f683ff039e04640ba81d280ab))) (q (q (ReplayFast.packedGroup 6 0x9744fa403f80120f7c01f8051898a01261a383d5006900b62628009005a120c005804911ba239c02e83ab11c200b410780090dda16bc120800710ea00041a38759018a193c0288d7907922edc1fb87ff1112209c41682ff146a20fc3de8c9507622a6404b8173015202dc0dc81b70126039c3f884e91af60db2028c049005a0024376803e809300b41a38035079235e40288048808f1b2c45488ad183229ac46a8047112d014600486ed080a14e410785af0e7a01442bd80cb036d014600486ed080a15b40254049868e002c01a83c91af200b4004805101ce042c42480fd00b20eac0244059928a2242028c20f0dda16bc0de81b7011a060c453855708590126000800b021e1e7c3ac8353139e1aac3798241000e21d43b582871672209c4168a1d146a29ac34987bd145223cc63682310ee613242d0857d179a1e1c14c86c50e22097c329873d0d1900b6005824110ea00041a3875900120f5401a88c911c2237447383ab01de01741bb8827105e20b450e883f14d61efc3de8a2911e62a6414b825f05f200b41be86a11af201242a780550b3e165c028861f08ce098c35686a7061612a45928c0e80a3165c2cf835507aa090400380510ede18b41188621044e09ca02accc1012e07cc4a6405180021d6458e8d9f1abe072c35b81c4809303bc1ea824107560ddc41787e90012323453781510382025a016c00b10ea0d1c1ea803511ba239c02e83ab01de09041bb882d0f7a2a6414b82f9143a23cc514882f0f7e209c41f8a3511c2232400380010eb200240628353114209840248d7907ee3254016809703e602b426681a305821dbc635404980120f7c01fc73d0c86281a01ac00b068e0a1c000879f1a421cf4155402d94d628d44e083390d3a097c71186c50cb500ae01f8179060d00662bc803480172a7c016801900921cf44da80750e7a0024000821500f6002c43c844f068e03ec1ea802b0a52097c0ea4035837a14ac0db8091030a110200cc73d136a00b437980490e7a022c0048001042a006401a87450f1e0e7c4d989c9124609f44ea8a0b089e0d4c3ac879f07aa33cc47688f3107e29ac45680511af20fdc2108c8314c6139c0bc817b060e238c037862d01e62732028c001001208541cf873d14161e7c3ac801907be15641f88407114e30ec03385cb118101261a38b8900721d14024873d053d0126004844f00920f243488d78809703f404f40498072002419e802d00021e7c67988ed11f220a43488041889e28d40218a6b107e00043c7800915f635e44078371036a076449883f101de047a01cc73d002100b6016877e806f2024525806302bd00d600486ed006900b6286802d136900d61048036805b00242768341005a143401a8569042a00642ec84350166015446488e104fa239c0208049036200e2020c009014a13ac2ec8d7906b601542278341042a10d41f8888b0786000400c878f0ad202cc3ac861f0cc211a402089f508ba012c45488ed0d5a00e42c987790d4e1adc0288981174a22dc088887102d6095410d80fa80a30d6c136826b05822dec22940398ad20024000861703ce109c18b803908ae14ac07d824b1b4d012e22e86610c3e0d6c0008759001220fc45a8a5f15d2260431f851f0a3a1a54136826b06020c1c5d580f31549010602a8569042a02cc0048341086a176400c866909ae288402089e1001200040f38605084e0c6c05f404180820002024c5170095010630b81e70626109a01ac4ed00120d04016850d04fa004449f8745089e382c1a980350a1e01ac2b386830ff2184c1ea80ef0076135c36388bd0b9a07ac4fa846b023a12840288b76806b113c49f8e0b11c22324004834111ce00d4020804913ea153c02c820f086d012633b80090aaa012433484d71442012e36d85a6808319dc004800107be01040258d79104e27d41fb8a350aaa235c024825f0cd2129201ac44f06a624fc70580010e9a00241a087590c3e1984234806913ea01cc01a850107aa03bc413882f105a28d441f8a5f0f7e28a4356806d1af2140c6a7870503d60ef42b78173033501b61fb8add138201b41d840738cc2187c1a980010eb200241e186ed07be01040778d79104e20b454683f7146a20fc514823f11ae0ec4356806d822a09ac0bd872a80d3198430f835300021d343ac80090a9e047422e8d6d0e7209ac025805901620fc42128a191072209c454887d18f618fc368825480b30f5430c8d59064d012e004800107861bb41ef864d064d00d62aa8034809316b42848d5680830f0c4e186ec806b3444115402f9786181c2a0402392ba021c3b5802f00022e24004833d13d61cfc286844f0d5624e409980351326008c335804106061e746bc85ab045a07a40c5404189ee19ac00386ab00021e843ac876b0d9634d466688d10b5622d40a186a08047274404e89d1000e1aac00087590ed6197c365802313c60e8447f8903147221f469e81430d4216aa011c65f0d0a14b4011822d028a18ea01ac9eb0a1a0004004873f005e2e24043844f127204cc4de89190d560cf43d08759006a19ac27b80050cf612242ca8599008203c407589cd00921b244368b110c5a22a41c487e480931aac37f8ccd11a60dac6254041923200044de84890b3216542a8866b009614b402086cf0d9221cc427885708c6012464487b903e204644dc40498aa2) (ReplayFast.packedGroup 6 0x23c0ec402580120cf42e5804b0922003400486ed0016000401b8433004a0b6c4fa401d801a00641a3800d0032007426240259246002c000859310de12242cd89d4803b003400c873d0039007e37681fd0416155c45380a7058a030c179401d848200341d5800b00021e8400486ed1336248c10c8d790b1200cc0fe85568033002c0008919132627b44f5828300461d341d487590f4236fc35582410cda0d4c04289cf18c200642ca8599003a03640308b3916da20d440588ff004a1eb41ae82610282300200ec00b0002209c4168a6b1452360c636884e8033002c00087a107521d641a989cf0cda0904355874d008a1dcc00980eb01e223cc41a880b115a1eb41ae82310531000e00180db0d81003600c82c7001a00b400f800d005a1cf400488fd00f2357400b801d001600043d0844f0012081c37681030af61cf414383a5021e2b8c1478a07043221bc2068d791442135c16681df05de15dc0488258805b264c4f6800b000223f42278283021e008a006c019058e0032014c1fd0416029c45386bc801b00340058023003e002400580230e7a00760528964801b002c0008079002e1e84006401792461cf448c400d801223f42278d5d06a60e9400080790eb209043c786ed001608646bc8017032e081c00e80290cde1524016873d02060b5c4fa857b005e164c437800d0b6a077c50389b3007a011439284190866112441a83f1019100b61d282830d56012401640298012002c00083a5048208646bc86ed040e007402682830e7a040c16b8a070af621bc014404d840e0e94000875904820024376800b0cda1aac27b8049005a1cf408182d70af6164c4378725002634c4510844711fe170c2e3868f09c100b600083a506a61d644e782070012002c12082191af227ac01685c30b8e0b8c1f888a707c6039c0228b390b32209c53584e4803b081c00486ed00160004020873d0206275400e89f4808327ac62c89d0802f002403c800b1aba000447e844f074a090410c8d790a5a171400b85490a96065c000878f089e00243768207005a010439e81030b6621bc4ea8a2103be0b3401e86f1086605a403888a6802f000400585c500f2002447e844f04821e3c1d282191af2005c46e802d00821cf42d9886f140e00a62da8a20802f002c00088fd089e0e941a985c50eb21e3c33680290d56273c27b8d3114da16542cc86c9109e012400b8a771912241c4828121107a220450740498cda002c1968c6100b6236c4088b74808300043c7844f00160024016873d051d00b6103800b001200044f582e307e2229c5c883e3120e039c6a140298cda23f42278353074a00043ac86ab139e065c53080010eb2002447e844f06a60e943c7800b150631644f5828f0832164c44f88ff03f5006e40187cf00ae0cb44ac40198012120a005c00b13d625e40058019127200244f5873f1b7e001c0008b89009a189448c876b12da1e7c00d895d067a37fc34889d1134616ac335835519ca23b447c88f5107e29ac414887f1706072c05d86cb06623754020401b801627ac02680010f3e006449c80091b7e2e2414383ab0dae34846bc83d500910066004800b13d636fc00380011712013431289191a3a176432e89a306aa1cec4bc85ab12da1e7c67988ed11ea20fc45a8a6b10fe072c014895d0036006433d4029801627ac0268001171225e43cf80090e7e36fc00385d913460d5439d85ab19e623b441f8a6b03962e0c47988ad11f220a445a862512da347432e89bd12320904314807d013600b41188d870052264c3868a9d01da02a45d74049841e1622022c0010eb21e7c355877311f223cc41488ad16f20dca01dc6ed0c1a155a01bc1bd036e02440c2818703be224a01ac2810dc612ca016c0010d9637741448dc4804b000451187ab09ce31a41968c8880330024000861f0d96284405d400b971200240128569042a002c2d786ed02060064071400b804a1cf410a8569001600241a38035140e10340598037004a1cf40058215068e00d450389230e8a2b8c227813f018a00b4413882d146a1ef4514803b08da011430f866304d2017c36986308077002c00480250e7a0d1c2b48745089e085401a80c5005a209c41f8a3506a62b3450380b300021d641ea800713922b8c43a89d5007e00ec2c985a3177a288435380491af20fdc3ff89c116560884160404985161bd42da403b805a209c535883f146a0d4c000875907aa001c00486170c3a16fc28a803b1af20fdc3ff89c116561e441108695058100fe35b806e8077229c145403580021d640048745089e0f54003873d12462724571879f16c21aac67986811a4223b447987350c462b3441f8a6b00fa14fc07980ed1af22a743d78c83039602a43da402d87aa3202012c02d004a01ac4c480250e8a113c10780090dda16bc0168567068e00d41e48d79003215e439e804a804b1d1422780491312002401680250e8a113c024803f1af20d1c1ea800b11ba0eac12080ef06ee20b451487bd105e1efc41388b511c2001c2b3840d0a1e01442c985a300762c7c38f865d0cea1b1430f863f0c8218c422d8267088a126c02a863880a3143c12080070ace0a1c36388bd0c3e198c62b86310d3e111438f852b0d8a01dc538863e807f0f7c26d4025805a0d1c005805111ba031401f8d79098a00041fb83cf004a08fc39e8111023a)) (q (ReplayFast.packedGroup 6 0x23cc4568c570d6e1a9c47b88a311da29ac45a87a1048216743ac83d50eee111430f86811246198c003846d08a227d423585c510f627e41f88013073614fc12f8d790c8a319c577852f05d1004e541800b03d617f4278849b02ba0e72008c2410006002c00083ab10c1003e39e8347001200045c4800d0e8a113c0018011127e19c46bc8355078e1d9449180390482001c00587a1195623b447c88f5107e29ac414887f1706319c1ba80f301da003c33686810d56188c6308bae801f00240008b89001a1d14227800300720904008893f0ce235e41e38355001632ac47c882906ea03b407980e711e622b44768a6b0f421d944918007140e003c4ea8875007e014c3168aef0d4e049c151851d009d003e004800117121d1422780390482000c3388d79078e0d540058cab11f220a41ba80e7150600c40b88035001d004600680010e8a113c01c82410006002c1d58861068d00360068003000227ac6df89930016008c1d28241093225e2006cd5d00021d143c7844f068e0d4c0008003001600243ac87a107aa32ac47688f9146a20fc53588290a02005c39e893f001a35e41fb8b83084237bc34e89fb07621a544fa85bf02f200ac2ad854301e604441808221072900365c480090bb1000e5c48003000b272439e89bc80070b1c03c800506fa003400580010f42004400980150e8a000c22783ab0482125c6bc828700121014376820c802b198c000874900161e843ac891913d60a0c39f8dbf0d56199c09986291a49000e00880130cc600043a4800b0f421d64002837d001a1d1422783ab00061aac3338629008d000e00880050e8a113c120800d0756004c331800b00021e840018065079235e400a862513110056004874500160004503801509ae0062001c8e1001200143a2844f001616642ca85930022004c33180010e92187c3d08759001a1bb434f86a70ee2000c6bc83b7080a007c216400390da007441687bd105e228c4138a6b107e12a440b87b304820eac00580090002319c1aa8b8315de29dc00187d500ae171414d854d08a9006637684050a720082009c011001600043d08759000a003400486ed0032004c48c89eb0506122439f8dbf0d5619b409986290e4a09043b980271af20114479840501d603c44568be50a7208c425c88c480270064008800b00021e843ac800506fa00343a2844f000e0eac1208497004a1aac3368ad7008a1dcc00988a301d603c4479880b11a623fc456888d112e08c436787ab1c22006c14b8147038500966bc80090e8a002c00080250d3e2624312801509ad009600486ed080a14e439e8021803e1bb4503802d081a012c16483bd034e0bca00cc0050022002c00685930042009c3a280190aa215342f180250d561cf40058009000200a44ea402580121d14227800b0002238447380250e7a00a600a859b13e9009e00580010f4200244f582830e7e36fc35581330c5209040328d79080a1a84140802703fa00ec0e4402789ba1bba00cc02100161664008800d0e8a113c1d582410032009c48388ff1052204444680d8804f006435580110e8a113c12080070042002c00087a1004e1b246368921115a17946944027800a1d142278011001a0eac00580010f4200643148d79080a348400385990b2a1d641be87b3108e009c5c88dab080206fc01486ee804f002c0028011001a0eac00087a10c5235e420286ab0042002437685e50d42097c013831f085a00a610581ac804f287c69d4019802200240028745089e090400683ab0042002c2cc859500021e843ac837d11c2009c03283c91af2101401486210c5a22a44598a6b0f82204400c88e700ba0a6c14b82f904be0e8c0888da102a607c404b40198e8a113c003800b0002006449086c50e7a002437684050a721d140058001140e00545c984d71442012c00f857a8053238412083ab000e00043d9887310da1f7c42c80290546241c47f8829115608c43168dc3180d00a61d5800b000217142e385e50bd2006423188e700ba121c43388290f822db4092402791c2002c2cc859500021a9c3b8802510da00742e285e50032216441788e708c6219464f4021801616642ca8593002200043d08759001a002443a866d050623843a2844f000e0eac12080190e7a281c01280210d1e16d41518d791256241a012c007001616642ca80010f421d64353877110da0a8c47d801c804319b41418875001600240008a07002a135c510817f0126141200ec2410756312452140198506002c00085bf0b8a359c0664011800a0044005873d004500160068019068e003400c8d49001600043d08009001a006400e8745089e1e3c1d38025000a143427688e1004e1bb42bc804b004207f4105801f014e229c26b82c5030e0ef2010c40d0dda00dc0168517059a0bcc04681a90ecd001630f83a70cbe00140218ce31319001600086cb0cbe1aac30f83a700161e843ac8009000a074467987730042234446d88d3116a29ac3e088ab184230ec6378ddd070e178c2f4836b029d00960068009003200743a2844f074e002c00087a1004a143427688e10efe00a4013cd7907ee0f2410c80d30b2a023c0ec813711da009a014c40d0dda16d42e5804b005200b601b857b10de2882012c00d0032007439e86ab001a00243a2844f074e002c00087a1124625940128d7907ee034c672859511da) (ReplayFast.packedGroup 3 0xa003c4f58979000e003c4f58dbf0016008c120800105061e8c001875907aa3342003c00f13d63794004800f13d636fc003800b00460904141866d00021e8c3128919001a2e2400187590b3a0f54655801112da2b5c3408b6b11da24e467087330c42188c338804101e603b46bc803f139a049c18587da801f1cf43eb800f000200343a2844f00720904003800300161d643d0859d07aa32ac3bb88ed11e623dc44188b5115a228c62b86b7002224fc00989d508d211246cc89f50b8a1214237401380022e2400680090e8a113c01c8011127e003c00580031956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296210 : (runProg 6 (evenMask 217) (s2296210,get4 s2296210 0) p2296210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h50 h60 h92 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296210 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R Z4159 u60 60),Z791,Z791⟩,(R Z1574 u32 32),Z2461⟩,⟨⟨Z264,Z3706,Z264,Z264⟩,Z961,Z1839,Z2691⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R u7 Z1145 7),Z2035,Z2881⟩,⟨⟨(R Z621 u5 5),Z4030,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1347,(R u37 Z2285 37),Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z823 1),Z1597,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z328 71),Z3760,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1002,Z1869,(R u50 Z2754 50)⟩,⟨⟨Z512,Z3932,Z512,Z512⟩,Z1183,(R Z2086 u42 42),(R Z2910 u128 128)⟩,⟨⟨Z677,Z4051,Z677,Z677⟩,(R (R Z1392 u92 92) u123 123),(R Z2351 u42 42),Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z879 50),(R u101 (R u65 Z1692 65) 101),Z2616⟩,⟨⟨(R u71 Z363 71),Z3801,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),(R u37 Z1909 37),Z2795⟩,⟨⟨Z548,Z3958,Z548,Z548⟩,Z1221,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z710 7),Z4088,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1499 u89 89) u125 125),Z2383,Z3339⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,Z919,Z1788,(R u50 Z2650 50)⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨Z581,Z3994,Z581,Z581⟩,(R u57 Z1253 57),Z2257,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z746 71),(R Z4127 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1532,Z2435,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4163,Z797,Z797⟩,Z1582,Z2468⟩,⟨⟨Z284,Z3721,Z284,Z284⟩,Z972,Z1844,(R Z2696 u114 114)⟩,⟨⟨Z482,Z3888,Z482,Z482⟩,(R u71 Z1158 71),Z2051,Z2886⟩,⟨⟨Z637,Z4034,Z637,Z637⟩,Z1359,(R u37 Z2294 37),Z3233⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z849 65),Z1634,(R u50 Z2560 50)⟩,⟨⟨Z334,Z3775,Z334,Z334⟩,(R Z1018 u92 92),(R u37 (R Z1888 u5 5) 37),(R u50 Z2760 50)⟩,⟨⟨Z522,Z3938,Z522,Z522⟩,Z1195,(R u122 Z2162 122),(R u57 Z2921 57)⟩,⟨⟨Z687,(R Z4062 u60 60),Z687,Z687⟩,Z1402,Z2362,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u50 Z884 50),(R u50 Z1728 50),Z2626⟩,⟨⟨(R u71 Z368 71),Z3821,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,(R u37 Z1913 37),Z2808⟩,⟨⟨Z562,(R Z3965 u32 32),Z562,Z562⟩,Z1225,Z2223,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z719 7),(R Z4097 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1507,Z2401,Z3372⟩⟩,⟨⟨⟨Z181,Z3661,Z181,Z181⟩,Z926,Z1814,Z2657⟩,⟨⟨Z441,Z3866,Z441,Z441⟩,Z1121,(R u101 (R u71 Z1988 71) 101),Z2845⟩,⟨⟨Z594,Z3998,Z594,Z594⟩,Z1302,Z2262,(R u57 Z3124 57)⟩,⟨⟨Z754,(R Z4136 u42 42),Z754,Z754⟩,Z1540,Z2439,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,Z1586,Z2479⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,Z988,Z1853,(R u37 Z2703 37)⟩,⟨⟨Z493,Z3899,Z493,Z493⟩,(R u71 Z1167 71),Z2055,Z2892⟩,⟨⟨(R Z651 u69 69),Z4038,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1364,(R u101 Z2317 101),Z3237⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z868 50),(R (R Z1655 u92 92) u128 128),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z339 7),Z3782,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u101 Z1898 101),Z2767⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,(R Z1206 u32 32),Z2191,(R u57 Z2925 57)⟩,⟨⟨Z698,(R Z4072 u32 32),Z698,Z698⟩,Z1470,Z2370,Z3323⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,Z902,Z1753,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z387,Z3826,Z387,Z387⟩,Z1067,(R u101 Z1932 101),Z2817⟩,⟨⟨Z570,(R Z3977 u60 60),Z570,Z570⟩,Z1231,Z2241,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z725 7),(R Z4105 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1517,Z2414,Z3385⟩⟩,⟨⟨⟨Z185,Z3668,Z185,Z185⟩,Z940,Z1822,Z2666⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,Z1125,Z2011,Z2858⟩,⟨⟨(R Z598 u92 92),(R Z4008 u42 42),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1311 u58 58),Z2266,Z3178⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,Z1553,Z2450,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3525,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z806,Z1591,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z319 71),Z3754,(R u71 Z319 71),(R u71 Z319 71)⟩,Z995,Z1865,(R u101 Z2729 101)⟩,⟨⟨Z499,(R Z3921 u42 42),Z499,Z499⟩,(R u71 Z1174 71),Z2059,Z2904⟩,⟨⟨Z667,Z4046,Z667,Z667⟩,(R (R Z1388 u89 89) u92 92),Z2343,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,Z875,(R u37 (R u1 Z1666 1) 37),Z2600⟩,⟨⟨(R u7 Z343 7),Z3787,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,Z1905,(R u50 Z2771 50)⟩,⟨⟨Z540,(R Z3951 u42 42),Z540,Z540⟩,Z1215,Z2201,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z702,(R Z4078 u32 32),Z702,Z702⟩,(R (R Z1495 u89 89) u125 125),Z2378,Z3328⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,(R Z914 u114 114),(R Z1763 u114 114),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z402 1),Z3830,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1077,(R u101 Z1938 101),Z2832⟩,⟨⟨Z574,(R Z3984 u32 32),Z574,Z574⟩,(R u57 Z1245 57),Z2252,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z739 71),(R Z4115 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1527,Z2427,Z3401⟩⟩,⟨⟨⟨Z189,Z3691,Z189,Z189⟩,Z948,Z1831,Z2681⟩,⟨⟨Z469,Z3879,Z469,Z469⟩,(R u7 Z1135 7),Z2029,Z2869⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,(R u122 Z1332 122),Z2270,(R Z3183 u58 58)⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,Z1568,Z2457,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,Z4160,Z794,Z794⟩,(R Z1577 u32 32),Z2462⟩,⟨⟨Z267,Z3716,Z267,Z267⟩,Z966,Z1840,Z2692⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,(R u7 Z1146 7),Z2048,Z2882⟩,⟨⟨Z628,(R Z4031 u60 60),Z628,Z628⟩,Z1348,(R u37 Z2287 37),Z3221⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,Z833,Z1598,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1003,Z1870,Z2755⟩,⟨⟨Z515,(R Z3933 u60 60),Z515,Z515⟩,Z1186,(R u122 Z2155 122),(R Z2911 u128 128)⟩,⟨⟨Z678,(R Z4056 u42 42),Z678,Z678⟩,(R (R Z1393 u89 89) u123 123),Z2356,Z3272⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z880 50),(R u101 (R u65 Z1698 65) 101),Z2617⟩,⟨⟨(R u71 Z365 71),Z3805,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1049 u5 5),(R u37 Z1910 37),(R Z2804 u114 114)⟩,⟨⟨Z549,Z3959,Z549,Z549⟩,Z1222,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z713 7),Z4093,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1500,Z2385,Z3351⟩⟩,⟨⟨⟨Z178,Z3656,Z178,Z178⟩,Z921,Z1791,(R u50 Z2651 50)⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨Z583,Z3995,Z583,Z583⟩,Z1288,Z2258,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z748 71),(R Z4132 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1534,Z2436,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z4165 u60 60),Z798,Z798⟩,Z1583,Z2470⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,Z974,Z1849,(R Z2697 u114 114)⟩,⟨⟨Z484,Z3889,Z484,Z484⟩,(R u71 Z1161 71),Z2052,Z2888⟩,⟨⟨Z644,(R Z4035 u32 32),Z644,Z644⟩,Z1361,Z2299,Z3234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z859 u89 89) u113 113),Z1635,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z335 7),Z3776,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1020 u92 92),(R u101 Z1890 101),(R u50 Z2764 50)⟩,⟨⟨Z523,Z3939,Z523,Z523⟩,Z1198,(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z688,Z4064,Z688,Z688⟩,Z1408,Z2365,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z891,(R Z1734 u42 42),Z2627⟩,⟨⟨(R u71 Z369 71),Z3823,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,(R u37 Z1914 37),Z2811⟩,⟨⟨Z567,(R Z3971 u42 42),Z567,Z567⟩,Z1226,Z2228,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z720 7),(R Z4098 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1508,Z2404,Z3375⟩⟩,⟨⟨⟨Z182,Z3663,Z182,Z182⟩,Z932,Z1817,(R u50 Z2659 50)⟩,⟨⟨Z443,Z3868,Z443,Z443⟩,Z1122,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨(R Z595 u92 92),Z3999,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1305,Z2263,Z3158⟩,⟨⟨Z758,(R (R Z4137 u42 42) u60 60),Z758,Z758⟩,Z1541,Z2443,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,Z1588,(R Z2482 u128 128)⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,Z992,Z1854,(R u37 Z2710 37)⟩,⟨⟨Z494,Z3905,Z494,Z494⟩,(R u71 Z1169 71),Z2056,Z2897⟩,⟨⟨Z652,(R Z4041 u42 42),Z652,Z652⟩,Z1365,Z2329,Z3257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,Z869,(R Z1656 u128 128),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z340 7),Z3783,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,(R u101 Z1899 101),Z2768⟩,⟨⟨Z531,Z3944,Z531,Z531⟩,Z1210,Z2193,(R u57 Z2926 57)⟩,⟨⟨Z699,(R Z4075 u32 32),Z699,Z699⟩,Z1472,Z2373,Z3324⟩⟩,⟨⟨⟨Z155,Z3637,Z155,Z155⟩,Z904,Z1756,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z389 1),Z3827,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z2824⟩,⟨⟨Z571,Z3980,Z571,Z571⟩,(R u57 Z1239 57),(R (R Z2249 u42 42) u60 60),(R u57 Z3015 57)⟩,⟨⟨Z728,Z4110,Z728,Z728⟩,Z1518,Z2415,Z3386⟩⟩,⟨⟨⟨Z186,Z3670,Z186,Z186⟩,Z943,Z1825,Z2678⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,Z1126,Z2022,Z2859⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,(R Z1312 u58 58),Z2267,(R Z3179 u58 58)⟩,⟨⟨Z769,Z4143,Z769,Z769⟩,Z1564,Z2451,Z3447⟩⟩⟩,⟨⟨⟨⟨Z35,Z3530,Z35,Z35⟩,Z811,Z1592,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3756,(R u71 Z320 71),(R u71 Z320 71)⟩,Z996,Z1866,(R u101 Z2742 101)⟩,⟨⟨Z500,(R Z3922 u42 42),Z500,Z500⟩,(R u71 Z1175 71),Z2060,(R Z2906 u128 128)⟩,⟨⟨Z673,(R Z4047 u60 60),Z673,Z673⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2344,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,Z876,(R u37 (R u1 Z1672 1) 37),Z2611⟩,⟨⟨(R u7 Z344 7),Z3789,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1034,(R u37 Z1906 37),(R u50 Z2772 50)⟩,⟨⟨Z541,Z3955,Z541,Z541⟩,Z1217,Z2203,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z703,Z4079,Z703,Z703⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3333⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,(R Z915 u114 114),Z1765,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z405 1),Z3832,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1080,(R u101 Z1939 101),Z2833⟩,⟨⟨Z576,Z3987,Z576,Z576⟩,(R u57 Z1248 57),Z2253,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z740 71),Z4117,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1528,Z2430,Z3403⟩⟩,⟨⟨⟨Z190,Z3696,Z190,Z190⟩,Z950,Z1832,Z2682⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,(R u7 Z1137 7),Z2031,Z2874⟩,⟨⟨Z609,Z4017,Z609,Z609⟩,(R (R Z1335 u89 89) u92 92),Z2271,(R Z3184 u58 58)⟩,⟨⟨(R Z779 u32 32),(R Z4150 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1569,Z2458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4161,Z795,Z795⟩,Z1580,Z2463⟩,⟨⟨(R Z269 u5 5),Z3718,(R Z269 u5 5),(R Z269 u5 5)⟩,Z969,Z1842,Z2693⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,(R u7 Z1148 7),Z2049,Z2884⟩,⟨⟨Z631,Z4032,Z631,Z631⟩,Z1349,(R u37 Z2290 37),Z3231⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z840 65),Z1604,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z331 71),Z3763,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1015,(R u37 Z1875 37),Z2757⟩,⟨⟨Z519,(R Z3934 u60 60),Z519,Z519⟩,Z1189,(R u122 Z2159 122),(R u57 Z2919 57)⟩,⟨⟨Z680,Z4057,Z680,Z680⟩,Z1396,Z2358,Z3278⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u50 Z882 50),Z1712,Z2618⟩,⟨⟨(R u71 Z366 71),Z3806,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,(R u37 Z1911 37),Z2806⟩,⟨⟨Z558,Z3963,Z558,Z558⟩,Z1223,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z714 7),Z4095,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1505,Z2388,Z3352⟩⟩,⟨⟨⟨Z179,Z3658,Z179,Z179⟩,Z922,Z1799,Z2653⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3854,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1111,(R u37 (R u7 Z1973 7) 37),Z2841⟩,⟨⟨Z590,(R Z3996 u60 60),Z590,Z590⟩,Z1299,Z2259,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z749 71),(R Z4133 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1537,Z2437,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,(R Z4166 u60 60),Z799,Z799⟩,Z1584,Z2472⟩,⟨⟨Z287,Z3724,Z287,Z287⟩,Z977,Z1850,(R Z2699 u114 114)⟩,⟨⟨Z487,Z3890,Z487,Z487⟩,(R u71 Z1163 71),Z2053,Z2889⟩,⟨⟨(R Z647 u69 69),Z4036,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1362,(R u101 Z2304 101),Z3235⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,(R Z1653 u92 92),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z337 7),Z3778,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1021 u92 92),(R u101 Z1891 101),(R u50 Z2765 50)⟩,⟨⟨Z525,Z3940,Z525,Z525⟩,Z1201,Z2170,(R u57 Z2923 57)⟩,⟨⟨Z696,(R (R Z4070 u32 32) u42 42),Z696,Z696⟩,Z1447,Z2366,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z892,Z1749,Z2630⟩,⟨⟨(R u71 Z370 71),Z3824,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1058,(R u37 Z1915 37),Z2813⟩,⟨⟨Z568,Z3972,Z568,Z568⟩,Z1227,Z2230,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z722 7),Z4099,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1509,Z2409,Z3382⟩⟩,⟨⟨⟨Z183,Z3665,Z183,Z183⟩,Z935,Z1818,(R u50 Z2660 50)⟩,⟨⟨Z446,Z3873,Z446,Z446⟩,Z1123,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨(R Z596 u92 92),Z4000,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1309,Z2264,Z3161⟩,⟨⟨Z759,(R Z4138 u42 42),Z759,Z759⟩,Z1542,Z2446,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,Z1589,Z2483⟩,⟨⟨(R Z298 u69 69),Z3746,(R Z298 u69 69),(R Z298 u69 69)⟩,Z993,Z1857,(R u37 Z2716 37)⟩,⟨⟨Z496,Z3906,Z496,Z496⟩,(R u71 Z1171 71),Z2057,Z2898⟩,⟨⟨Z657,Z4042,Z657,Z657⟩,Z1367,Z2332,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z871 50),(R (R Z1657 u92 92) u128 128),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z341 7),Z3784,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1027,(R u101 Z1901 101),Z2769⟩,⟨⟨Z535,(R Z3945 u32 32),Z535,Z535⟩,Z1212,Z2194,(R u57 Z2927 57)⟩,⟨⟨Z700,(R (R Z4076 u32 32) u60 60),Z700,Z700⟩,Z1473,Z2375,Z3325⟩⟩,⟨⟨⟨Z156,Z3641,Z156,Z156⟩,(R Z912 u114 114),(R Z1759 u114 114),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z392 1),Z3828,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1075 u69 69),(R u101 Z1934 101),Z2829⟩,⟨⟨Z572,Z3981,Z572,Z572⟩,(R u57 Z1242 57),Z2250,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z733 71),(R Z4111 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1519,Z2418,Z3388⟩⟩,⟨⟨⟨Z187,Z3675,Z187,Z187⟩,Z945,Z1828,Z2679⟩,⟨⟨(R Z462 u42 42),Z3877,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1128,Z2025,Z2862⟩,⟨⟨Z600,Z4013,Z600,Z600⟩,(R Z1313 u58 58),Z2268,(R Z3180 u58 58)⟩,⟨⟨Z771,(R Z4144 u60 60),Z771,Z771⟩,Z1565,Z2452,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z814 1),Z1594,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3758,(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,Z1867,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z503,Z3924,Z503,Z503⟩,Z1177,(R u57 Z2076 57),(R Z2907 u128 128)⟩,⟨⟨Z675,Z4048,Z675,Z675⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2345,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z877 50),(R u37 (R u1 Z1677 1) 37),Z2614⟩,⟨⟨(R u71 Z361 71),Z3791,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1038,(R u37 Z1907 37),Z2783⟩,⟨⟨Z545,Z3956,Z545,Z545⟩,Z1219,Z2205,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z704,(R Z4085 u42 42),Z704,Z704⟩,(R Z1497 u125 125),Z2381,Z3335⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,(R Z916 u114 114),Z1773,Z2647⟩,⟨⟨Z410,Z3833,Z410,Z410⟩,Z1098,(R u101 Z1940 101),Z2834⟩,⟨⟨Z577,(R Z3990 u42 42),Z577,Z577⟩,(R u57 Z1250 57),Z2255,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z742 71),Z4125,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1529,Z2432,Z3412⟩⟩,⟨⟨⟨Z247,Z3701,Z247,Z247⟩,Z952,Z1833,Z2683⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R u7 Z1139 7),Z2033,Z2875⟩,⟨⟨Z611,(R Z4019 u32 32),Z611,Z611⟩,Z1341,(R u37 Z2278 37),Z3204⟩,⟨⟨Z787,Z4152,Z787,Z787⟩,Z1571,Z2459,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,(R Z4162 u60 60),Z796,Z796⟩,Z1581,Z2466⟩,⟨⟨(R Z270 u5 5),Z3719,(R Z270 u5 5),(R Z270 u5 5)⟩,Z970,Z1843,(R Z2694 u114 114)⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,(R u7 Z1149 7),Z2050,Z2885⟩,⟨⟨Z635,Z4033,Z635,Z635⟩,Z1358,(R u37 Z2291 37),Z3232⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z843 65),Z1605,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3764,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1017 u92 92),(R u37 Z1876 37),(R u50 Z2758 50)⟩,⟨⟨Z520,Z3936,Z520,Z520⟩,Z1194,Z2161,(R u57 Z2920 57)⟩,⟨⟨Z683,Z4061,Z683,Z683⟩,Z1397,Z2359,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z883 50),(R u50 Z1724 50),Z2620⟩,⟨⟨(R u71 Z367 71),Z3820,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1053,(R u37 Z1912 37),Z2807⟩,⟨⟨Z561,Z3964,Z561,Z561⟩,Z1224,(R (R Z2222 u105 105) u123 123),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u7 Z716 7),Z4096,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1506,Z2392,Z3353⟩⟩,⟨⟨⟨Z180,Z3660,Z180,Z180⟩,Z924,Z1813,Z2654⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,Z1120,(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨(R Z593 u92 92),Z3997,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1300,Z2260,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z751 71),(R Z4135 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1538,Z2438,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1585,Z2476⟩,⟨⟨Z289,Z3726,Z289,Z289⟩,Z979,Z1852,Z2700⟩,⟨⟨Z491,Z3896,Z491,Z491⟩,(R u71 Z1165 71),Z2054,Z2891⟩,⟨⟨(R Z649 u69 69),Z4037,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1363,(R u101 Z2311 101),Z3236⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,(R (R Z1654 u92 92) u128 128),(R u50 Z2564 50)⟩,⟨⟨(R u7 Z338 7),Z3780,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1022 u92 92),(R u101 Z1892 101),(R u50 Z2766 50)⟩,⟨⟨Z526,Z3941,Z526,Z526⟩,(R Z1203 u32 32),Z2172,(R u57 Z2924 57)⟩,⟨⟨Z697,(R Z4071 u32 32),Z697,Z697⟩,Z1469,Z2368,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z901,Z1751,Z2639⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,Z1064,Z1931,Z2815⟩,⟨⟨Z569,Z3976,Z569,Z569⟩,Z1228,Z2232,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z723 7),Z4102,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1510,Z2411,Z3384⟩⟩,⟨⟨⟨Z184,Z3666,Z184,Z184⟩,Z938,Z1819,(R u50 Z2663 50)⟩,⟨⟨Z452,Z3874,Z452,Z452⟩,Z1124,(R u101 (R u71 Z2000 71) 101),Z2856⟩,⟨⟨(R Z597 u92 92),(R Z4002 u32 32),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1310 u58 58),Z2265,Z3172⟩,⟨⟨Z762,(R Z4139 u42 42),Z762,Z762⟩,Z1551,Z2447,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,Z1590,(R Z2484 u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3752,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z994,Z1862,Z2722⟩,⟨⟨Z497,Z3915,Z497,Z497⟩,(R u71 Z1172 71),Z2058,Z2901⟩,⟨⟨Z659,Z4045,Z659,Z659⟩,Z1384,Z2339,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z873 50),(R (R Z1658 u92 92) u128 128),Z2594⟩,⟨⟨(R u7 Z342 7),Z3786,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u50 Z2770 50)⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,Z1213,Z2195,(R u57 Z2928 57)⟩,⟨⟨Z701,(R Z4077 u32 32),Z701,Z701⟩,(R Z1494 u89 89),Z2376,Z3327⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,(R Z913 u114 114),(R Z1761 u114 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z398 1),Z3829,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,(R u101 Z1936 101),Z2830⟩,⟨⟨Z573,Z3982,Z573,Z573⟩,(R u57 Z1244 57),Z2251,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4114 u42 42),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1520,Z2420,Z3390⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,Z947,Z1830,Z2680⟩,⟨⟨Z467,Z3878,Z467,Z467⟩,Z1129,Z2028,Z2865⟩,⟨⟨Z602,(R Z4014 u60 60),Z602,Z602⟩,(R Z1314 u58 58),Z2269,(R Z3181 u58 58)⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,Z1566,Z2456,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z817 1),Z1595,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z327 71),Z3759,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1000,Z1868,Z2753⟩,⟨⟨Z509,Z3931,Z509,Z509⟩,Z1182,(R u57 Z2080 57),(R Z2909 u128 128)⟩,⟨⟨Z676,Z4049,Z676,Z676⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2349,Z3266⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,Z878,(R u37 (R u1 Z1678 1) 37),Z2615⟩,⟨⟨(R u71 Z362 71),Z3792,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1044 u5 5),(R u37 Z1908 37),Z2794⟩,⟨⟨Z546,(R Z3957 u60 60),Z546,Z546⟩,Z1220,Z2214,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z705,(R Z4086 u42 42),Z705,Z705⟩,(R (R Z1498 u89 89) u125 125),Z2382,Z3337⟩⟩,⟨⟨⟨Z163,Z3653,Z163,Z163⟩,Z917,Z1787,(R u50 Z2648 50)⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1101,Z1957,Z2836⟩,⟨⟨Z579,Z3991,Z579,Z579⟩,(R u57 Z1251 57),Z2256,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z745 71),(R Z4126 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1530,Z2434,Z3427⟩⟩,⟨⟨⟨Z261,Z3703,Z261,Z261⟩,Z958,Z1834,Z2690⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R u7 Z1141 7),Z2034,Z2880⟩,⟨⟨Z615,(R Z4025 u42 42),Z615,Z615⟩,Z1346,(R u37 Z2281 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,Z1572,Z2460,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296210 ok2296210)
