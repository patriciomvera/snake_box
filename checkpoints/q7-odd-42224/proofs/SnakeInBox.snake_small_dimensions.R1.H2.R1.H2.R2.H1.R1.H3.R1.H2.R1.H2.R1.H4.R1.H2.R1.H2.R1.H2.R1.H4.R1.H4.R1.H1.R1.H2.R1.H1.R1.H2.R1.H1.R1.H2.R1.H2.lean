import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 119311441748167) (lf 1859795)) (node (node (lf 1204243) (lf 1695936) (lf 1204243) (lf 1204243)) (lf 12953493673) (lf 140202833862871) (lf 115457138711701987074490430)) (node (lf 10805813403) (lf 140200686117039) (lf 9076870068535266394278) (lf 3375413)) (node (lf 99517413499043) (lf 1679437) (lf 132507057627309) (lf 3506533))) (node (node (node (lf 11074117765) (lf 13892812828) (lf 11074117765) (lf 11074117765)) (lf 106114751783081) (lf 53332287332377) (lf 7986667575)) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (lf 7010609527555859234970) (lf 15101321377) (lf 3227907)) (node (lf 12819112095) (lf 565315) (lf 136905372803301) (lf 3277119)) (node (lf 127004935774371) (lf 909391) (lf 132507192090855) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 15033761888) (lf 92918464454789) (lf 92918464454789)) (lf 3557187619) (lf 1794203) (lf 8389615707)) (node (node (lf 47832447000599) (lf 138552693194836) (lf 47832447000599) (lf 47832447000599)) (lf 106115557187757) (lf 15504007331) (lf 3244303)) (node (lf 123705863954589) (lf 55531042021381) (lf 16040943787) (lf 3457357)) (node (lf 10994520702001000833058) (lf 1008921229322190992) (lf 111225898279995991998988336) (lf 3473789))) (node (node (node (lf 1302673) (lf 16644472884) (lf 1302673) (lf 1302673)) (lf 93091568025196665124454420) (lf 16980287645) (lf 9372081034554964132026)) (node (lf 32437539397651) (lf 34638576148527) (lf 1062977070778040516) (lf 3440925)) (node (lf 15235063971) (lf 12101532535098593296452) (lf 68726792429645) (lf 3244383)) (node (lf 130303739076749) (lf 1744981) (lf 974931) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 9076798002144061571222) (lf 8389566565)) (node (node (lf 10134659219) (lf 15302393956) (lf 10134659219) (lf 10134659219)) (lf 16711688361) (lf 140202699612319) (lf 1148555360443678910)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 9076870067985174806694) (lf 3506485)) (node (lf 125905692598437) (lf 14027432133) (lf 139104127393965) (lf 3424615))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 136903762043093) (lf 16712130743)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 9224218816401005428890) (lf 1013431976446263456) (lf 3326211)) (node (lf 14966579355) (lf 1614019) (lf 1080992019110461608) (lf 3211591)) (node (lf 11342766245) (lf 1958095) (lf 140203773485287) (lf 3391859))) (node (node (node (lf 24740152582149) (lf 2031784) (lf 24740152582149) (lf 24740152582149)) (lf 3691405331) (lf 15101288605) (lf 8523833403)) (node (node (lf 7896026205551422750854) (lf 16644833376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021037) (lf 57731139264581) (lf 3358995)) (node (lf 123708011454621) (lf 954875284410613892) (lf 1941613) (lf 3375445)) (node (lf 129205167038635) (lf 6107603027) (lf 1085498367919587504) (lf 3383707))) (node (node (node (lf 2214731785) (lf 13087719478) (lf 2214731785) (lf 2214731785)) (lf 34638307581975) (lf 1135026967093543068) (lf 14020102025499227619388)) (node (lf 102815008792731) (lf 69823216705567) (lf 1062975421309026468) (lf 3359011)) (node (lf 15235113123) (lf 745549) (lf 110016382146554406048989228) (lf 3375457)) (node (lf 8707709976289488486540) (lf 102762974708232082422267924) (lf 1007667) (lf 1572999)))) (node (node (node (node (lf 1597587) (lf 13892780056) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 1777753) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 16913006716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1116992775226982552) (lf 1843297) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 7584161895) (lf 3424567)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 9298226494919463764140) (lf 3391851))) (node (node (node (lf 581639) (lf 12483625018) (lf 581639) (lf 581639)) (lf 132503030833297) (lf 1008925627905638552) (lf 16577781975)) (node (node (lf 117110136348821) (lf 15034081376) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504349) (lf 6778806307) (lf 3482023)) (node (lf 1318945) (lf 1613893) (lf 7315742763) (lf 3424585)) (node (lf 15637815465) (lf 62128917192781) (lf 9372026984762365821102) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 15101239501) (lf 16980599019)) (node (node (lf 18143619751945) (lf 138553766936676) (lf 18143619751945) (lf 18143619751945)) (lf 106115557073053) (lf 59930162274341) (lf 3473689)) (node (lf 2617548835) (lf 98531217821735768159698950) (lf 68726792478821) (lf 3490133)) (node (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (lf 11437512784544503578646) (lf 69825498701911) (lf 16980599021)) (node (lf 120409073868947) (lf 11732696719070832476190) (lf 108203214782563847118798918) (lf 3211559)) (node (lf 55528894275619) (lf 1794253) (lf 139104127639781) (lf 3490145)) (node (lf 3288719399) (lf 14564368581) (lf 111830139851395718072385586) (lf 14228185172)))) (node (node (node (node (lf 2483200005) (lf 11275567132) (lf 2483200005) (lf 2483200005)) (lf 1369121227842879504) (lf 6510288983) (lf 8523800663)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (lf 94905178115550791936065562) (lf 12987084341976450596896) (lf 70926889525345)) (node (lf 6375596055) (lf 12953575585) (lf 128108608659625) (lf 3359035)) (node (lf 56628540203047) (lf 15906480269) (lf 69826572574823) (lf 3375473))) (node (node (node (lf 1630343) (lf 1376335) (lf 1630343) (lf 1630343)) (lf 132504104607889) (lf 6376087579) (lf 136905708339416)) (node (node (lf 1237015) (lf 16913129596) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 15504023779) (lf 3547567)) (node (lf 53328528777241) (lf 6778691653) (lf 15906726115) (lf 3244363)) (node (lf 25841543503907) (lf 132506252353741) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 95118293049477) (lf 13087703092) (lf 95118293049477) (lf 95118293049477)) (lf 11363464594523139899412) (lf 15101173917) (lf 17114816731)) (node (node (lf 10330573015638421438472) (lf 138554572243056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3244315)) (node (lf 87650737709102135901454371) (lf 4765294601) (lf 62129722662957) (lf 3424599)) (node (lf 59926403964965) (lf 14698602707) (lf 958547) (lf 10201653272))) (node (node (node (lf 14026940553) (lf 16644522042) (lf 14026940553) (lf 14026940553)) (lf 12953510057) (lf 105785658228184424664121374) (lf 115457138711704186634747998)) (node (lf 10478020867438799962132) (lf 140200686117051) (lf 128108608643271) (lf 3309867)) (node (lf 55528894275589) (lf 1794243) (lf 132507057823949) (lf 3375461)) (node (lf 4228243499) (lf 103367511432038939215151126) (lf 2023603) (lf 15436144742))))) (node (node (node (node (node (lf 1106053) (lf 16912539772) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 122610110881991) (lf 1859763)) (node (node (lf 1543675923) (lf 14228652116) (lf 1543675923) (lf 1543675923)) (lf 16711688373) (lf 123710025162911) (lf 115457101795695841518534718)) (node (lf 10537361557) (lf 140200686117023) (lf 8781695141208057757862) (lf 3391797)) (node (lf 125905692565667) (lf 7315497029) (lf 139104127590605) (lf 3539301))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 132503030849705) (lf 5973385241) (lf 17114800375)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 9224227824150620029098) (lf 123710025179345) (lf 3252619)) (node (lf 14966595743) (lf 581699) (lf 132506789388457) (lf 3326271)) (node (lf 127005338443943) (lf 1712335) (lf 140203907735787) (lf 3506545))) (node (node (node (lf 684626317392527492) (lf 15302197348) (lf 684626317392527492) (lf 684626317392527492)) (lf 3557187603) (lf 14967070875) (lf 8389615675)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187741) (lf 15772442787) (lf 3260687)) (node (lf 123708011454623) (lf 125908377247941) (lf 15772442795) (lf 3227987)) (node (lf 10994736874783114616866) (lf 1080978823360118928) (lf 111225898279995991730552880) (lf 3506557))) (node (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 11363716799950764670996) (lf 16980222109) (lf 2072701)) (node (lf 50031738724379) (lf 34638576148511) (lf 1062977070778040484) (lf 3490077)) (node (lf 11476983971) (lf 12101460473105837752328) (lf 68726792429613) (lf 3277151)) (node (lf 6936768500368374268044) (lf 12544308436063486623812) (lf 974899) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 12886147096) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 9076770979996205891734) (lf 8389566549)) (node (node (lf 12013707411) (lf 15436611686) (lf 12013707411) (lf 12013707411)) (lf 16711688345) (lf 140202699579551) (lf 1148555360443547838)) (node (lf 1302559) (lf 140200551866543) (lf 1908841) (lf 3522869)) (node (lf 125905424130181) (lf 1712333) (lf 9298240007368016167116) (lf 3457383))) (node (node (node (lf 73735) (lf 11544100908) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 136904298930391) (lf 17114783975)) (node (node (lf 46732801122309) (lf 17047249022) (lf 46732801122309) (lf 46732801122309)) (lf 9224227823600260169882) (lf 1859683) (lf 3350935)) (node (lf 12819095703) (lf 1630403) (lf 1117024664621465768) (lf 3227975)) (node (lf 11879653543) (lf 1712209) (lf 131407411994799) (lf 3424627))) (node (node (node (lf 24740957921293) (lf 16912810108) (lf 24740957921293) (lf 24740957921293)) (lf 3959840803) (lf 16980336853) (lf 8255266875)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 59930162520101) (lf 3375385)) (node (lf 123708011454609) (lf 1026932878448541828) (lf 62129722712165) (lf 3391829)) (node (lf 102816082649251) (lf 5704933395) (lf 8892402629997261095088) (lf 3408255))) (node (node (node (lf 3288473609) (lf 13893025846) (lf 3288473609) (lf 3288473609)) (lf 65425170161703) (lf 1826911) (lf 14020102025499227553852)) (node (lf 102814874558611) (lf 69823216672815) (lf 1062977070777794724) (lf 3178789)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 132507057873125) (lf 3408225)) (node (lf 8707709974640019669132) (lf 12544308434414017740820) (lf 811091) (lf 1105987)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 53332287348821) (lf 7852433461)) (node (node (lf 1220629) (lf 17047224446) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 12987084341976450662480) (lf 70927023841393)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 7584161893) (lf 3473719)) (node (lf 8412526037914533249156) (lf 13758931085) (lf 1957999) (lf 3441003))) (node (node (node (lf 1122439) (lf 1573032) (lf 1122439) (lf 1122439)) (lf 106114751733905) (lf 1117015867454554264) (lf 16577650871)) (node (node (lf 6641530511650192507012) (lf 16107823216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860085) (lf 7181492323) (lf 3490053)) (node (lf 18144022470681) (lf 5704884293) (lf 7449960491) (lf 3457353)) (node (lf 15637749897) (lf 7584096337) (lf 9372026984762097385646) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 16644407340) (lf 95117487743109) (lf 95117487743109)) (lf 6863008549520194945170) (lf 16980386005) (lf 16980599003)) (node (node (lf 10330573015638421454868) (lf 16644882534) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139101174472877) (lf 107598678076773038304280644) (lf 3490073)) (node (lf 2885984291) (lf 963883583311200390) (lf 68726792478765) (lf 3539285)) (node (lf 1053944579064422562) (lf 14430150867) (lf 974965) (lf 3211649))) (node (node (node (lf 10805715085) (lf 16644489270) (lf 10805715085) (lf 10805715085)) (lf 11437512780695877238806) (lf 53332690001951) (lf 139105000063164)) (node (lf 981871590655615122) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3227943)) (node (lf 29140078338053) (lf 1925325) (lf 130307900350637) (lf 3514795)) (node (lf 4228259887) (lf 972894631594852500) (lf 2056439) (lf 14362001415)))) (node (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 97318524526761) (lf 53332287348761) (lf 8523800631)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124557991190806554) (lf 106390194929471083827036192) (lf 1729453183866896480)) (node (lf 6375858207) (lf 12953559217) (lf 136905372803303) (lf 3391803)) (node (lf 10846928735012479320070) (lf 663631) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 1122313) (lf 1695912) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 1827035) (lf 2056315)) (node (node (lf 30238247673875) (lf 17047347326) (lf 30238247673875) (lf 30238247673875)) (lf 68723570810925) (lf 15772459235) (lf 3195149)) (node (lf 53328528744465) (lf 5704818693) (lf 16846266603) (lf 3260747)) (node (lf 32438747504683) (lf 132505178579089) (lf 111225898279995991999184976) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 13893009460) (lf 112711552966797) (lf 112711552966797)) (lf 11363716799950764785700) (lf 16980385949) (lf 17114816699)) (node (node (lf 7969714099905612644488) (lf 16913465468) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 107598678076771388835266596) (lf 3277083)) (node (lf 11208532131) (lf 7047012361) (lf 68727060930637) (lf 3473751)) (node (lf 59926672416805) (lf 14430134419) (lf 958515) (lf 10470088732))) (node (node (node (lf 11879587985) (lf 1572931) (lf 11879587985) (lf 11879587985)) (lf 16711688375) (lf 105785658223678075989245982) (lf 115457138711704186634747966)) (node (lf 10478020865789331144716) (lf 106115691372719) (lf 131407277777095) (lf 3457325)) (node (lf 10773348923200854310916) (lf 1925315) (lf 132507057823917) (lf 3391845)) (node (lf 7449468971) (lf 103367511405016791359471638) (lf 2056419) (lf 16107044871))))) (node (node (node (node (node (lf 1204357) (lf 17046757502) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 1812127763) (lf 14362869846) (lf 1812127763) (lf 1812127763)) (lf 16711590057) (lf 140202833862815) (lf 140203773386943)) (node (lf 10537361549) (lf 105015911309487) (lf 9076843046387410583718) (lf 3424565)) (node (lf 125906229436579) (lf 7315496973) (lf 139104127590573) (lf 3359079))) (node (node (node (lf 11074183301) (lf 16644276252) (lf 11074183301) (lf 11074183301)) (lf 132504104607919) (lf 6510288921) (lf 16712130791)) (node (node (lf 46730922074117) (lf 2031811) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029082) (lf 15101272273) (lf 3285391)) (node (lf 10671579287) (lf 680003) (lf 136904835899561) (lf 3350935)) (node (lf 6715398561535624495238) (lf 1695943) (lf 140203907735783) (lf 3539313))) (node (node (node (lf 756688309476966532) (lf 15436415078) (lf 756688309476966532) (lf 756688309476966532)) (lf 3959873587) (lf 15101288661) (lf 8523833451)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472891) (lf 8634112179769926238370) (lf 3293455)) (node (lf 106113677893777) (lf 125907840311429) (lf 16846250155) (lf 3277139)) (node (lf 102816082665643) (lf 1728595) (lf 111225898279994892218925104) (lf 3539325))) (node (node (node (lf 927837191354318982) (lf 12886392886) (lf 927837191354318982) (lf 927837191354318982)) (lf 846776247694688404) (lf 1135030266031145164) (lf 14020102025499227619436)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 8707908163813707907236) (lf 3522847)) (node (lf 12013854883) (lf 12101532535098593296392) (lf 59930162339885) (lf 3318163)) (node (lf 8707709976289488486564) (lf 12544182333624451366932) (lf 1007715) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 9076798002144061472918) (lf 8389566517)) (node (node (lf 10403111059) (lf 16107700336) (lf 10403111059) (lf 10403111059)) (lf 16711491737) (lf 8265145767599913156766) (lf 1148555359906676926)) (node (lf 2214846487) (lf 140200551866527) (lf 62129454243941) (lf 3359031)) (node (lf 125905692565637) (lf 15906513101) (lf 8855504637150434525356) (lf 3506535))) (node (node (node (lf 188423) (lf 12080971828) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 136904298930389) (lf 17114783959)) (node (node (lf 117108525703317) (lf 14228774996) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 6913040483) (lf 3449251)) (node (lf 14966579351) (lf 1728707) (lf 1925227) (lf 3342663)) (node (lf 11879653541) (lf 6510223437) (lf 140203773452463) (lf 3506547))) (node (node (node (lf 24740957888517) (lf 17047027838) (lf 24740957888517) (lf 24740957888517)) (lf 12550856883) (lf 14698586269) (lf 8255135803)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 106115557138589) (lf 55531981545509) (lf 3408153)) (node (lf 8264866511433774596240) (lf 1630279) (lf 68727060930667) (lf 3424597)) (node (lf 129205167022243) (lf 6107619411) (lf 1085498367919390896) (lf 3441023))) (node (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (lf 11437260579116744491030) (lf 53332690034775) (lf 14020088513050675347516)) (node (lf 120409073885339) (lf 69823216672799) (lf 1892455) (lf 3195173)) (node (lf 1351717) (lf 1695949) (lf 139104396091627) (lf 3440993)) (node (lf 8707709976289488437388) (lf 12544308436063486509076) (lf 811059) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 16644243480) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688749) (lf 5973401685) (lf 2023543)) (node (node (lf 15944596496403) (lf 14227767363) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124558541550665770) (lf 12986944728738332016672) (lf 70927023841377)) (node (lf 6375596059) (lf 12953575613) (lf 132506789404901) (lf 3506487)) (node (lf 1368103) (lf 1941709) (lf 62129856929895) (lf 3309933))) (node (node (node (lf 1237127) (lf 1376323) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 1794139) (lf 16712130777)) (node (node (lf 7822230220957885309074) (lf 2031695) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 33539064438813) (lf 6913024035) (lf 3514795)) (node (lf 53328528793625) (lf 6778626117) (lf 109412288176133265261609002) (lf 3490121)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 100067638165556) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 15101239453) (lf 16980598971)) (node (node (lf 10330573011789929414664) (lf 138553901154406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139101174472861) (lf 107598678076773038304280612) (lf 3522841)) (node (lf 2886000675) (lf 1035941177349128326) (lf 68727060930661) (lf 3359063)) (node (lf 1417261) (lf 14698586323) (lf 1007733) (lf 3244417))) (node (node (node (lf 14026940557) (lf 138550679928886) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503480342) (lf 69825498701855) (lf 2089087)) (node (lf 1286173) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 55528894341157) (lf 1794255) (lf 139104127639725) (lf 3539297)) (node (lf 7449485359) (lf 1761367) (lf 2023651) (lf 14362402902)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12886179868) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106114751783085) (lf 5973401625) (lf 7986798679)) (node (node (lf 15944596496389) (lf 15436636262) (lf 15944596496389) (lf 15944596496389)) (lf 105015911211163) (lf 12987084341976047943712) (lf 3162371)) (node (lf 86441664369572614550798358) (lf 869299194305052832) (lf 132506789404841) (lf 3440955)) (node (lf 10847144907794593103878) (lf 647239) (lf 69826572574767) (lf 3441009))) (node (node (node (lf 1677795333) (lf 14228455508) (lf 1677795333) (lf 1677795333)) (lf 3691421747) (lf 1794259) (lf 8523849851)) (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 68723570810909) (lf 15369789603) (lf 3162383)) (node (lf 10625756950164884652048) (lf 6778560517) (lf 15906726059) (lf 3293515)) (node (lf 32438613270563) (lf 132506252353681) (lf 111225898279995991999184944) (lf 3416479))) (node (node (node (lf 918820095555379332) (lf 116560312827956) (lf 918820095555379332) (lf 918820095555379332)) (lf 11363716799950764785684) (lf 16980287693) (lf 16846250171)) (node (node (lf 1269787) (lf 17047683198) (lf 1269787) (lf 1269787)) (lf 9298010295745849426076) (lf 107598678076773038304034852) (lf 3326235)) (node (lf 11476967587) (lf 5436383241) (lf 68727060930605) (lf 3490135)) (node (lf 90673421238059478307602444) (lf 14698569875) (lf 1007735) (lf 1376263))) (node (node (node (lf 14027202705) (lf 1597632) (lf 14027202705) (lf 14027202705)) (lf 12282306713) (lf 123710025195735) (lf 115457138711704186634616894)) (node (lf 10478020867438799912972) (lf 106115691372703) (lf 131407143297191) (lf 3178801)) (node (lf 95119098552483) (lf 1925339) (lf 139104396091597) (lf 3424613)) (node (lf 4228243495) (lf 103367511432038939215052822) (lf 2056403) (lf 16107233392))))) (node (node (node (node (node (lf 1335429) (lf 11275534360) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (node (lf 82814444134824463330082835) (lf 15033958496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953395353) (lf 140202699612375) (lf 1148555360443678942)) (node (lf 10537312397) (lf 105015911309471) (lf 9076870068535266164902) (lf 3473717)) (node (lf 95119098552453) (lf 12249124497688531337228) (lf 130307497500845) (lf 3408231))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 106114751766697) (lf 123709622509781) (lf 16712130775)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150619963546) (lf 15101206689) (lf 3293443)) (node (lf 12819095707) (lf 811075) (lf 136905372803241) (lf 3547567)) (node (lf 8486322024707295297670) (lf 1827023) (lf 140203907735727) (lf 3359091))) (node (node (node (lf 1155085) (lf 16107503728) (lf 1155085) (lf 1155085)) (lf 3691405347) (lf 16980386011) (lf 8523833435)) (node (node (lf 6715326495144419672198) (lf 16644751446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399599773) (lf 1876069) (lf 3326223)) (node (lf 123705863938193) (lf 125908377182341) (lf 9224444023324234498218) (lf 3342675)) (node (lf 102815948431523) (lf 5839167571) (lf 1085498367919587536) (lf 3359103))) (node (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 1008926177527169180) (lf 114852675792889672658419772)) (node (lf 10404369013426501156891) (lf 69823216705583) (lf 1044961022799544484) (lf 3178785)) (node (lf 15235080355) (lf 12101532535098593280008) (lf 68726792233005) (lf 3342687)) (node (lf 8707655931444491223180) (lf 12544308436063486623764) (lf 1007699) (lf 1572871)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 9076798001593970114710) (lf 7852564565)) (node (node (lf 12013723795) (lf 2031808) (lf 12013723795) (lf 12013723795)) (lf 864791196094234776) (lf 9371954918371161129118) (lf 1148553160883421374)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 7047274597) (lf 3408183)) (node (lf 125906229436549) (lf 1679557) (lf 9298240007368015970476) (lf 3359083))) (node (node (node (lf 319495) (lf 12215189558) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 136903762026649) (lf 17114783927)) (node (node (lf 117108525670533) (lf 14362992726) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504365) (lf 7181475939) (lf 3457285)) (node (lf 14966841503) (lf 1859779) (lf 7449976939) (lf 3408201)) (node (lf 15637749925) (lf 7583965261) (lf 8855513644349823500462) (lf 3539315))) (node (node (node (lf 42334217805837) (lf 12886310956) (lf 42334217805837) (lf 42334217805837)) (lf 12550824099) (lf 16980336797) (lf 17114833147)) (node (node (lf 13745439023113) (lf 16644866148) (lf 13745439023113) (lf 13745439023113)) (lf 139101174472885) (lf 57731139018789) (lf 3424537)) (node (lf 1335331) (lf 6912925767) (lf 62129722712109) (lf 3473749)) (node (lf 837765199746654370) (lf 5839151123) (lf 1085498367650955440) (lf 3506559))) (node (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 11437512784544503578662) (lf 69825498701915) (lf 14020102025498824900668)) (node (lf 102815008776339) (lf 11732412989545260630046) (lf 61029942616103) (lf 3309861)) (node (lf 29140078338083) (lf 1679555) (lf 132507057873069) (lf 3473761)) (node (lf 1433647) (lf 119311307530437) (lf 679987) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 62125695672337) (lf 48934106603545) (lf 8523800679)) (node (node (lf 29138736029715) (lf 14228676692) (lf 29138736029715) (lf 29138736029715)) (lf 94905178124558541550665754) (lf 12987084341976450662432) (lf 70927023743073)) (node (lf 4228112407) (lf 12953575601) (lf 136904835916005) (lf 3522871)) (node (lf 56628540137507) (lf 1679501) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 1368199) (lf 1597608) (lf 1368199) (lf 1368199)) (lf 132503030800529) (lf 6376087635) (lf 16712016089)) (node (node (lf 7822230220957885309060) (lf 2031823) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3522821)) (node (lf 18143888220177) (lf 5167947781) (lf 16040960235) (lf 3195211)) (node (lf 1400875) (lf 62128917192721) (lf 1974385) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 12886376500) (lf 112711552868493) (lf 112711552868493)) (lf 33538661834789) (lf 16980385997) (lf 17114816747)) (node (node (lf 10330573015638421454856) (lf 16644964464) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103915996946589) (lf 107598382910851810972958756) (lf 3162395)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 62129722662989) (lf 3408215)) (node (lf 26941055131685) (lf 14295916691) (lf 958563) (lf 10200743943))) (node (node (node (lf 11879456905) (lf 12886425658) (lf 11879456905) (lf 11879456905)) (lf 12819292311) (lf 105784551419033653416149022) (lf 70927023595583)) (node (lf 85835946946058649289785356) (lf 106115691405471) (lf 108203214782563297027211302) (lf 3244331)) (node (lf 55528357404677) (lf 1925327) (lf 139104396091621) (lf 3342691)) (node (lf 3154468903) (lf 103367511432038939215151174) (lf 2023635) (lf 15033491552)))) (node (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 132503030849709) (lf 6510288981) (lf 7986798647)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 138001528610987) (lf 15101321425) (lf 3195139)) (node (lf 10805829783) (lf 1597507) (lf 136904835915945) (lf 3506491)) (node (lf 96218610196643) (lf 778319) (lf 69826438324327) (lf 3457393))) (node (node (node (lf 1677860873) (lf 14362673238) (lf 1677860873) (lf 1677860873)) (lf 3959857203) (lf 2056411) (lf 8389615723)) (node (node (lf 47830836387863) (lf 16644735060) (lf 47830836387863) (lf 47830836387863)) (lf 68723570745373) (lf 15772475619) (lf 3211535)) (node (lf 106113677910173) (lf 55531042086981) (lf 16040943843) (lf 3342667)) (node (lf 58827831877675) (lf 1080987069898670284) (lf 111225344864161882050265136) (lf 3441021))) (node (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363716796102272647188) (lf 14295867549) (lf 16846119099)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 130307766132901) (lf 3375389)) (node (lf 12013838499) (lf 7046995977) (lf 62129722466349) (lf 3539287)) (node (lf 97318390292621) (lf 8043744303020015894674) (lf 974947) (lf 1376391))) (node (node (node (lf 7674638256168252833928) (lf 1572943) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711606441) (lf 140202833862875) (lf 115457138711704186097745982)) (node (lf 88521223397517) (lf 140200686117047) (lf 9076870068535266394310) (lf 3211569)) (node (lf 125905424130211) (lf 1053962173398220994) (lf 139104396091565) (lf 3457381)) (node (lf 7449468967) (lf 122610110882003) (lf 2056371) (lf 2031623))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa92534c5810b99299e1608a6585f20c72531c131063929862a484ea89cb062425c84e4945f0f1c1f347058c7a1c1217ec43d0876101217dc2fd05f60192356ca2f0d5a096a119c1751085088611982208d1f024c12e468d8d1e17cc3464a5f878e0fea52ec3b30b89296e0d185ad0a0129662f185e11471295e382825c94ab169434349b3897228f2382c705136619a2529c0b908d61022528c4b9097616d2527c54103a129360c584e2949705f40e381e29493071c0b54a47847e0acc1304a45879a11b41fb4a438f6a1a740004a4183e216f251fc0c101a928f631585a509fd25b624b875992da1d624e8c5fd065a19cc21e89d09243184c4904a3b920e1ee251cc25d146f1e9c1f3473f8e7e0daa4d2c5db1349248621080a714691c0e3068421014e03644908702946b0364491825c93bf184c4ef4a33847a09ca518c3b506c926061598980945f18242f485ed0cda28b63bf84d4945725cc2694a298a220cec51484f509e2065c2ca88ec945312cc25a88ec944f182c1f34a258bce0f9a511c23d13a5288605e80bb120527c611e825e92170acc485474b867227c2381c7030e96287e12f8a1d8bde0f9a50dc46b081d2866305866d13520f9a50bc667142b24e42e24a13818218841384a118a4a139a507c22d043a01921f6c21907da017a506c1391411282e3bf84d292f704e424e477f92f61dfa367c6cf0f661db4504c42513e9281e30485550ccd1b563d986ce8d731ae436a46bf8d7e017a502c92301b1280e1c485d094030d3c4ffc4ad09e127f647f826093f7213446e89f98512224a4fbc51509c527d61d9849c8e731ce41b549f392421d2a4f8c4ad09a527be19c851309b927a632789e9112527b605489e493d7156426a49e5883e27924f4c64f11ba0a2442649e7867225aa4f2c33907c9278e19883e493c3146427149df814e0fa24eec2350ba11cee2c184e28d4b0dac352873a91e7016c0f646d38ee61b4a358c4bb11e51ab638287070d5a1ac43df877f0cda179426a49db859207240f549c5897214644e249d9805a00bc13949d789aa179433349838c12260a24cc673071e12624eac613014e098a3aac7c90ea9274e30682bb04b527461ca853d06fd1c8636187970e41273e0c5834709cd273627e81b49397193c25c85a90ae21404344854709c606840d182f90312073a4e4c5a1097e13fa48fc91f0e31271e48689b6938b05fc27147c78f8e1f243804223844601924e1c56b138312ec27049bf8bf61a224c2c64f130926f611c822500c926ee2cc84710cfd26e61db85c4936f18f433349b5921a199a4d9c7b30f7d26c629b85b10422082c15149af8252110c2474681814e108c12e85ef07d119fe34085dd0cfd26b632482949357178c2f4867c93531efc3a6c7b30e99269e30d82e504e126962f486688dc71b8c03280e9060e0a92371c1c50dc5268e2cc85ba8e6f1cdc1b546e3860a0a8a35ac6b50dc52686185830d00c9267e444857711192676240862d0d15266e17288929333071c154497585ea25d24cbc4710cf9265610d806489331944329837e887310e424c4993926a1ee24c8c301060601924a3c69909391e164a38784931f188c31c48c18c261834460498d8f4e098245ec8610c2622fa42fc8bd10ba183c42f498b897213824c4c58509c5261e2bb84e2930b169434448bd8c22184c45e49838c7a158c33349818c8619a21abc6250c4e0d5a4bfc5f509c525f62f982a492f71e843e0419f82fa086c0cf81b492f30bfc317868892ef23fc26c439983c607941cc805c92eb0bdc03249738efe1e843a741218406048403246fb8f421bea110c22100c925c63cd877b8f7a1dea4b7c57f0ce525b6356876c92d70f1c1f449698c5a10224b3c95312be202a4b2c2bd0cd9258e0c481b492c3127449ec93d0e95257e144881490a32144113822b11192146427823510a12576403895b851621224acc5850ce5225e44b801492af254c4aac849051620ca4a9c28d050e223a3bec7b30ef9254611a85c8929f189428b8638929b19e449a876892970e3c2744949825203ca4a3c7c90f311c36069870d0f921b2a4a2c05f06d61afc3db873687df18041f784e69287148431c49418c9e19ca3b8c7730ee124fe24b87bb8f7624f63de876a92770f4c205493992121e6a3c4c7b30f111c5e35c8716926f149427149358f921f1a499c4b90a321402498c125011a031a497c7cd0e231ecc388492d8f9a24ae3d9875887ab0f54303492984ba1c2e35c870a924f0f4c202492581aa248e38189218f7a1b3248fc7c90f711e9e3a8870884cb1e9c2f840b18162099248ec05503d91b1e39686ab80be1aac363491b80aa019248cc2bb122f05d412d491582c6069a489c14302960192488c5210af6138a487c23f0cda0974486c8e90f7d1d4635a8750921708fc12e415d83da07a40ae81d292131ef43dd43dd87ba181a483c7c90f0924163e4870c9207000402f869f0f6e1afa351c0010d431a8c350490189aa23fe38388fd8f421dfa47dc3d9081d23e601d8213036923de11e825c91eb1ef43a548f3888e115c1bf48f180c2018c18748ef867e23b6000836b0d421ec439c48eb859e19ca474c6ad0e09239e321866691cb0ef411b85ce8dfb1ef438143ed8d7a1ed437e437b86f600521f2c3e50bb20fb2471c1990b3613ca470c3b10939) (q (ReplayFast.packedGroup 6 0xc9c13242e98c9211d41744aa98c920b9c553c59d0cf52a9625784dd067e1c9a54ec83b15392a8e2c985009543155c39c4a9f84f620ca54ec009002600441bf4a2982720ecc5144a9b8b32185c33c44af8a9612bc26a4a9987920f9a54bc5970a9616f2174c2e90cf91d96004876491432204450473780121cda015c02d00560352397c77b0e5d2a563c184d89527160c2b8877390b61dca548c0b901a92a3e4358013001200443c74a8d8eaa1b2a53dc9710b7928a651485c294cb19244cb4a5b8972145c2714a598c92272a528c4ff0a0a083c2d84a438cf224b41fb4a298f461dc424e49978c32265a4e5c6170b3219ea4bec3c7084228da48ac4ad09e9225e004889692071fc412f429b80be1b0c37c86db0386039414d48ab88de11d44a248a9837a12d40ac4087879602ec04346af86761aba452c3cb07cd1dce009801100121dca450c013002200243c5489d8c26029c12e46d18e661b42299c3b11289000629980010df2070a39bc01300221cda3b2c0130ec9226e3b183c29133284c38c82df08d61a2a44bc01300221e4243ec1bb120521a619d83e48d8f1c543a283fa873b0e74363832290b3145c25c883789ce138c1c88042903f189428d8638901f186c13741258c5616a427f408d907220d44814035824a023401a4803858e01540f147fd858e24723fcc1c71506004a3fbc25114f600423fac23d0f6a09743f8c6fd0e1d102620384090c620d423f7c4bb0c0d1fb6128824f06f11fae12082430d450c1e074830705411f8612683090fbf196c15147db808201fa3dec2c1043a08b43de47d98bf225f23e4c8430aaa211a3dec97500ca03a415047b18882197c3d887b7849e0aa23dac23d04e11ece11e826e8f63197c1bc87b104a20aa2281c5030bea141a3d8c0f106f11d9600887648dd7290c35186eb0e7215840bd47af83d2078c2b7857b002600240c947ad910207240048881038e0724008878a8f57187c51447a98a32272a371c2c70dc51c663108718802b1ff400a47a18fee1e823cfc8030f3d1e4e3ec87928f2320043c8478f8fca1e3a3c5c7e90f151dce3f087728ecb1fc444b475d8fea1d923a3c7f90eb91cde3ed87468e4b201439b437f8fbe1c921aac7ef06fd0cae01c832a863f1fac18f4349874a0d2201bc03712290d4e1d2835286a30e941aa4323873a0c8c1a8437f8fda0dfa009c01306fd0026004837e802300441bf4015914200523d0c89b00291e7e45480148f27203c00a4791914a00523c7c86900291e2e43e80148ee7216400a4765913200523aec89d00291d1e40f80148e6f22ac00a4725906e00521bcc37900290cae1958014863f0c7c00a432d865a00521b7c36f00290ca61948014865f0cbc00a46a98e4a1aa2391c7250e451b7639286dc86d71d941b5405f8eca017a000c76500010f463d883d08de71ec4379472b8f621caa393c7b70e6d1a7e3db869e8d771edc35d46d78f6a1b5a08ec72702390076393801c8dd31ecc37447318f661cc2372c7bd0dc91b163de86c48e371ef438d46a78ee61a9a3a2c7730eb91cd63b98734870f1e841c346af8f421aba3a1c7a10f3d1d063d0878a8e671e8439946c98f921b220acc7c902b1021e3e480868be31eb42f8473d8f5e17c2374c7ab0be11b963d485f08a6b1e4c29a46c98f1e14d2362c7910a690f463a183d08d831d1c1e846b78e8a0f421c3c741070d0dae39e836a82b31ba40ac411d8dca0472043c6c9010d017e362805e8d671b0402f401d8d6e0072357c6af00391a9e359801c80031a9c00046a98d520002514c3331451276e4ed8a64944300b451049cb8c56272a340c6130d011b8e12686e2949f174c52c4499865212624d8c3a913611c6620b871893df183c4f746b1865e1ac24ddc6971375238e30f88e29233182448c4a478c1a291a4edc22f14cd269e3158a5a89cb146427249818c1a2602485c60d121511ee2ba89da88f309144d3419b805e066a0cec02f03390f4619283d088ef0e7c23d43c3873e11da1e0c39f08f10d46018835086af0ea4528434986560d5a021c329069100ce019804287470e8c1e143bf87460f02064c3a3077d00d601a80c8818f00d40634915840e24522d7c3a90b5d069601b81a4834f00dc0d3448f874e123a1efc32d07bd0d2e194834a8b630ea42d845b3875216ca262c32f098912361d3848c86a70cac1a945b5875216d21aac32b06a901160198044935f082c5274931874e26ba390c03512611c661e380c107f11b0e361805e85df1c84177469f8d3e0002348c46b0d2104863e4871880f701ec0904a8b8f7e19b2544c5ed09a91a76000817b0d3a1ed43754a8784520192132c7c904c91dde118821f00c912de00084b70d521c943bb4a85838e0a8a541c65d05451a8607280010d421b62540c46b080929fe21f843b0d15287650e825c94fb0e541cb81e894f719740e482a294f3168c3444a7787160e542e64a738af613aa538c65d0a6e14f4539868894cb0b0c5388a6494eb05943034a738bf20a8a538c65b05f20b0c11289bd01d20a8415285f9049e293c3444a6f8b4a172235ec05f0d7a1ed43734a6d8af606242754a5780c60184189440d8c1a0af40548a56880f101c2fb840c937f18f433446ed8f6e1bb23cbc2f10e431c8402f46c38f2e1b0a153c5a5137e28f2150c2a70bfe0a82535c43f0882) (ReplayFast.packedGroup 6 0x2ed62ac8bad12e2268a1a9c03906a52ece198854915b92ec63b88b3a975f18142024bad8c2205d42ac8b888f1314442cc86970f11258609c896114b302844f24993932629624b9c97313dd2eae26081a10a01245628789148eb31d641fe4ba9866a0cf44764b9f895a143c19c860f169e2e7c26c4ba78672183c26c4ba58d32221a5d1c3fb0be31d142f845358b2a06fc29a4a3b86720ecc51d89e497430f7c3034b9f8e8a1e024fec55902ea27f45c44b158c3e0d3c0608b1509e11eee21283b30d321eea5cec2bb02ea09825cdca3d0b4a0d4c5ccc4030d0d1e163c285ba8e97183c3a5477f87e60cc4269877f0cd50d2e1f9838f06951eee09c849d0f7619aa337c189109d19ae33785d50cd52e5e1728a64972b18242aa8af297270b9452c4b918602169c3444b8f8c1215545c44b8d8c362aec35f8b8b88ea19f25c4c4ad0a1a13525c3c7690f72124c33283ab0a9217425c2c58509d52e0e30b85990f72241c256850d09e52e06192832107d52dfe36186db128a0394325829696fb028c01e80d8832700140078192902702a404f8812950f080c5434821857a224239bc8210e6d290e2f386788f130d3c30c841908e21e242f285eb14852dee45b85710b06225a106c8b70afa15b444b416b841208340b54acb8cb218b45654b79856a0a5a5bbc01316ed02ce0088009016528e63098a3896ef0044004835504a62ae216bca250cc902c616b80b091730fa42f584d289a3134445c83c907d12dd631585ad06021a225b9c1f503e213ca4c2c62b13092dc60b886a296df14544c54b6b828a2daa5b6c5a1097e1402479c22b11e52dae09f806496d312e42bd818909c501ae035806d0b8926ce28a89b2963316943158687025e1a2243cc87910632c644184b67845617225b2c15104b5249620b80c1047a029c492889c96c70d3c1fe4b61825a031a5afc22f0af6138427185d1031a0e240214b5d920a241c13984f501720d342054b5b8c3e030420e834f16b20fec2f785eb04e62be427a4b598c3e1d7c3ad87170e8209cc2f684f496af120420284070bfa0f6c063812b0d152c965928a2e892f108424b4b5584e62d4e2f783fa96a310a43138b07127604b421d848e969f187c060834f14bd2d3604c80a50d3d2d2e49a89ca8e5f134c3978360968f19045228b470cd12d2632086689273199449c89a2968f24243ab446d88e611b44a24b458d7e1acc34f87eb012e0972544ca8904b5285650a866e946f029c51b87c50f7e1c2c3a68a1c946f029c4d28669113a179c51b4b438d2626da31fc54d0c7e199a5a0c59d0b2e2512513c3c7014e289a49fc93f0cd12b961d985111345141e28f850694772b941b34a178aaa144c50b4a018aaa280451d89b6967f14441a78364967b19943dd849293ff143430b859913fd280630c859914012c5658a83fc96770ecc24d470d8e1a1ed2044c40b080a04b404480c6965b1c5438887450f9a2cb259cc4b906e615c452d8b2996521382550c54b154119fe2cc89cb0cfe1914455439d88e222ac1ce833506c12cde2f584f0966b191c33c4533876e14ca599c2130b852cc6060841b142617bc1fc4b2f8bd6136a102c5d10b8e08141ab4b2d87f2179c4cb4b2b869a0ff2594c02900852c9e11e80a712fa22723c2c78509e11e26278878d0f121d143e683f70bce2bba4d1c697134502de3d389e4816b02d400280b6964b23d43ab4b238e8a1c22590c0a70fe92c7e4b983e2963b09943804b1b87f22a340694b19851221da58bc13901a512662bb8673093217ec2704b158e8a1e32589c5370ce52c460c1818d06f52c3e25c8504961b02e42358408930f148c4c34b0b884208f430580a7144e2c263d3825c960f189c2148926960b0834107868882c7081c0b14b038c2205e412f4a85849e2a1211bc25101d60a920b1c16303a1088e11b8222960318e428d835095ff212c57ec28911211a0637e88f50d012bee369877101a6294c24b4af98e821c4a57bc5e90cf52bd61e683cf11d9091e12382490d3d29a611883bb14d125b6210896d0e312bce4db89390b791b5636a876c95e308bc168831c95df1864238867895db199c49c85ba95d7107c1f28a9906662512574c6250a0a13fc573c20f034927ce313842b0c7114c61f489f301a9021614b8085052a0a5c29880e50dba1cfa363c61f08460f1c1a780c10d8e09ca4a6c94d092525ae20b896a95bb182c2108add0cc92b96399874e945f105c517494788420edc09d894695c70b941228a65125e284a570c421144d2b7e17182e10d652b763df874d07c92476116891c95b70f2c1f44ac3848a02f45614ad98bd613d256bc5a30cae1a1a553c72715762a9c4a24ad58566215a3cac2e50cf515a62b4836b0f292b4e2cb867a95a3044c14b4acf8ab61992566c54913c613a2558c02b15622512565c3d90c0d2b263298a9c958f00fc06c4ac583fa09ca561c2e304e12a962578aa50aae1c9a45cc5570a96134439f86a9079602641f4479f9172004c00480110f3d22b6235867c8ecb22b43b24ac18ca2194c4504abf914215f444640158afe162400a48b38aee160c00ac8b3002600240088014957b08fc44e4abb85da0bac35f4ab9865a0cbc3034ab787060f9255ac69f0de12ace1e4826495630c9419083e8955f043c088867c8d7b1af409e4aad87420e7c33c4aab864a))) (q (ReplayFast.packedGroup 6 0x36c3de81e3030220f441680a712b917de5f988088b630b1c3ef863d109914a6064807e860f029c21086650f8a1efc385874d143d0c1649180d283c30b1c00680070cf2040c0f08c09060a292c4254305800e003433c81c703c230243de889083c30b1c00681c7020607a43de81e1112109f6483893513fe2a6c1a68a8084ef197432d85b08407294c33e41e1858e1954339419f814e2052081c00d000e19e4163805b03c21fe206dc1a1149102c60068a4b04522652056c1e903c615240b684d4806b071c16380ad001a001c33c87f9006a29f43de888e815b0784163800d1006049c0568a87149502b601a884880f7233c46b855511b500d622a803480ef060c37181ea806b30142fb824f0162071c00680070cf20b1c0cf80ad085e040c30085fd05460aa40f08127060a09f401a81e903c61b8c0ad807705f220ca03bc42f060e14a431c4035824e01ec101806500ee036c13b803484fb07840e382c7001a292c13e82291342246a182c24f038e0b1c15182a9024e078400680070cf21ddc18287ae833f093c05881c7001a001c33c82c7033e1fe4150805b01d229443bb8a4b0f5d2946163800d000e19e40cf87f9150a17ec2fb8c05038e0a840748c070cb619741a988851772294428f8832980f283c53e419f838e00340cf82030f7a200c0938065045220ca602c3d30852040a401c1c7001a001c33c82c70f6e200a371c5731809137e11e8a12833f07842fb824f0162071c00680070cf20b1c0cf830503d2078c3d784df02b6058429486e31007117c00943078c0e26c418346e38cba14dc30383078a120f4c1a941e1838e00340038679058e093c02d8055002625d44d084c30f6e197409386e3062205ac10881e10a8d0c160e3800d000e19e4163824f02fa292c401805b0026130c3db816b060d067e0e3800d000e19e4163830502fa292c401805b0066004c0cf87b7060f049c03243058bee093c05881c7001a001c33c82c7180e1f8418382f3060a019402a88030f5e056c0b0863908520d4c2828c0b910a2ee6443888d1772224a603c007008a093c05881c7001a19e4163828f063225d402a81e90f5e301c03f4c098b1215d40094c07871a03222fbc5f70c6a040a3d7c1e90b021eba058c181016130162c380129237080c3de83108207071c00680070cf20b1c1278c050206060c25e816b180e0d0c00985730f6e07ac093891a980f12f40c184e908be15cc0094103838e00340038679058e0d2c22f81030f6e004a602c00d000e19e4163845f0ff1300e47f82589803193c5ffc3950ce52ff62e985dd0ccd203e172880e934b183437e8909134a09724ccc44b08ba2a3a452c92304b119e616380ed0cbe1fb44cc44d1814e2c0c268825e8c8f029c1f34099813222922dcc64708de19e42dc84928fbf0be43ef42f585ea0a825fdc0c708152fe629084eb0ba20e241df4bf78cb62e425fac5cf071a17225f9c28b10e50816290820509c12fc602c81ec97df17ec3454a798cae29e25f6c8f512120b5a5f5c8f5143d291e15d856302ea291a3dbc65d0f6d2fa62b584e2948f190c3068a4717cf24343364be5835e17225f1c33915b92f864398bdf851220ba5eec1c503c52f6e32f8bd981da0a92541c53d15052f0e2b6867292f318ac28184ff0bf613044bc8b75034917fe2ff86050d0e13ec2024a49849e13040be8a4897530f4c4938089025a0d2c00280c6973f169c2e44aa3832a2a8a5cdc1c90ade16842a3441381520f1c2098a38970318042704aad978218e2553c61b154d1b4601f86d09173107c45c4039869200e2043c099010d0e961d283a90a052a9e5568aa696b3107c5ac4aeb97022baa3bfc6090efd19fe34b867e8f570c843d54b418c3a2f0a56cc62115b12c563158b9a9453108c5144aa58c1e2a92368c4250da128ee1908ba8943f184c50f4a17883a2c5245cc513147514ce30788b885af182c16b43a187422d021cdc39b0a6511b63048a16873f0e7c2364b318c422cc251bc60b146d2c863098b2095e71a4c57948ab873e22aa59bc61d166d2e563498b94973b10745cf4961884625825b4c51516d12c9e3098b2695eb0c9457a408d8fba02323fcc24f0ff12d3e3068b9c960310545a748f38b0223ca153c62b054d289e2108a26807300e458048a9849622a2043c249010d1d2e287874a93ef12e44fb45078c4a141a48ec2d112392dbe2bb8b6e802b15d400a48b38ae222ca092c4bf0249225e45b8896869300e41a4435180720d425ebc5f30bea082410885468e4b22ec004872497ab17d42bb89e309c1240e11e8613014e240c139473d94261c5c39e4bd38d462b7a5acc7010e12241c39a87ab16b11b461da813b06ca1b4406b4bd183920aa25e7c0630b692f362ba867297971a643354bc98182106c58b4b59876614441b04ad984e62d6438983fb0e822b625e3c90d0cd52f16308833d02f213625e0cbc10c4621325e1c34f083a034c36586cd0eaa1bf41fd85d904b92f0631189f88e4b22ec00980110e49176e45f83d3118d098e256850f09a9096612c85db04c52efe288834f166f1d544838b3707f52ef62c281ec97770ce41f44b0f8a322c3a59ec6510ae219ca1cec5130766109434b863d0aaa199459e87bf0f821f0c23a87310e861dc42dd849d0b2e167409d839c89a305c42684bb98f12222a5dbc70b0ee9) (q (ReplayFast.packedGroup 6 0x1fde1ef87f690230f7c50747bd87be1ef2009c3df00250bee1ef82fa900b0f7c4d047e587be26423f0c3df13b51ac61ef89bc824b0f7c35840b187be244a032c3df12e901161ef80648083240412d4025804a09fc14480450e8e01044ae80b10e8e0ab430a8c0110ca213c30f82b91116207428f844f0c7222842d48b9902491d1e12a864f0cb606aa020c025051209fc12a8747008206ae43c8ad511210106012828904fe01143a388650c3e222c28f80b1126e0ab406585e10bba18542e989f30c7210442148891110e220c0538ae10e9a20ec3df816d008223cc4468ba503c2199444485490972138a020c3df0a3e0a2413f87e1000a000c02c81ab008222823f0c3df006a1e2c42c800b04a208dc07582a9134207243d682290ffa121c52a858a8083121c1ec868b0d0e0c344d080c7045201044e6840e835716a425f81c9035614023a3c2ad0ce625642bf80b10e8e219430f888a8e8f0ab433985490bc2177c30a85d30a3e18e42088429111222344088882816321943108884808b00941448809112500963f0802510960aec41540258fc2009443c82b310950096012865b124500961ef80cb04aa2a7c14787e1055a20243a380b105f20c6418b88df100a0af44ba882900aa011453e829d02120e54012891c808b01141c5807e81631d1c54f87e1055a248c42582bd1032032c12a828f150a08dc058878f80060dfa058c3df0c2a1a2c05881c516d6299c507848b105e188441f40b187be02c23a3c0cb04aa2a7c14787e110121d1c17c884c8e8f18544918a7f07be185434482ad150a1fdc46a82bd10361e3c00187e506aa187c2d487469037206c39b861f0b52208a3c7c3df0fee18543458a850f1e002402c81c914e21ef40f4478f87be1e3c30f86210e8e1d745ba848b16d6283c53348d590ea1e7c30f85a911a9257644882bb109d24e62c38345831a0d142754937904220723f0c9390fc221e4157882a8fc30ab440480cb04aa1f8414789e90ce62ffc49182f907be18545388a7f002624da49cc3df055a202406582550fc20a3c4f4867317fe18542ba8923127221e45bb82b1089e206249cc3df0c2a0be453f8a85126f00440048355065a0cbc1ef86150d1629fc54780090c3e18843a3832b0eba2ba4245863717f5248e404884c92370f7c535801100120d5455c47e19012185413d82ad1126193c6008673123622842ba853d109e1f841578878923729fc22783091177207445bc2b110f122c65d887089013202430d88af90e62206424886d84f2223a435c44b08ba225a42dc8fd09a520462898810839b0734570483b8bc6174c053877b0c8f17842e984230c8d204633c83391455203e57d870904b9202630d87df105e0a24432480384fe20ca3fcc51f0a2e210a3efc27f153d1c16382825a8f6f12fc32e8b9a8f63194432988968f5f09ec436477b8f4e097a3bbc8bf104a118446d467f88c2112c22e87368cf30ce44ef45b388e22cb22d8c74b12e216ea2d5c2c50ce514a6288834f083a030459b44c3857223da1ffc09701461aa21efc8b711020a2441d43b187661444305863d0d3224e21d4c0c1164106ae0d581e2874f0d3c1fb43778ab619aa1b6c55d0ccd0c462f38a9a83c3182c19c855507c607364d486648367061c5f841b1848a203a0b5c62d16ad045e12480bb04e5040e0818afd022e0a2444041178b6e0a2408b81b11125045e13f828908b6221c1428857006a213c1b68377022e118c0d941179116166434b867510f621fc3f382cb0caa093c2db84c3039a1edc30382a301d20f4c16f83a70622220c2a381ef02d6184c2a4857102da22245c4850d03c21de45da8217126a045a1bbc2890cea116c2db8c0a86db116c1428bc10c4e0db401a8289110e222c4278857110a0ea416f89bb0f961dec5d6888902fa160c2b88375889e22821b6c627178218a422d836d06ee0dd442d8881116221ac457847108c21d9414586131022029c592871887530b2c32a824f0fb20a8c07681cd17fe004a0bec4bd02f90e9e10885b28367113c00941b18caa0e9c5e082cb049e00340078c0108c219cc22d844f0026130c0e68a830a6e1edc30389a10d0e040408283df07fe18e40d881b30a510e9e5e083a9074e1a1c45d41e18ab207821d2c42d155907865d6850d14f505f60bf8936822f0ec433f41038b6e130431281a10a3e0e94280828904fe224431284c1049e003400386550596181c0818c010b5227443d8801282070b2c32a824f1362130412785fd087a118c00981cd0f6e151c2d582a301d20c4203bc11701a500d601a82c7001a071c03b80b18f7a29f203bc035058e071c081883302fa0e540f54035838e0b1c00680070cf2004c3db80e9020600d40f487bd016220ca01ac2c70206071c00680070cf2004c3db80e901621fe416f81e100ee093c2d8884310661ef43ef803503c62134422816d0c7a1a4c5c78b4b0ef116c600680070cf2004c2b782c70206071c3db80e90162211a13ac2750bc609b20c0c70711d223f43df89d6806b071c00680070cf20b1c3de803505e629f43fc4035849e071c08182c7001a001c33c8077006a078406d87bd03c606042d8885f02da07a42a487df0eee1ebc416884d105e1a4c4f888e90f7e19923d7c2c7001a001c33c81c70f7a036c08181e303021ebc4234777838e040c163800d006a) (ReplayFast.packedGroup 6 0x1bfe1a3818d09d111b623680250d230a2c33cc289100d191e28e8b668bc7214c2c0856f112d17862bc856b112d177632c84870d0d09b6136882482ff062c0bf87908ba706244c444fd8b0e15cc44b446d906600944a9880a86cb00443c9434b8a422ab210cc2c90ce5034640c8679105501f603e85c881671fbc49140b185be164c235868c8127147c1a8408b910a1864449402590de2644012809310de022c404802511ba26442f085e3016622fc05389d1084602c446785ff0ea61c2c44e821911b603444b881491049086646e864f133a0be443c845b05622092058c025016622fc045880911ba21bc4c888010bc6146425c89a70162086446d80d1113a1c243a8864684330094045886f1322202446e84570f52111c44b40b390de022c404802511ba20044c880cb04aa178c30a85d313ae114c24083d311b6237c0598455104a027c12e82190a3a169447287e50d19086646d807b0bba174c5f340b392d2195c32c80b2835715d444b40db84aa06aa045c991004a022c469861f10da21ca045c025011622fc05388c90842293c43780250d22022c45f80a7119210844808801132217842f185d3055a086446d897115c20acc15d88250ea621e4429870b05f2036c11b822704be1e440b6805903c6071440d8a668433009430a89910d22022c45f80a711921084480886f055a086446788010bc2177c2f185d30bfe0ce43a9874f0e9a1c2c47e876d04be05b40ba8853044e0d2c17c87e510f20ac4412891d0a9215fc269851311ad0d2e4c2868b063a235c235813107661252136c44f08c6225a10cc025014e10844808801132217842f185190972269c44788fb11b625c44128a391036034615982bb10f2214c1138a66819f15c4274408b804a022c43789910127234c30f89cc8117276c4378691004a232404980251322250446d88df13d621cc12a8615019e08d428e85a517ea26c428e85a5046a2fd440083d30d121a1c17c8487112e12fc5b68607162a0684129800501160d2a067c025119e236c3ff88a307ea13b42ee85e30ba6235c03d869917fa1f143df870b0e6223dc48c825b0146025c0b886a90d3e1cb437f8323084a0ecc289846d06ca2bb401f81f50431024e01289910a32024c32b86591246225c1ca898a8127009430a89eb132214644a088db11be21cc04988d7046a16945378bf50d0e15ac24388968127109425c89910a3200942f186150ba61a641d989f917fa1ee43e287bf0f821f0c482870b0e621d0c3b888f704b605b4273833101262c3c280834d0b260d8c47c85c081270cc41e986150972181c28c89cf032a06843c8808f012616a427e8923090e103a049c3b3084a178c30a84ff069a0d8c06880cf1676024c13649f98a921574271818910a50fce04483f291bf0ab415e82b30576209443c88530cb60be406d8237044e1e440c3805903c6072446f49eb84f226424a0c991004a178c30a85d30c9e1184412809f027210944fc88cf1282097438487070ee223f44f588d7046a14742d28a6f0d0e121c10649eb8c9e177c2e983b30a26283c2d488cd05a6214c0ba89ea941f193c30a868713ff11ac24a49418c9e118441282ad057223344a0857510a527e63d4886a93b721bc4ebc991004a27464638621139b09e443949bd8cae1fba4ddc8ff09b51e8622e87a09363195c32c8896935319644d0c92309cd26562398b3a9323009442440b388a21154213892301660fca4baca91081d25a6213848112d2267417f830305f2031c04784450fde114441149718bc2178c15e8a388f43004400480130f4124a6004819092470d1c1a183550022004c1944913880e231a480c5e10bc6193c32d88db10f20acc51c48fb949e0ab44a0895916f6214c22782b91049237e226845f112d23365ff844b112d06060c0825a918722342b68abe90df00944474691804a202446e41cd8d32073233cc44f0aea2a7227cc4b90312139a049c2df0d2100962f180250cf222743848751012609fc2f084f90bc6009433c80a70bc2185431c8411147113e6292851f0bfe13e23fcc48711f519e604982890ff1024e04980250bc2178c33c8411107a203e0538a388ff3024c44146798126009440485e10bc62ab454f883d105e227430f8709108a1d443fc85ff884619e2049c80901961854049827f0512219430f8621110a10a44614093812610a446f4093812620cc422827b0c3e20ba27cc8cd0c3e21ba1efc45d114105ae442861d1115024e4048aad0a36211c4048aad07be032c30a8093101e1a6441988df108209ec0b5848109f213ec2ff86871596195c2288a9c901f2024556851707be009406585e30c2a174c419884b11be09ec327883b09f61184229868710322104235809f02720ecc212825d176e1252049c809155a146c28b802511be0f4c04988df07a600942f186150ba6212c23084531032210404f8139084a203a46fc833107e09ec310882e8eff196454e40938a16177c2f185d30ff21f245fe877f0f8a024c49448d58a1e21120b0c3f109d613840b08603097600441aa80091571230e55685250a3e0d44461883b87a62ea4205466f8a9215743378a5a90532d8420243df901227e4491403587be00d2110c3df04411b8e1ef86e281670f7c059482387be2dda40dc3df16d512661ef849884470f7c111400987be0022008c3df0021)))) (q (q (ReplayFast.packedGroup 6 0x20cc081888d10a2031416f8099038222242a8856100da230c14d406d814e10844ac876b027601b4381429b8c2625141778a6715310706293818909c623cc2fd860309762f6445040c58a4e152431e86950fce21ec33d867d132e164c29788850b960eac24e813b018a22242b088ab03fe0a6a062c527006a1fa40c484e311e607940f687fd0c0612ec45081c500b201141bc80c5020e1cc2081c833143e202c0538887084222444ac87cb0ed6223c309863d0d2a0c1c3f3887b10fe15342ad89470b720e84393827f1576219204cc69508ea043c24b401b943e221c441880b02060e6c081801b143e223c04c887705ca0ba204cc8871016220c21080a70fce21ec43f829308f6207409c87cf111205c40bc817511de1bf443682570c26108405388f515320f9c1f2809909a2179c2f5833f0d461bdc39c85970d8a07e40e047cf906604e40b682df0842029c47787cf10d923be34b876b13e9230e1758a7a8f9f1f3c2928655055a0ae442788c30b0a174c542838f12fe246a23dc663059611ec41942058b122282081ca1f110e202c4418421014e040c419888f117627543848751111a149c44383e513ca0cc4444899f16de13842758205071612ec0d683bf179e1722456c70711fa27ba081c8870d2e006c50f8883101610840538959111e1dac45689d50e121d4441988ef05be283c43b89910596040a456c8870d2e220c40580a7084225643b5883311de0b7c4564a0f85ca29ea456c6131016223c4568889014e27943a9870b14fd22b6156810310ee0abc42781890f9e0dd2081c5250cc6195411b81030f1629241ba401b943e221c4058883115a006c1cdc88f117622340b686130842029c419852704fe219447b87090ea20f9419c83311112267c275435d88420f9424e835d01b1006e50f88871016220c447801b0d2e184c21080a710da1dac3e58a830ea61c2c47b82e99006219200dc88f115a006c441429b8f6629ea00dc257110e1a5c50f880b08421f9c43d887f1066006c43b8649055e0ac450787490e9a241409089350eda0ba4554867b04fe19f42cb886508de0e6c23c826f017612740a8813b0535283e427883302da108405383e50662230c4c8c9e51111230e2928b848037287c405888710661a5c210801b0e9a1db447782ad0cc611ee081865502da118c22783750f9e22240ba884f08f625a402c878a8f9f1494507401b943e202c443883304ae1a5c3098421014e2a641f2809911861f3c3b8801b06ea23be40e813913e9006e00d833102da1f9c43d887f0a5a033c444817111dd230e51788850c4e10841f385e707ca1a5c4e5867b04fe2a0c445859310ca1da4482833904de22240ca893286eb118c1ba48ad9106221c44788ad0d2e287c40588bb13aa1c243a88701120a223430988870842029c43d887f07ce0f942f7833106760ce44198889133e09fc5b7820510ca222c590826f0332065c510838b00ce0efa45dc8c30caa194c32888bb08c62282461c2ad111a25bc339884f1322230a456ca1f1016221c441888f0c2610840538a8113aa1c0438489350ea22a1c44688330a4e09fc4328b21164e02e4442862707ce0f944f288ad066222244cf898b06a12a1e4438a1f1016029c30989d50e121dc438089350ea22a0a540ca1f1016221c441888f0c26029c15688331502223449f827f1112219405b89f095032a043808709126a1d443b88a1f1016221c05386131507108454c87e710f621fc1f385e70cfa19ec23a859d0b2e0e6c24e813b15d52a064198a1f1016223c30980a714ff27c453dc27f10c90e8633d83a10cf929c61e5826494d71efc4df49898caa0b2c4c447a98f522dba533c7530e1627c2530c5750392079252ac33f07c90e8623a83a094a721b43b549df8976138a4acc6fd17d520361218958864b0c94190889513be2032528c33102da29824f3c9190ac62f1a04dc61301362c244f349db8a3e13044ed4a4f949a010a067c4bb019d292625d85711499260e48c890d130528b628c84e694571aa43604a1f911e28761468832941f12ec2b884e293d705440ce40ab81560d044f589f98f4e0f924acc09b12b127ae0558b0293cf184c04d8ada93b7068428249d7831225fa4e8c21b17b91c16306870489bb094430344d789ae175c26e4203920a24d410187b4939b1fbc128878a93632c3433e49a7914e18f455541278546049c154499d8c1a236a48dc6031235264622782b91039049e09380f287bb09441ee498997fe19cc227856d0ec925c61a9800692d309440758bd1002125661e58a38831f07c40fa8af704dd06160c2818f0f2101b6036849c928317e45d747a188961e8249fc5210931240605488f684eb00b40178274800f189428b800682b7141427f815b15cd216e3a785e510b5001e25c8ae90a0a001c0ad885890df21bc45f473187b61cc247dc17504b123e630789e686230c441fc48e58012010a020c6110bd2179402046f18ea21f3a1efc44b07bd066e34f86f10335237e1f088bc915b0f142f388ad081d23762568339163e1362437c60f119d086632a821890db184c37e88f51439202623983fc8fe700b40188a5f0fe51ea61c78b6f0aee010c01489f68f2718f4306893e830318340c0408595a20212398c0eb012111b6169895886cb00240098364804b11b4012881512a62122396ca2d0ccd) (q (ReplayFast.packedGroup 6 0xe9253fc789110929de2148352942f0dc41be858c901f08f420642e981820ba20aec52302b90d9e1e38417047a203a08cc1190d890cde01e833706cd258e2bc85d091e3112c54e48c38c9e19d45e0857f0a4e08ac22585c908ba168c41140158432112c00a430f8cea285a0d3c2a711e20c3a03cc22b0a4e0624461857b16d212f42e88bf900f2018c0d3896294cf03045a04a61830e06cc479844d0ade0022527c60d0c2223424efc57313bd29262148947155a0d4429287ca819f062406741ab8b1206aa182c30511ed23365e688cc947b027c47b4a2d88d60ff2481c9231205286e50d8b3a944b2604486890a942f10a41a5881f06a21f2a0b0c45d0c9e15dc2258160922b09a448a4a0f97862332402c3950b1d0c3e2d2862b054e28f428188050bf62c1418749a98d1227d4345475b8bf626a227bc61f0ebe1d6c38b874104e617b427b4a0796921ce2502c56302ea098a500c60d144605bc5118173168927d62358593142d25264a488f693df05e45b849e781821c324f1c16d13e1276e1ac8a5e86ab09441aa49638a4a258a1aac03501d60f6c1c98354824b115c1f08124835b15dc1c7838b035a13aa4e0c57713c613aa1c2c0fd070a19b24d8c17513dd218e11e823f10c526ae31087ce9323190c4c8448989121a2a187cb19061d232e26d83410d41226611f8a38904f0e3c2c1898a8fe70e6c3808755120a08f45e0889886ab1314303420b8a82082c2d7411586aa04520b3c167001e2e8208ac01102291f6e413845911951606094844309190e361c687da84630eec1188580848f105c1fa87f3151a00aa03bc10f00ed055e5a6824702ae1b924cbc0a70736105c4a4c0c1060913f627e88528bbf110c4a441578bbe055c139424b965e0faa0dec24b037a26b229ec65d0a790e4e32e8bd080470e4c011429d9652138a092c577024a0a742918a4e932308fc58e890a8fd71a8c3f5816f13a509c613782710332065c510498981ba03e24b4c5ed09b50706060841b08e207024b0c60d0dee027c17745b38c7a281a0e0c5b31426070459849478c4a147c31c453d8a7a0aa2498c81f07e22dba496c3f11381174e32885d29237027c50282588acf159c2a9873e920715e427048f98c4a145c25c84ff02b62ba427184e707de093c29b860711df197c49148dd896613c2461c18912211f3e06087ce846f186c11b47cf920a1d543e747fd804a006a3fac09f048516062c085d08fa324d44828649136211e23e7cb5314251f2e214862710751ed625d8be889eb1f4438b867c805300a4194417788be11340bb4031806200bc27a45978ac2134a0b4c54302d2131208ac00900262ae2086c10d155e17a41384113926a241408a8113135609c2081c5190b2d02761158102803b027400e47b38c121eca3c9c6950f251e8628787a08a6b153c29a4203804a080a1cec6090739040e0c481028e7b188439e401d867a0072183c613060d16e634b85b88f6714445004793857a1e4a3d0c60f11b916c628885b08f370aec4f3464b8c3a2efa29ac64b0a691cc62868bb48e1b00943864243804a1fd204dc24301351c0e23089888def1a544df40d1872a03421d4c62107511bc601289028dd7145c59c46e7804a2c8236bc2c914c11b2625c8a2c82ef0b1c0bb44f98a3213e2362c0250f6919f601287b28bbb18944ed45d388a61e822e5c62d0bb916ae32a85aa8b2f12e42e9452f84860972268c24704e106b60d685d0899b138c41b85870ae6002224bc57f043111ee20a860f11ee1e9c47c43a181ca1b5c373439b847a22721bcc41511f10d762c48a8e868b05540ce42ef921a09620bbc9690cba004200ec04d02ee00f400e8a94853b148c2bb812509c10a6e2cc850d1729095e2cc8af2846f241449a81b1154619ea0fcc24510f1008e0118042838324b44d5415d8af61742083ca7d072e29dc105815c818b0ecc4b04099903220ac423896f0ca619442318a9c80db1754512401b943e202c43f887b0fce221c3f48883014e1084309801b11221a5451b82ad126e257406d82bb00da05b412b80c505be041c446888f038222240b881791066214447980990a9207940f687ad00b2197c07687ed0549026631e869508422b743328bed099a0cfc3dc87bf0d9a1dac132874d06ba02641e483cb02761a7c35486bf0e7e08040fc86c8838300d4290857b09c617ec30184bb054a08dc076878b068a2282083ca1f1016221c441801b00da031416f842111221a5451b816d01b62574156863d014e223c4198107111215545f141079106221c405852504fe041c2a4866f09c625fc2fd86010c0618e4152835112621c842078430820f149431e869508422b745f683310f3613e4572888a818b10844488695146e05b449b80db12ba00d415d82ad014e1f9c43d887f018a2234447883310a223cc081888902e205e408385490aa207940f687ad00b210d43c580810dd5041e31e869517c5040e29380350fd215ec53984e303ca07b43fe81c10c02180c0e28059008a04ac14e8329020e0242062c16d0c7a1a543098421014e223c06285490aaa20cc44485250cde13ac445833113961bc41f240c58c7a1a54210866517da1efc3b587cb0e9a2a0a036ca1f110e202c21088910d2a28dc49b80db12ba0aec15982ad0c7a184c05387e710f621fc1838959111e1524387876b0f96) (ReplayFast.packedGroup 6 0x1c5438087b90e8a288c1fd8a4502de179c35485670cd900ee32d887b10fe1f9c060829302b2028c04b89b311160d3c01282df024a1a24345859308d60ff43af84f70e161ae40cb8a230fd6062c34f816d0075035e34a84ee80770b7c06087e90fce21fc55d88930cb626cc344868b1116164c235834f07fa1d7c27b86b9032a066406b86b30076042c11181b4824b0b7c30680c1047a00943f3887f10f604d409d8125144628040b682eb03fa1ed444982730eb626cc38a868b11161d142358b6282b3183411e8025060a23dc1218135027604963808a81120a2b143cb40b1885a0d9c441409d813a24da021c28510ae0054448860d00360d4c4428953111a149c045841104fe219440581250162010c248842d11060de423d40439122202c44280c106a610444468887086205dc0ac8042816322443068865018221dc06d80b11336090a0acc23d0576056444981a78d2a260a0bbc8910c1a207449b8139060902c601288650fd221dc0d3890b11161c041a7850f016104961428857002a22443068953101609fc432801b110a03041a9823d111a149c0458411004a1fa43f3887f10f6029c04f80970146220c40e842d110e04944498159008621dc06d864302ee1c3c38a86fd0e361b4c3a2825b02e21a8c0c58adf052e069c445834f07fa29140d6c4730d41062e01f813b01ad05de060823d004a1f9c43f887b09be09cc16f82a711160d3c28781970da22f4a0acc60d047a05d448c85630e021c1c48288fd09be098c16f82a71115049644685270116202c0538883085a221c04f881d10ca08f434a8a9510ee010c05ac2bb1305010e0bb888c802b254c405827f10ca006c44280c1111a149c0458411050a215c45d80151126010c441842d110e02d44448611150e0c14121813905ca20743818876816b006c442895310160a1442b88bb002a224c4468527011609fc4328043110610b4443847101821044012893111160d3c1fe875f0d721b1a021c88510160f84053847b08620494444401b92a62234293808b082209fc432880b050a215c214842b1106221c05380b511760e6c384875113ca220c053888d1112267c0d689c10036062c02140b592a62234293808b08520a1442b842b0ffa19d44058883014e184c443827f10ca08f420887e710fe21ec44880b5111201e4427895d16160e6c436880d0bce17ac1e487010e1223a438787510f7e0f94052866d06620e0c2a485530ace24ac4c588ed0e4605b4445819702b206e437888a90cfa02f417840b592a62234293808b0856221c214888311220a1442b880b014e184c3fe827f10ca08f431a84c713ca1d243a9874f120a1d5438588fd12160e6c4f8891910ee0ab44bb89370e8e05b442888f3016a00d444583550e961e2c2a481b286f320841bc4531813e2f2200ac88510062234311802504aa193c33a8865047a1fcc44185310e02058444486151066213c00a88c282c3188c33a852102c20d2a30ac611122d14c6060841d0c9e24143aa8a1305be1a2c4c2846b16c6222a102c5750409055e34a8156814b0294434408b911a202c0458887084a207c31c8aad1116185431186270c52221443280c108e20d3c54688330ebe1d5c3aa82850d72242442b87fd0a622244363c461150e2f2440e4531911a183434a863d170e26fc1158976816b16943db80b511410de611e80250672108c05387e710fe0f1c1bc80c10a621d243a9803f120a1ae426f827301a601dc0fe86bc81171244405888d0fce21fc4f9898f103e18e455688850116222c314841d069e21940608833050a215c11e87cf1106029c3098b010d8e1d7c0cc870b0d721c5c47b80d501a6137c45d8821007e043c35e47cf88a61154448881d126e183404f88f70e0223a43e78a6a82ef213c428817680731f2c214803894c30a3440540b181821d544d58b3701620ff24bbc8bb12b91f3e3aa841d01821f3c33b83fc813b223415688bb12ba027406d496d87362c8c580492f8c2225dc130492b8c1613ac13f8549051a219440588f7161623a42f38a8a8ffb1ff44494177806a0b1c0bb8a610f151c6625e891082af182c30d863d08e20f1c0e080c112da1c6417682eb02761d7c3ab86bf0e2e23d457080a502ad13be29080c107ea08f4012863d0fce21fc43d835309de222c31284b909fe14142c9819515de24bc13944ef804a070417582ed0182106c238823d0c7a0d3c1fe875f12561c2c38b87cd140209cc57784ef0da11e4e09c8792953f0a144194a9595c62192477c65d11dd282e5058664951f157415f866a951b11c41fe4a4981c21a8a4c4c27f149123762ca88dc8f7b08fc0ba82af04b50bd60e487bd03d105f6163881b038a0bd205ac65b0d121a1c2e582df061211ac4428b3110c902462108a368037220c053842310da1b3400d888f02fa262405c8b171039006e248801b01960954231881d016a024200dc02513d2193c00d417d819609544c480b502f926261ba84bb053a0dbe292883282fb12442338a8d1065024609c888308422a1c33982ad10da1b3406980b90c2620cc44787e90a4a09fc0be8b8109c213ac432860302da062c4f8836f0e12024435a8988951b110421e888f0a4a05f427084eb0c06062c048878a950f029c04f888308c22072541c5f512850b9e173829503f619ea540c8e90f7e1bda1d2cba50d26))) (q (ReplayFast.packedGroup 6 0x12962528840877b0ef442044a18942210224fc49f1081120e2418840890b1214420447f88fe2102240c48110810ee61dc884088a31144420445988b2210222bc4571081115622a8840828f051c420445b88b62102229c453108110ae2158840885b10b4420414982922102293c7e10292206c391865b172217e4161814512ee169c2938580916b08d418e4839907222d243fc18906f120e641c828910fd266e2d5887893170aec4da417b91ee096c00c817a93030ae430a472594ee18e211dc23b047e181c32f88788e072f044a1852108ba112c1f889c30e4908de17282368ad301dc5c542298e0615a210dc229043601121f5c33907d617ac27744898cb21222041c23f0566190c0128981144a1c143dc8905024224d404140f7839215cc0f54047808e03da2efcbf71316177a01dc2450075263e3068a049317206c3f04985815228e2197c4bd065d260e25c860691cf183447349658c1a259213ec69304f9239e15988e687ab16d426083d50069232628e85029083210446444898fca122402249798a3a08d42b685a10b911676175859d148219f22e9c1b108f2067405d8ab482570b4c2bf85d30ce5047e063812b023e0c724bbc065054923ee15c88fa82ef0b7c0bb488785620982420c88705122102446c28911191bde01f8a30824f183415e86f6806b003c0e38035024d1e4e23887928d8f0f4c31286068007000c36342f580060bd20bec00302f90276001809c8053000c01447d180061f42110c0030441206e001881a92e7000c58842238006088a4b8c00315711fb600187ec9023000c408432980060ca2197c003065d0dee001837a865b000c19644098006102217dc00305f51f9600187e48fc3000c3f046b180061ac2032c00300c90116001804492df223446b89618512211a153c2b5054d253e25c851709cd06860d08502928f2f844324933813e2c5a414c4290f1d200604f87cf857a23da3c7c82908151d6e31e87ce8e47169c180868c83c301b4336400d8bd217bc50c400b8d32182c28983390aaa07842f385eb1415000e0058003001a200439182890f151c8e006800b0f1d13b6276875a82d313b40b4420b89da082a1bcc3790e45098e1318722904f209c3914931928e1c8a47cc8f90e4508de11b872292572724391491f97561c8a081c1030e451b2636487228f531ea439145dd8bba1c8a0adc15b0e45246e4b88722800f001c391416b89da05aa48cc9330e4519be337872291ab13b446a46478c8e1c8a27cc4f90e451ede3db8722922f2c3c391485990b21c8a479c98b0e45234e5b687228dd71bac39148c393ee1c8a283c5070e4522ee5748722911729bc391487d94b61c8a40fc81f0e451396272872290b727143914631929e1c8a0d1c1a30e4506860d087228b5b16b439145a98b521c8a2d0c5a10e451306260872289f713ec39145178a2e1c8a315c62b0e45189631887228b6b1894391451d8a3a1c8a28cc5190e45147e28f8722806f13b401b45af89da16ba284c5090e45140e28187228a03140439145058a0a1c8a27fc4ff0e4516962d28722898b13b426244bf897e1c8a25cc4b90e4514ae27685b486a313b41a845158a2a1c8a28dc51b0e450f8e276852a83c30ce4307841f0d32078442d83e28a4f0be432d852690d3185447f8bac90a308d429185d0908b0c74113829090070ac448047fd8b261a323fac0a316051fce09d849c8fd317cc4b747cf857619a20e9c01303a51e5630688608bbf196c344868b0f2a26bc15182a104a2177a3cac00f049e177c152421f843e2e7a391c72311a50ade32182b68eb708442da4747857a21b239cc2bb0aba2d0a391c72310891cb61698bcc8e470a24445470393de1ce237ac28b143d1bc611f82b304b5069e15d81a68db30af44b046c7903605f40e280ff03d1190611f829886db190433242b7856e0db231ac0e1010d04ce05e813301a517b62fa8bee8b2f1a5c0e0452f92e62962293c62d0d1113de14b891f0ccd13be30485550a26134a23dc1391235100616f86c48707025c2974379897227821b3c51306ab005444743118182029c11e80250e921d4c48287550e161ae426f827314be097c06a80d300ee07f4034805f069e1bd44f542f18d322a3a165ca0f0ca221aa153c649052e26b406f80e110f9098e28d85a512f108161e783cd15ea28ec2cb415185a625ba041c2e700320b9423c81b1135a19ec0418151000106e6431825a83670a1c424418181821fd20bbc1950cf90566102884e824b18643aa89350621042e156825b04b208fc04f88770596207206bc609030201042f6872c81630dbc4c7894f08a6224c443801511160d443c48b511109027617287d0811719243ca40798b0e15cc4504043869e2b6200ac015106500ee3218264803710041a9401592a62234293808b0c6a10441428857004a09fc432880b0fce21fc43d801b110a0d4c06080151122010c444809d0162221c2188079109e035c44989b311160d3c01d887702160b7c17082e3024a1c043aa83fd08d61a2c56b85fb0cb2240c4504125818200945118a0102da062c3da86cb0eb61d54516868a8217190c30680c1047a0094362824313561c3c38a809f012e028c380871b0e8a1fac14b83fd148a1b6423980e4807726cc445834f0c1a030401287e710fe21ec1498159012e028c01d86c51356) (q (ReplayFast.packedGroup 6 0x18941014113817a044c23a811c8de700fc4cf46b38de61aca25ec4bd049e181a038c5bd00e216ea124c24914e1213e0b68acc8483053c4c1407180e20fb20cdc383033609045b242d78c1a1c043a487b913e20f9452882d69057214c415884e944f10843058311144d2906392815a9477145c47943f38c4e10a41e9827b07e528ce18885fe90570a244154993921a2f2a153c6931325012e026804b048a0a9a518c281109128b6213893a94432e0c2c046a7809a0cec01e86a6943f0b4c5de4a19855e05d44974a0f8aa21584114479388361e4a4c9c993056d14ce38487070ea223f429949fd8c2227f2505c54f128927f611f89fc910f08fc4434a05895a143c5d342a7837a0a9a4fec2af13f90cb61eb832c81870f3c06183f891e306541348b2b0a05226e25c84e28ce315b447840d581a619c406a477b8d4a226a2f4c56314090c1e34c8a5c80d309a40fe809f11ee1c24369813301aa0c14034879682fb04040be406d8842029c30683070bd21dec0364a0785760242502c17501ad280e0128a32940310ac2024147828e01124edc4e10712171a4dec06704e126861c584a881c3038407188ec932f0dc41be858a829722fc49688828287050c0a58044931f10ac31c497d8586052418e49258d2a24924b5c8ff131d24b6144883c921f190c48742238446173a494c60d057a2522492c2bd0e09239622384571141224e3da89a0812b038404a80f8908f2f043034637829608e418e46358c5a26f21aec57506b90dd62168638830b215c0c2857106ea0f7c4414583869e0ecc39a8745167e0fec1fe803d079e11cc23bc6a30d650dd631a885706ea11dc44281850b0a213c31b84170572184c01287e7106609fc432839b06222494060870112d61d544ed4477830a161442782b90b0615c44508015143e202c23b848708fa252c44944778c4e0fd40c28585109e0ae431b86130b0615c445084350a9200543f3814f084620cc292827f0c722194215823d073604e44a583b30e121c1c490830511261d443b88743007e02f434383e5092a164c1af84770b7e1d8c10a86c286eb215c0c2857106ea207239dc0250c2608fc12e8701120a2b0c4be8a13132e2494170867180d21af231bc0a70c6b287c4054185830a20ca20ac3c7082a0f9a0c2c52504fe0a34432880b030a02c449683de830b149400a887b0fce053c4418613014e19cc156839b0e121d4451788850c4e18e4211842b07ca203454c833109c213ac47984bb02da27ac1ba835908f620720a7c5fb0ca2194c0c288e5029e0a2429287731141053e472814f07030a0c419414f8ce220f4419814f0caa239441889e90ca61944169893f105a2a74423846308ae2064158894b037f0a2c403414f905a1944329873b125206440c285fb029e00a4270883311ca27a432a88310e7605b42f985fd08c6145c1a88613047e20ac40c82af051602a41308701120a201c13d8637105e1e3c17284df107d053e30988e513d21954418823f004a1944329873b12520e040b6863b029e20cc41587dd106a118c1578819015209843808709120a04843698751051609ec403882f08460b94561863515320a540dd81bf11da26c409b8b7c93ef18c4215891a907320e45034229907208a20abc83902ad081641c8204862320e418849f390722a82153c839054d159e41c856691db20e44764271907209c21f6c83907d927ae41c8b5893c320e451d439d90720e724e4c83916fd271641c8b8c810b20e4042479790721e5a4e0c83915bd1af641c86bc936b20e455d4945907225124d9c839154926c641c8ab086d720e41b546a590721a92393c8390e4d1cfe41c873e8d5720e435546c390721b0a35fc8390d7d017e41c805e8d6720e435947ab90721eaa4cfc8391441067e0cf88be83230014007819091cb23943d8499194061382472c73b109206bc0c285fb0ee70e3c27041858ca2194c39d858300220024009878b0ee62a4c14181848ee71cec32986510b06004400480130f16161412a819105122dea39dc6530ca21cec3b9858315391dce33886530ca217ec274838f11c91cee32985fb0e760a243b9498581721b9a4a5c42301521a5c1d98a5312f51cee32986510bf6223c45085250e751dce5bd894b0f6119c622e86510ca62644338801100261e2c4c28773050621aa4c8c6530ca2117400446718ca2194c49185fb132219c427049918ca2194c49185fb035e19c427449858ca2194c4918255130a212432886530a4a117454e49858ca619442fd84e109ce160c2c28929802624a20e6c60b0399240e2db83549083166c10a85c2840b182410242718c3e09c23e8c61b0fa113de32184f685cf1924173410d821e04323f0c2bd1309066e017819a8b2f186c2cb47bd86e2240a3d9c0251321070631081c08227186c089466f8cde0052381c6930f6505860b087028bbf0be42ef46f7884a1bda1d3c61d074d186630c8a8c831710940c547238ab226c2045c61b01151bc630686f08b6718443de45818d2616ca248c52314d910ce2488432829b12440a644678922119a232c49108c910c62488430877f12441df40c989220322247c491091d1236248848c895312a4420414b829621020a0c1411081050e0a1884088fb11f4420444988922102223c447108111162228840884f109c42044a389462102253c4a71081) (ReplayFast.packedGroup 6 0xc6c24585df0d1a21e42d284ad11aa201c05389da80870a240a3835304c620fc0df88d5095a0d3c01286230182107402182df05f21f9426f89ab10f21c4c38a87010e821d142d984f107fa164c23586df15ae1dfc34340438fba24e4496841d047a2354256834f0c22188c53c89a90c76193c32d865907ee212c43c8a9d079e2aa4228841d11aa08f406080430332065c256834f106a1f7430886d10e7a0b8c4e0808d13de028c19e892e9273107430883c7146508a6145822888db02a42364229900e0a0c1ec880904ce0c3c496860f014e24e4256850f0452212c327815102ea23fa49cc6230b4a146c44584191272172c54e88790ade15b4523884a8453029c11e860f0b6e108c19c87dd106a2aa404d88f7125e1c2429982330ea215442b08a99045123fe50288ff13e1202614488428833169428d8bf4835b20d441f87dd05f221e41598643155e0b7c2db8a93047a099c306802508320d3c14588071542030426f89ab01ea090c38787150e02028c04b871b0e8a06e414a829707fa29140a981ac8e7b0d3c20c823d004a030426f873d16b6090c38a83cf032e0664051874510120232557c35304c52aa615e82b31032149c418481b90362972552caa502722062552c41b1292027c40c4aa3813e24a2550c807103220fc06084a8952b2f7c1aa4a9386aa2a3e13d8bde951b15e45fa85d10b4e0eec02249618d3225841aa4635885218d23fec5230f6918762ba83de87ef187437283f70f0e11ac3fe84f093af194439648e585062a7a415c8e50ca215d433946e38dc6138a100c2011055041e083882a8583275c415417d82fa20aa0eac2c11055073e0ea81ce942f075450b4207840e20aa50fca1f10550d761ae882a8dff1bfc4154497892e20aa07bc0f71055177e0ea85de87ab0f544154035806a20aa10dc21b105504ae095882a832307540c8487f90fe20aa27cc4f910551396272882a8e5b1cb4415421f843e20aa001c00310551ede3db882a8fd31fa441546478c8e20aa422c845105520160ea880485eb0bd441547198e3220aa03cc079105505760ae882a82a3054441548cd919a20aa4e8c9d1105506ae0d5882a819f033c41549df93be20aa248c49110550e4e1c9882a899b13344154103820620aa36bc6d710552446488882a92bb07544ae46e38dc620aa056c0ad10552a16542882a94fb2d7c415416383aa058a4b9c97310552976578882a923b247441547ad8f5a20aa3fbc7f710552046408882a949729f441549af949620aa446c1d5135d0e661cc882a80ab0154415405380a620aa0efc1df1055087610e882a83930724415458f83aa163a2bac575105515ce2b9882a8b2307542c8458d83aa163202cc0591055071e0e3882a85b70b6c4154227844e20aa0e8c1d503a107ae0f5882a83cf079c41541e983d220aa02dc05b1055015e02b882a8b0f161c41545898b1220aa0f2c1e5105507b60f6882a85bb075416e456f8ade20aa2bfc57f105516162c2882a85930b244154187830e20aa0c6c18d105508ae115882a845b08b441542d185a220aa163c2c71055221e46b872b85060052322c2df137a0192108c2110b5d17c644688d688db184c32183e50ea61d3438587bf08da221a254c09f0c1a090a1d1c4a907160e8a236c46d09962592236c74d0f7e1d240b881790c260094321823f12ca09942a8856114b908060a7846c838b071441541ff83fe080433e4119823604620f1c1e310550b4e3228ad283b30ad40ec855f01c20a62117c72b0645041e2c482d3045e041a1fbc5f107ed0b6616c882a95171c8c47f85b29503202c534c67910292866291829c93b708fc50c46e18af2276a36fca69105515ee2bd882a8c9b0ac402f89450df2038c32680f90dbe1b8409088e90c8209640a981c28bb3009423880c11292176458d45f38be617e42fa85b50d8e231a0fac5c503ea16ea4ebc52313ad29de3288b12858308bc160831c94e70a0c1ec4a7185160052537c6090c7a158c3364a6d888e274e22b8896924b08f4492498b8aba262c4e9499391a6168431283530a05060e0c1882a914b004c004801106551f6e2ae82bb1326288a3cfc62711091cde298809f1149187e30f8b5c882708fc158841287cf029c1e384210c1e0c441f34189831220aa29ac53508ae1f6a29ac79f08b61cda259c4b30a69126e239810f093501de03b80d490c30f6443049ad848a0b944d6498f8c4e263a36aca731055034e09c80a112f61b54069493b8c16199231ac27b0c460bf41e9893b10521f2c1f9808f0c6a248a49cc65b05f21a2237bc7591675160e1a787350dee18745ad80c1032e06642c143a78c3a0d3c46e8b73073e0e9a183c555060d20b6117882a87b30f644164605858220aa1ecc28910ad08662a48559043220aa118c2311055081e30285fd07b20f6c1518a8512e2072449c8008839f26bc0e782070a0129ae2a485590ce62996169882a813b0f4c04e472b8e5627ca47dc09f11f50e9e1a783a707fa0f3405f8944924f109c4934437886e124a52fc46f166929761e583c911d9051e13d882e813b109c04e41418282051a03ec07d077d296e53288849373085c4dc4a5988c2052a529c931106529460ca8a029307109440a485394622182246c289153908de3248236822704d417681128887110c094848c840b17ac102411d87a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa40d68807084a09ec417828307b200e404c8353107e03045718831025618641a788f90c6104ae34a860d0eae24243ad40998c4e10a44a14039851220640028019109a1a5401485210fba20d413d882f05060f642bd803900bb020c43c403985a205f40ea806500aa08c417a844d153900a614183d9051209ec417823d035a201c00c884d000a210c02e892d007220fc04c884b0d2a1e4c0d381c115c62064416802881330a2402e892d035a09ec01c883f06a6201c0028425105e0064426828307b2098c1a7851b0b6a24ac33f8139013e176415c82b1092e20c202ec28307b20a2442181ad100e001405380b70512210c02e884b035a201c14183d9014e184413d882f047a16dc12f825d04660ab404c8497116d01761448339035a201c14183d9014e1844002842504f620bc11e8019109a0d2c31e86950122003c1f2882d15ba0ab411c88190ea61524418870b0006097c0ea816d123a0192014c2df10620b440be831c800b0014290828f043e20b42bd85d1077a0eac47283d904f61064251898f094a212c306816107ee0064426882f107e08f4060841d069e01741ba85f512fe1384014816d06620204095825b0e021c2448289ab0e6a280c17582ed06c6051c01e803f011904ae11c82bd1062149c40c405d8832087c002852104f6128c4c7883f069e0fdc20e882f01820a3c47283d9047a12944258019109a18f43068025125a29f41e384ab1745003e05382bd07ca1e9c1cd4005851e23941ec8419043e09ec417823d1086006442684890856189c095892d07ee06b440f8351095a0544205840501121e3c05c808f0e42120c23e8005001e064c02e860702d2079c15686050dce0a7e172887883cf20b40f3863714ae125c14f8a4b08d1079e4168045073207142a28a9d08ae19820b4c419043e09ec41785b7125a0a3c47283d907ee03d40a482d114ba042404c82df00aa212c3738065047221e202ec82d02d2131429c853f03ce0dcc0f285cd00ea0b4402e4151843e24b414788e510be0f64012841907ee0f142fe85ff02a21d24425863d04c912261fb88e507b2087c095892d014e09ec0128419107e091c4218939105d04ae20c856b02562354421412b835a087c13d84190ad60a3c0958039109623941ec8a4f004a0fdc00c884d108620bc3ee883f0c7a12b411e841d069e2d6c060814703322e8c1e683cf088a114422a8a9d103214b415e809f095224a44f0892f05da04dc0bc808c851f16dc00a828f0a6a1064244828307b208cc13d83f7035a210c417883f0c2200e449680a711fd0a3e29a841909120a0c1ec823304f60a3c1fb884b108620bc5ce8453125914d640f842b051e0a0c1ec856b125a0fdc05385b50a36009413d848908320d4c495883f048e172c2bc82b9088e14d22e5c56b125a0a0c1ec83f70832122411989d50e121d44053885f145d15e643a893911a1149e032897c851f0a3c29383d907ee106424485b70ad60054496834b108515ae216881e8a4f16dc395428f883216dc147872b07b110662db828900290a3e2db828f04f60052147c489046609541fb81ad00320a3c293892d00720aec426883f105e10741a784191445149e11982bb13aa1c1c47e8a05108512262db8521002a09ec14484a3094a0a0c42583d905761222252c5210b6e005424c857708a60c6c2e88457094a2a0c14e44a38b6a0dd44fb44898c1a16dc00a828904f614844c783f7003220bc426883f083a0d3c4b6892d083223dc04f845510311066060860d004a1c04474875513561efc1fe8677137d0fde0d685b7077719e400a434b8ac60ce430580a702ea0d2c2ff85ef0bd626ec5a7434b82ea158c3a9874f0e1623f44b48b4e861f029c39d42638836030430c875f0d72117413186511591098e23088190a620f6416786710ce508e6159822991ca0f62112c339083e11b210fc5b7002906b62db8a70803316dc00c801482c3060c38c40298a4215ec488802909c1051e0cb882e80ef027c4d240438fba20fc4038a27109500665398043028e202429082890032098c2d2888b08320d4c2b585cb15390066144828b100e09ec4178043028e2024290862306a2006416f87e5062a24fc4258aa900ee2b5c10f85d1077a0eec0d681611539087e311807715ae2aa416f88070af22a740b08aa1035a11220b0c6230c6a1fe44c2892c80ef148433a834b0d0a173c2e484a30ad608940d6401985120a2c403827b105e010c0a388090a4219d41a5862314f201dc1128019107e08042bd884b043e17443068aa90946206c552407794f21a2c2f68659153a15e44c84019851209ec417823d0516201c3ee86750086051c404834b08221484012846b044a20fc1a780c107fa1d7c38586b90e2e137c1398199003224b4218839b014e0ae403b401980862024144867502c2006442542258916121c5468a9c80330aec30682890516201c13d882f106a1f7433a804310120d2c2088025085210b441f834f01822a941fe85270ebe21e438586b90e2e0e0c47b8a230316137c00c816f0d4627020a3c289051609ec02186230cea0c5c11c86b1105a0c6c1128a790912177c43c82af108624fc1a5882f100e212c54e860d028e122c242883f0862117c55241478af214842f687728087010c144827b105e09ec145830f125a0ce414484c70c4608a418b86b1105a) (q (ReplayFast.packedGroup 6 0x20dc26683310046009c33a462990162a7c42b87e7144e29ea0abc87b0fce2f043cf862902ae219228dca9f03090bbe530851b002a2f040c4816d153e215c30980a705de0614448451b831205b454f8857002a146c448895d0aba0a344058525153e215c28d88910722005413f863910ca27544b688e9110a1efc5e5842a872329842928a9f10ae16d428d8391031206a4330891687232a7c42b85250b6a146c13f84b907c2226c4a7885906620e4401180270cea01e4450853709fe198633083528ceb21942118891153e215c00780a70c26005433a89f911ed19d621180a7055a036c0768109089204c41f2859d127a2822153c2e5054d084632d82110cb119c65e08481140119864c788910b3a0a1442b895d0121119e1a484fe829b169c32b40f581ea053216ec0f508cd058607a82dc81e703d407941098212058216dc2db02c1116e22d816088b311640b0413f827e058202ac05502c1016602c8160815f02bc0b04145828a0582230c46102c10b0e161816085ab0b540b042cd859a058202dc05b02c1117e22f816088c7118c0b040ed81da0582080c10102c10416082816081d303a40b040ff81fe0582075c0eb02c10c4e33a8312891f19d4247452b8cea14aa32dc68713f5196634589fa8caf1a244fd46518d1a27ea242c48513f516a62d489fa86170c2c4fd430d861a27ea181c30313f50c0618089fa890f121c4fd448b891627ea2d6c5ad13f50be617c89fa85ff0bfc4fd45a78b4e27ea2d1c5a313f516962d289fa86130c244fd462b8c5627ea327c65913f518de32b89fa8c5b18b44fd462f8c5e27ea0ecc65b13f503562a781d8805700ac06a417b847a05ea025c2b50095027630d809c84d709ac47846358c1a262a0c7c2eb031d13463088a8883c3182c0f043eb8c160faa13ac27509a11486309852080ef0af403b44b7864e12da069c42101a50f5612783d48c630acc48744178c4e20a2188c4170621059e0b281668c4b184c40146238c1a1f3a131c26317810c1e28983068307060c37146198d322b3a254c2bd095117a615d85e88bdb10844bd45e381521d1a2f0c6131201177e30687b287bb197c1ee4035849e00d2061c62101850d261a487248bb3182c54c40a5884602920aec22b02b913b625d84ec8b97000c2f145c794ca1fa22dec0030bc10b062bd82c0868b07dc1a2420d800608322cec00312c107ee0c48a10800307ec0004141828205822bcc7ff00061fea23fc47f13f50eee1dd88148adb228c001889e8ad70c143798a3481c30acc0cf890e809b03e407e804d01c10dce0ba82bb14462434537402f86e61ef2016c02d005e280c3f1405380c2086c029818703d90b1e16381608a8b18340128643047e2aaa240c48113f508c604f80a7046114fe43088f710e501f603e85c68a732f6c0b0453584aa0a42293c695012114860d887f110050bbe2ae82bb05de2d0a28dc255030913b62b986fe89b723cc2d08445124513260018290889f113c0b0444d889a0582262c2e50fa10bb60e281431089070e14a82970386038c17644a581461faa251c17512d6288a244c003111e000c24484998366205224bc6090ac219b2244c33900060bd446d8423110221cc00784498892058217ac44705e90c6e29987090e0e1d4447e831b09b511a6050809f10b90bd600182f5111d068648f81a1077318941a942f580060bd4285820d090608d42e883b9112e25e4229850f08d2233a241c00310910bd622d816108a6000c45f82f51092108c1438a8088d315b41b984bb14310bd6234856d133611a42b6865111d62184158823f08a6000c45f80a9117a1cb424182f5119d120e158823f0152000c25d848909060982244c00302da261c42444838e121d441f283311386148c42442f582ea0bd2234c00313a511560508a9883ff0ab416a81ff11ed0f1e0538417078e003451c4419850e25521fbc0250c3621521f4c21b030e078a1ccc693070321241b5c00312dd0d8e03282a086af0e04424431b8bd613241f442f586721844130892f0e1217ac3a88bba85db0dac37c410d8d2e009408c810d16750b663c4883e85a30b943248935023a296a08dc11b00e10b2e2a4855d031225fa147c455126d098e3c4879e84bf156c5e540d985a20582035c13b00d60362107c20f036908ce15c823194b2058210fc45502c107fe04f816083cf183411f8643131505260a48160820f125c083416182c220920e0c811063903c60ff85bd03e207cc33e40ef8b3a0fb42e2405784a20a8c15281c501e203bc02287f70436015c0f641ad8af6230a0c9c523093105f6128884682d323f4391416190320a2440e40b5847a02d20a8c4250d9e0362095c51309a9041e2bf82d90ce61944001888f020e1ec204cc0030595018e17981d480730ee44b140038b6e000c00a402993ae266200cc23d128d001634a82bd0121000e14183d9051209ec00281ad00322134403882f084a00a42908003109615dc24c85ab06360b5443c85d10b922064172838b0272027c1df89e700c620fc1ab80990539000e014828307b20a2413d882f047a06b44038019109a001431e869500061e4c206883f013224b2001c005051200644268695005214840d6880705060f6440c8039125a02441568239057620c4416857b14fa172400184b9097613b40ea4039800a0a2400c884d0d2a) (ReplayFast.packedGroup 6 0x8e42ce87890da202fc2c187970e2a1b1209ac27f10ca239400a800b11060a34286880b098e0d443e5888516b60664060885701622244306802510f61f9c10f841d069e1554256850d0b3a0ecc36880bf168e1e1439786ab0b2a0cd439f4125858e071c01a80ed0551042e20e8a3e80f3002c4418429085e202c44282e9021600540058883085a0ecc05888910b3a10bc4058429110a0d4c20887e702d601e409288890aaa1824419851f04fe219447288570bd205f40c287130e2a1d0c36987710b8a062c1f681351329061628f83b31406137c0ca85070b2616ec3cc87a50f4609ac35c87710316126c3cb417d8c8608e44738aed0f72164c4828a510a050496419800b110610a41a9810b0a2e16d425c8505032a13fc2c98079002a10b41d980b111221674092827f0b7621943cc890502f901e608585b50016220c214835306ce2224419827f122e21940ca80790e2205f6501822880f3042c005888308520d4c41985dd06ce222425c850b139e1e2c1968125085a02c4448859d0f7e01e447288570c1a239c4ae8877136e07640be416b906609fc432816b050a215c50181fd0d8905ae08581250a3e16d400a800b110610b41d980b11122167421483530e1e1c4c484874303ea0d9c44484b900f213fc2c982150b8101e6085800b110610a41a985dd0a3e12e44e7878b024a16d40588891085a1674472887f10ae01e447383dd10ed0566482875516a904960588891002a15543378888817f02fc09a84730ded042e419827f0016220c2168429110a00543c4834f0a2205ac1d980b111221674217880b082221ec3f3886501822d6c2c188330da2065c0cc87150f1a1f0c3d187090f022374085828510ae183436281250f2e1afc56a82b70dda05ea092c6c502321d6424d410b8a2212b42aa8609060e13bc1b68335074e0e7c4a28755026a1da459d40b18016220c00a810b02b20614058842914fd02c616481590016220c058883304fe254c092888506a220ea092c1590016220c0858185106609fc43289531016005434b812508c10b260ac818504c600520c2c00b08a6220a0acc00b110616d40c283750216002c44180150d2e20cc4a9880b02b221dc164876905a109ae49a87550d2e00940608471083609aa0acc32302b109ae13583f90b26290a0acc0150766146c44483670caa239442b883304fe219411e800b1106254c405810b0d2e1844230845d08960f7c5438139130212fc4f88a090f5a05640b6876f0a8e1b5c3a1859316650c8e00588831066254c405810b002a1a5c384877105a32834230426b8eaa241406084710b2e09ac50142c9926a239442b883304fe219408580150d2e002c44182d1172e10a444241858a3e20ca085c8330016220c4a9880b13122214191842d050a09fc42b886502160b7c26f87150da614c4230410b8216002c4418bc113d2195c2d483de8217002c4418953101626244428bc104fe21940608285030a22241b38857047a0c8c216841d13d2005443d87e7069e042c25685830da205e4164871505be09c2191c00b1106254c4058989110a2f0420e89e9002a21ec3f380b10c7224c4444827f050a142c256886510ae0b2416f84df0e2a160c22942c98cb227d432b410b8c22002c4418429110a0d3c00a842d0f1205ac20884ad0a1a21ec3f3831106460ab416d82c90216027c09c847b10ee1c0401f823f120e24bc5a084f111ba0cd405f859b0c990c8e4f4800b110618743394311975a08cc1188c02824b005420d847101820494365853104510c2609286ca825b102c096848e85df167404842d788d6164c328427d91ea2fb44278958812703ac1c9400b801620ca013c4bf0b52196c284848106a5002e00a8a9f10ae009c444833906ce29ec4a9880b014e108c10c87e71272221411e861310f6002c21580930aaa22444158931055a0b6c256839b013624bc38489ef0ea211544f94093953e215c3f38a7b004e22244a9880b1272221400a833906ce029c2118219001610ac3cf853307360ab416b87790f021d442ff83c50bce263c41589310126224413e867085af2a7c42b8027111229ec4a9880b014e0d9c19c84230fce24e444280150432002c215874b1261086630982ee80172a7c42b802711120054005889107661f9c53d8953101624e43cf8423014e08f41b383390c26009443d82d713ca02ac3a487530e9e2414385873311fa27c41b081710612152410c867310ee2b04312846286130d3419c874b09a6147c19184ab0e52141434f8195022d0bbe2ac81750a6627c216bc2ad05b60e6c104c7a713d9009e013828d0a4a09fc54f885710161f9c43282090437029c3098311082908264c78884804f2a7c42b828d1016146c448859d0122146c44882ef0a4a2a7c42b82ad0576208406d89df004e03a4076821b00f222840abc05b03d9009e146851b11220ab454f885701b618a444282bb002a0ecc1c883511016055c2ce8421014e0bbc29280250412166431e894d04fe009c23588650bf61804301840f05ae0a9405c89050801082628d8a9f10ae036c15681d90412093418482a48413146c54f885701b607641468891055a18a4442882105760e441a8880b02ae167421080a705de149443282d7120a009c300860305520a9410482df061a0114362821b00aa02e40f6840f090e01e2013c3e109ce))) (q (ReplayFast.packedGroup 6 0x22fc0cf842306722af4373868101361c0438488e9017a1c3c09087510f7e09bc14a85d9092e07dc4e440f38592005413c842f002a0b2428d81f905121204242822101e6140446382cd052622bc20e828110c205845318aa2859b10bc00a82c908d6120424282210a3614044638149063a0b3443085b30e021c1c3aa88fd085e05d42b188af0c4203043048015083a128c1fc83ad0bd60e7c26a4501918e22bc31080c10ffe182443c828110c20aec11e86150e022414509827309b213b620e806889b30524161831c81e7120421780150592146c0fc8289118e22bc3ff88a301961214110847f08d61824140843f10c20af404f818110021c0438487070eaa1b4c47e80f3018621e21adc5fb0a01030e31080c1083a042c06183f907fa00fc1ad83590bd627044f784d881e7076430282ed05460a8412880f283f3005417c887909da10bc28d82c90a120a2445781f90e1e1bf42d9851f85022182284c4810a1113b600a82f910f2146c240846b059210bc28f85090512228c3ff88af03f20304310870f0e2a1d1406183f9079a214c37e860909da1bc42aa8a0e8a3f005428d848105921074284451b92ce0b22284c289118d141e143881489db0acc32189090cd90f461e889c0888721c450988c4887f052406c831c878f18ac31b85a90cad07e616f82f903f2284a164c2c9109101f605c80c100fa231a1b8c451088a225c31b85a906450b26425842f002a0f1c14188610c222f041ba850b04f60a2c0018371057a13b404f882f0f92200438488e90d6a1efc1648861057a2f0400186310cda21e431d82f90c0a110c21f842d0262082c07c80dd05410f1e424801505060dc44258861057a217c5e08003002a20f43e480a90516201c1e38631107e21e4240841583b210521b8c21f002a0dc4281c28310910dc6424884b10c2140c1b8842f069620f2281c691002913b60df801486e3087c00a8371105e132613d884886e30d5c133837101961324425896f002a052406c80cb04ce110c43c885f10c210bc2aa883d014e18c2123c025014e091c187444383b20be4221884486e32554403430d832e23b2163c2c7061a0dc402244d38b4a191a268c447153913362ba8a9c8203040402244bf8b52151a013c62b0c6e009a255c1d90249126e21784838a2625ba217c889085e210a0a6c1d90616053221fcbc103b21814216843f088511ce15e8423146d11b6060858316b60d3c3c687c303322d1c05f88dd0da2097c4a243ad846a14741d6446582920be416188b488ab0be416182a288730b1c08482a5072e01643f6846485330a6421c86a08203071408082a088872f0417c8659063a12144084125849e049221fc5ad028510be14488ce885b0be432b441585f21962209c39703d910260ec865105461964105862a8803076432886570c5a110a074c97701d201121d6c5a50b9e2fd41de83ac87bf0514022430d83b20c341ef437183b20c2c1b843df858e03a415243b985fe18bc32b43ad8c561694147827f06e5013e1d6804e874f121411043a5890219621cfc8d70a26233a1c9c4b90c56226c2c785a90c6e0e4627f832306a50e1e14588da86e7169432b4371838a0a8a13bc27704a203ac152436f826a17221b6c51d11920ee4469436791d21df42684323890218b432d42c982ea1ab2111c4810c5a249a09ac003111e04d416482f50006236c19185bd119e18241ca88970a6e14ec2e58549057605d4356850f04462122164c2f50006236c19185bd119e172c44782c9069b21841b988ae8647000c447834d0592233c1918860869b000c17a88db0a9215ec2de843b087e111422488bf026a182c15f80a90c6221e419a870911d21d443df84150cda231c31e82f90c5a196219ac8f7115d003600188bf015216dc1dd831b001a22743f088e90bce1efc4b243238006111424488be863716dc21183ba85d318ac32b42d18a3a120a165c90305930a0424142af867211b2147c30306020112111c51d0c56196c32b849f025e088a142c449112d09fe31585fb0c9e18dc45284fe84c7193c31b8896830b21e4157886082c7058c446850081b7130453a40b1917e231c43c841310c1013e2b2804f066a0e1a03ac075000621244bc886a80eb036c09a837100061ea443782f5119e22fc42488af046a08f40c280b1089e0efc05489e502d601d43a98a6503da1c2c4f1418585ea000c45f841f06720614143819e830b15fc0ba8549063627c20b5c1750152279415c898c826b000c42940db81b625e424140db8006225c001857d07162124058c51d13b901f61e984270902102203cc51500f90056447800b801601e4529400b906628744058135111205ac06d80b11122239442b80790016220c00a852504fe21940c2863883fb15242ae818909c50616292860d1782061416589c71001071e0cc86bc81b702c4472885712ba036c41082ad026a22240058883002a061422681c708be22820e3c4ed0cba00d419689cc830b098c10f416b8016220c09a88890162224400a836f0749046e2cc87b90f82241c49a874311c62a6c08d89ca826b20cc1a88015016222442aa850d098e239442b860d0016220c3f3827f10ca0a3440587cb110a030420e8b5b02d61c0c09a84a9013e05f6318806882d72d6c0cc841d01820d3c4728857004a02c4448800b1106005443d87e7051e) (q (ReplayFast.packedGroup 6 0x10841928368874f27a44f8870711fa29ac5c4436d844e29941b5896f077615fc2e381c1016e10cc1a8816d05fa07b41cb82dc86d30b7c4de828e8623113c3b241a5802a00740d281bb80f6212a0d2c9e913ae0344144826c82ef0b7c531416b91b6000c46c401d803a04ae0e5801481af04fc1ef404f83b210b2026c6630eed0076217886102ea013402782b9003a21241c0884b0ab2035a00ec04d085e21840ba801505120d1446d88af0e0208f4482801d0f35013e026842f10c205d402788490702212c2ac82bb01af009c2ce8003085e126c06b404f809a10bc4308175002a009c144834511b622bc38088e90ac624143df801d0bd2239c43c80e90905007646d801d0c560054013869911ae14742d2823517ea172413f859106da05dc1b9404d90c2255c0dd81a5002a00741448807013e009c09c87dd106a0ae4217807512de15644f481750c2218ac13d88fb105e1c24383873702d61ad447e883f107a10a43e5849b02562ab402784af096213ec026842d10f1069600e801500ea27a4188887905f20b141e381a48623218445781bb085e009c3ff816b117e007400a807506220f1c4354311885e25bc2ac801d002a0b7c1478067073e0c420b5c23d0c2205aa0ddc01d002a01d44b789e910c218ac21782d506d206ec230842d107a2a2c43c4369802a198c1448777002a0a244ab801d00ea10bc4b7855910c205d430883e1115a0c2a188c23f057205d4308825b00820d9c380871d120a037c33e427585c22512122c245138209c200ec015003a072e140835683731e5c13a86be81d308d417c81d905860c8c18e85f90fb20514151840101d2072c446401d885e21840ba8027003a21241c085590a1a06e4425859d0576035a0dcc861085e00741c08bad0f061c2c4248bc1002a000c4ab880702ea18444f481b903760b541628310837321841dc842d030a06e200ec42f002a00741448368874b1674473436990c222bc25188da868b21844578a2311b50c8e0ec82f90586053418e865902460f7a0f0c19f117e10840f0401d92ae0054013842f06460a2400e4311813e27f443c401d803a25bc2ac886102ea20542978310803b218415c81750c22009425685b7000615b41dd88af1306143c00e8231027208f44c0847b125e0c14380803f06b22414483891504e10c8e2178027002a255c430817505aa02dc4b78289064502de430861100060264185819f016e22fa191c861175a1e0c38581750c221184185c861115e067c4f8420d8ce6113c10642b582ea18440b585ef05690aa600a8287070107460ec80eb0c0e0a94154830b0a860742187c62b0982181a180c62d118d0ba6128809285b727a433942cf8b121332164c45d0ce6112c26640d185b6034433942b5883e1e820b3ca9510e501462d682e8804f014400a8027050e2a0413c8289050227a4217845302ce03cc3ff88c710c221cc49c88be844308842428658855f0fe41d384d8848f21e4463886110e622fc0c2824682cf005417c8027050201444f4845302ce0a1c540827905120bd42f8842f08b621e423481c1064629b443089fd0b51059e0288015004e27a415780f305f218b413c8281088e059a157c287150209e4144828108a607063ff88c710c221cc10d88be82cf115c0b34027802a132401341bb855e19ca013c05105ea27a400a802712aa07040dd86510cb22f0414882cf11d60abe5ff82ae837706ec5e08848837711fc0e08051002a27a401389551502195c0dd82cf0522005402882cf07b20b1421782d510f227a423f82f5056a0f1c22b8822856b027c4fe896e83770bd422b81bb056a0abc47542b58ce614dc41141c180a200544f4802714ca070432c8bc113ae29b20e0c48509420702157c5370b1906ee53b81a58b562ffc2c6416793ae208a013c0150a0610bc00a805108b60be443c895503760ad454089e9062a114c18082df05ea2184148886313022f04339870117fe285c482858d0a6e0c8c2218869004e059c0d241bb93d206ec22388e5035623aa0ddc31505f227a41488bc1088e275c07dcbff1045014600a82c900a201ea079c62d0749030e113843e80f70a2446d40518a36005407981bb059210bc14488af0ffe228c304828110c20c3c15e834510f201ec463818105c218244008701120a0094561870711fa1c2435a86d30eaa027c15e810b018600fc01e86bf0d861aec3b183c106d2038c523805101f501ee2178015059203cc14481bb0a360a04430830f068a21e43ff88a30c5a19643278637112e01ec0a189a10822109c15788be80f710bc00a82c901e60a240dd851b05022184187834510f2190c30488af100223a43df86510b4e01ec4b243458c1222bc4008701120a0af411e80250ffe0a4c0ec86590c5a231c060818109da09ca187c2c9002a03cc14488af0502218428d81bb0ffe0d1446383f910f20acc18782cc87f3076416184650cb217e42044345802a06ec16480f3051218b432c81f98c9e18dc22c889683770b24217801505be0be414781f90a35037e14a829703760d1406f86b2875322bc17c887905be0a0443082b303020ea4166c21f117d07e643c8289115e091432188a30c120a044308025056607e404f88010e0223a448281210f7e09bc14a8965092e291c0aa81f70aa2070a0fcc067043e026e15980250196091432187ff1146) (ReplayFast.packedGroup 6 0x434a80270ffe228c041863d081a067c12a861b0c122b741f285510ac21d243a9870b02260c2c0b884cb156601ca020c95700020054013842f00820e04425883d100e1a5c062808793ae034432984631539010600a8289008102162318310808300544ab88a30ffe22fc45788db102a010403a896f03962184000842f07ce029c1d9851306721a5c210861b004e279445c87490ea61d3c3a6803f120a24d408987330e861db407783610b7208ba020c8bf12ae205446d88af0ffe228c00a804112de072c43080a7085e00042cc8697076616c42a585570672143425684210c360f9445c87490ea600fc48389350226238c52f894480a701140e282a08083009c00a8a6512ae089c217857f020e02dc0b681ed072e1ec43394027804e00541418052804f10bc000804110c2009c34985130bd101c61448014808302140208453010d01060298015151e014c00a82db00a60054042828b07c2009c430807104660a2441a87dd0082201a042c053002a2a3c4308053002a021416d842f004e00540298175047a184422d82b904b60a2438381691079021601380710109021e00a82db00a5021600a8053085e21843088289107a0a2c042880680a7021c04a88db002a28c42298027115e025446d83e10b6e0e7c3ff88a3002a218411981a5008310bc01383b300021cc411e81750c221a5c30d8559084a096c1b380410e021c24383876d0f3a1f3448286d311fa26e40fa810d09ae13544e2833d0962014c34f4095802a072c00a884910de22fc013842f10c205d439187830e160a1c1854087802a22bc518802700021a4c21780b510c102160538421085e05d400080270d2e156413389f104321c0438487070642241449a86d30ea223f43a1802d1532135403580f1136617944e24027810a221c01340858596009a039c6a511da1b6c073808680a7045c05d819d03161aca013c36b0002009c1a6842e804f0dac430816b00020d54029803b058a21e421788d705ea009c15c86110af215b445782e505520eec04f81ff02721c0438481210d6a012c07e405382d60dac21788d705ea21840138355056a01d201dc8d7013222fa013c36b00760b34430802702d60e041aa842f050e0d2c1dd403b90c2009c0b5800106d622bc11e81a7085d009e430836b115e0d544b78381085e05d430885790ada0bd416a8075050e026425683bb117e067c18584210e021c24383875111fa295454c802705aa1954106402782422414430823d085e05d43088025000221e40c2864905ca11e414b8085049206f456188ca803b18b432784870cb1000600a81cb10c20b240008073004e10bc00a801d013e0af43048211007615545e587c50e1620045ef853e8077027c15e81390c120dac2b6857911ae0e040b3853f0e021c2447486d30d6a1efc29880f9118e0374316803b10f2076417c8605150a07540a682a50cb2048c1288487008a1e442e580528077027c09c82bd01f200943048643012a18c407183850a92154426986a5095a00ec11286b680a303fc1504043933e06e2000c01d002a0b24065842f00e61824013809b0b6e155434c80e10422000443c8101003a12ac0ec8015042203640398663004e0144424882f17820c7432c804f10220874245812904ee010c150837f107a077c057810880a3007425581d9002a0364113828900a20a9416382a301d603b402a81c90f22225c1c6805280a3005400e822709560364039866304a21e4402c818703da078c4cb81c9072a225a000c42f00e6182411f82b3004e1a642aa88e70f8a1c2c12d817107061fd43e187710f821d0c3dc8545024224143218015003a0384012802d0d3e055c098813f028a01140f78051105e2b0c35f83b7000201c62db849a80a307bc34f8289115e2b0c35f83b700a20006038800105310146285850d0c5616b40d1835b00a1055e03980270d3210bc2aa88e70c121f043a18015003a038406c831d04260c1a070c0d905be0be417f828f063221e443180550566239c27b87c501ba1c2c34781088137007400a80d90592032c217807306d625bc1c088af110220b416e88790136211409f8145008a169c00a801d105a036421780730c12009c0ab85490b96113407041578b9a17241df81af02ad026e065882d05ba21e406c82df051e019c02a809b089a117c44b85cb0b462f940f643238b4e1722080c2f901b204fc0a2810085bb0be406c8323108a17e40a282c6859300540d2c41914d101ce0958072819b02e40668a1a80e701cc16481a485b70a2442542c9803a00544f48a65119a27a4532820985120b22039c073034b06ec00a407392ae007400a81a510be009c21780730422082441e8289117d084613d8880841318ac4308a6513d208443ee882f100e0b6c10d82cf107e121c104865884230a2443982270c5621844098a6513d220540e0821102da08241e38659090e06ac209889684130be443c82090c49084610489f080e7299410882dd04f201ca16ec9e9117e000c5e082db0b1215d407a82dc80e7299410889e906da01cc2db88af17820b6c4eb80f506b908464f4884900062f0416d857501ea0b3a039c07306d903d621d821080e716dc1138861102629944f483a702da05e4192831d051220540e0862d0cae1964105812303c601cc07a4325847a0be443c86250e021c24482875112be)))) (q (q (ReplayFast.packedGroup 6 0x204ac4eb0001023625d8000811715ec00040858a46000202dc577000100b600084b90059011e429888e8083157415f89b68077000428a857b105a136c2e4402d89ce0d0c1c9402985f20aba013c4c70003009c02d801500022254014845d0896275c0098009015d00a600088a30ada00a40424001800200a610880148003010400a812b10c202dc01d85f702ce00a40008874805300540138028800310bc308802d008e000415e8127012a1b6201dc0b70256218401d80150516009c1b5808b0896275c22e801306ca0024452801101960cb420b875c811710bc1b5850d0002011c34b84ad002a00b4013808b0132028431e81270aaa046a045c36b002a00b404682da807700540d280b7004e000400a80b514ca016c01d8599008e1a5c09588610116031443c408b805a218404f842f0c220004158808b0f8e14fa065c001008e1a5c016841b08e214c40608308816b04ac430842f0c22000400a802d008e02d446d40b7928e04ac4308015019621e405b81a50002011c1b5869705ca00b41588649047a10bc3088015013e2b8c12e82890e0220fc214811c816f00540d28001008e009c00a812b10c20fdc05b88db14ca016c01d8697085e00b4065887905ca0ac4324823d0c2204e404f8ae311ee176c46385f30e021c241018905024224d4369841103620b9c4d68b7d02aa15aa065c12b10c202dc0658aff002a009c30286550411032e00a81a50256218405b88db018b011c0008015004e181402d803b005a027c09c86971092089c217861114121dd438589f102da1b5c43540b7885e18440008015005a011c05ac1270f8a1c2c40081a4805b005402d802d112a228c2b6846104f60212057c011063d021647283d910ce08f42178611004a00041938321114e269c3bc84ee805b00b42308084805b084401640ab80aa07b2016c1bb005a2f8204aca2105361f140bc81f10e16066a016c04700021a540138041039621841fb80ab005a0dac4b7857900ba00c641680d9015a15bc0e481e900aa04141b1402d885e12b42868095005a2be40184095812a011a055c0270082072c430804700021a54055836b12de15e402e87b7015b117c22688968157072c430842f0aaa069402380010d2a18f430886650f722414016839c80a3036409f81451022019402281c500a207a2042c05b004e275c04240a18ffe0a2c3eb4099870e205a039c44f01f5016e1f080418082011e02d80470295016e4ab80ad00b6005414488e507b2000c000863d085e183c1b587c9100e0e6405380aa80b722bc0568663002a028401380d91092089c061805b10f2019417b809900aa01cc22c81350b1607241f482e90f2101ce02a81e903921164142405b902a212400080150142009c1408861014e02b421782b312161c0438388e9120a048447e87bf036226b42c08195036e25bc02d84890b95016e00a802701b2089c1408861085e07940f4848902da06bc02d8a0500e502b60138015014202b41448087810e212a056c0a108b6236a050c01501422a3c05088ae815719943df874d0efa0faa050c001014218f405588e506d60f64349880e81570054424851f102a10bc046896f06360ce400740a18142005401380ab015a0a244258447059d02b601388db088e06aa055c01501560a242d5884a815700542d588da814321e4217860f014204ac43080a9121618c438085550aa21584090854506d602ac45740a180021924217860f002a2a0405080ad004a0ac411f8abd0e021c24383890502422aac3a888fd03760bd44b780b50a4226b44ec81f702aa02dc05785d302f20d0412540b7885e155c2a580ab847e0ac40008649004e0b9429089ad03ee02aa05aca8f115d02be3a5842e815b072c43040ab82aa070a04ec905013a284c463407b88a6236a01ac65d0069011e03d883300f6256c03d880708a6212c02388490422072c1ec882f043e0236217861100020af4400890d0b0101ee03d828d111e0a1c03dc08d002a114c03d408d802a072c430808d057a087a04cc125135e197c32e805b112d02364308047000210bc30485810f8a1c2c14488af102a200410f404787020dac447828712de02341b588af110228c42bc856d008e009c22884450b96225c2d0864680e7264c44b404790c208f440a80010c36009c115863d085e18241f084ad0a1e0264039821f10020af404f87010e121c1c482812104ca1ad447e8bc5015621e432288b505da04c415080ad01ba011a055c2e508f206c4055829680e710bc28784ad047a000431e8609004e0ab406c860500e6027c43c87010e0e177c1728905024223f4254867d052e2f14055c0bb032e038c5154099885e143c256823d0002186c31e8609004e1074060834f16b62e8c0cb80990136030c16f84df13561c4c38087790e821fd4278859f0409026e15e8aa302ee060204cc02700020ab406c8605053e0602046c96f06d60bd446d4073855a28f406c406d85fa01ae0968404808300042178957008218f434a807307020d5c41a87dd107a201c2aa88611276108405380250f721f143e0806d15ba073449a86b90e8605e40b884cf067e0f241e5856900d623b404682d303e62a5a039c015051201ca04ac42f0a26155400086950c7a182401384ad02361992039c0150a3e22fc2178339008222fc2178957102a1084457823d0156) (q (ReplayFast.packedGroup 6 0x4a004c0d10012223a009c013111d009e4478a31004d01d60bc817502d205b419889f904c1009e44781b3004e00044308073111e01d446b88bf102a020c040884881070ae44a5408182f209b40688080804f009c0394081800205c40b4838f022501ce44788490502236c03988610106020446b8699000222fc042c2bb01220692040c62b02f205c42d282350b9207dc27f864f01020d4a041c08311ae1a641438861000220540cf81c1144a21e417c81cd003a07a2039c8db10c2000445f80730576149c283407390c2236c31e8695000222fc30581cd0a9219943df82870e9a20540cf842107ca0cc40e1400982f20574009844f0011004e0a7817902ba00c403a862b05aa0674039844f05f2013c13b88a50026055c19481a90259020e2d282d1011620b42e440318c5616b4018404180020624113804103bd014e0a2813f00ca014a03cc0f10083008c0f6402d8816023c3c7400180021bd40164031834605da016c88f10920a1c000c001001600b40a780010b6a04c40b8828904f618e41a4815b1176141408480da805b0004005827b0002002c2da813102e200b431c83490512056c27f88bb0a0a028406581090a6e0594083864f061d00b600081310b6a05c40168031008214dc233404180062012018c0010b6a04c40b8815500e22902016c001026216d40058375008e05c401680c501ba0a2401880410246197c09488a502b5011e2ce869702d500c6472800b051200b442583d910f2002c1448549026216d41ba8031105d010602082890b6a04c40b8860507aa22ec19583dd1149010605a818d025100c62da813102e20e9411b87b8805b04c42da817102aa073452040019102228c000803111b6223c424802d02f205740f8862b02e205d40b385ab02fe073c0a78171089612fc008403b84a20742018c03108a6223c5188031111e01d446b8697102a21cc013814f07c205c44308233046221240bc803b02da05fc12c870104d6231c2f986c7046e094443c403b82ea00b622580fc804f07c444740019146198c0138001005a011c018816d004a21cc40a8a23047a01f43808371120a09cc0ca88490c560d4c0ab402f810a17c2016c027008e062429a4027800200c44478027005a2122013c027109100b60bc83ad0059009e0b88179088a0102000c873111e011c018800102da20543158171004e0aec51188e90f7e01e439b82f1118e235c168802f0b4a00ec1318081890e196a03cc02702da08f43158171109205e40bf83d7089a00ec46b869903ce18d443c863b09b900ee0b8802f0b4a07dc03c402783122122000c815008e08f4018899d02e2000415d884902f205d40658549016e098c013862b013e1eec31888d710f20be41b9402793061ffc3158047133a00940b883e102f203840ba80cb016e098c01d88d70106163c34c83b3034213fc296837b065a0d4c04080ef07ea094443c81e70c860adc0b781730f7e1f0c01386a90dd21dc421b86c0807711340fb400184aa000415e803a800321240d688d7102a05c40bc800100821eec226403180620052041c17902e205d40658537016e163a020c0cb0236041a018c1b311b600c4023804102da21cc11e80eb11ae020c492813510920b440b880af12a21684222810681d718f434986348107020c34a821e81070aec0b68873047a1c12020c031008e18f44ce8873102a020c40088e90f7e03ac46b8693008103ae40088e90f7e0aec095809d8a9219b2041c047133a00c4439823d102a1ffc15d863d004a05c41f0808311ae1a4c2ae8635136e21240b781730f721f143e1817901c205d4385877101960e0c05b858f0a5a14dc01381a104ca0ca40c3809d10f203ac12882c30a79061e4c183b304d610dc515408382e20b4422681868063236c0238255006206241484031808e21cc01888d70d2620544ce8083057a200447487bf136e15240e68848813b0b9404e4083808e095401dc291038605e408d844d020d00c602388db035a00ec0b686950ffe21cc0418925006221e2023c229008d07f631b8106800307f40004205865e0002101c27d000101e603c8000805f00bc00041fb83f60002100c851000107fe3fe8000835b06b4000419383260002013c027096d00e601c8000831b063400040cf819e00020c4c189000107de2de800083eb25cc00041f38b0a0002081c103000107c6100800083d313f400041df89ca00020eac2c10001073643f80008307060c00041c5947600020e1c4f9000106e64fb800082ff05fc00041b1897a00020d7c207000106ae50f8000834f0904000419d967a00020a7c14f0001066e3708000830f224c0004185804e1a7207bc0f7000105ee013817a800f001c00041798a3200020bbc919000105d61bc800082e312e4000416991e600020b3c85b00010576413800082af245c000415590fa00020a6c91b000104c628b8000825b1b24000412b91860002094c94f0001048e4778000823b057400040b38166000208dc9df0001045e248800082270a74000410d8f6a0002084c3ef0001041e4918000820b2f5400041019702000207ecb7b000103ee375800081f322cc00040f18daa0002077c7ef0001039e526800081c3273c00040dd8ae60002068c5710001032e2738000818b161c00040b78686000205ac347000102be27080008143138c000409989d2) (ReplayFast.packedGroup 6 0x172410085a3089a0e2c44b4037805e236c43088d700260aec43988150736288c0a5816d03fe1134011c1f7020e025200cc0010c86218415d88730f2a228c3ff8a23070605cc3f586690f721f0c4828771009a0912009c0d9052200bc003c0370031001620c8013000e218400283e1102a067c0118083004d008e00083b30a221a5c2cc85b70ffe0f84011813901a617b451481510ed200fc4828935115e000430b80bd0089008e00081f304da118c046811307c6089c0c480cf004606aa009c007000a235c02d81f100e216ac0d9800110c221e411f82b90152235c20f83e106a210cc40a889d016222644248709078a00bc3a8810500d900160d9800111b6001c02983b10a92166446f88610c7a1a5428883b300ba1e2446385b707c20d442198815033e001451280d910f2014413c82f3002618cc1f181af00d5014602880d905222114113818901560192029c00711b6218402986950576107c0d98a371029014e0d988d70116001c20f88db0d2a21841f08815033e28dc0028a25055a21e400c805100c60a42026c3b50fe501160c783ec803317c411a8044800f22040d988490002006402688610ffe228c40a88bf10e6109404f8139000e166434b8789076614442ed8053046601542ea85d700ea268c2e188410abe153c10b81db115622c412c40758002185c3cc87a5120e24d435c84f30cf609a44994055800214441d986970b3208f409c809f084a185c2618305146a1c043848707017a00fc49a87710e86297c47089a31082282a029c0010f12231c34b8227031221ac50486d7019e1da443c83f10989001e000842506a217c4029802f00b608d4225845d058a001c2e8887907e20efc17280610e1a279c24780b91225013602680199092006445f4045831217c4017807480330a1c4308019008a000434b8599133a236c439863d0766144402e80d900a901762ae82bb15d9015645187ff0d2e01740c4822700120c7403280ad00aa03da004c18901ae002407f89d08033218400c804591b6205404f8044803300bc2f88861003200dc46d86950576117c2268705112e05b40ff4037800208d406c808b022e06240f680b503ca015401b8033036901fe22087d900020df407a4071829e0b54339844f01f1014e0c985f0800f016c22e80af0896001a023c8810a7d011609387c50e16188c439402185060f64417883f034a1f7410d883c803f201c503883c80372e4c00040118f8e242a005c6b106460112004c2c300a5001e2fa85fb0c06023408a40018012002c000800900221bd42da8131000605c4144827b050618e40dc81f102ba0f6420880fb000e032400d88a5008e069c11d861300e20ae4409825d0e121d441f28331025206440af832b04a6058c010801f058a1104150806506320c5c03f407180220024098815d000203ec13d8289000e113c45240118012002c0048283001209ec00480110512011c425800902620004144814d131e01c41ec82bd100e020617783d8802300443ef800880230024008800b05060022008c0090002002c0388011051206e2038c28b00110046004800b05120044023884b00160f642ce8084808f000441e40118012002c008828907b2020404380090b6a04c431c800108620a240038403082a20c42ce8a25014e0692008c009008e0044040809300e2212a049c00900160f6450386788023002400582890102201c004800b0512011c425800900160f64053863d144a21e4008818d02522ecc0aa401181b2002400880c5071e0712038c07100110206004800b000224b2008c009026205c40088251049e0ca419580b6802300242da81710102024c1ee80108103002409881710102197432f8183114a0ca405bc1fb1175020600485b5024a25c2039c14f010219ca013c2d5004d01061d0813c80132204004403181ca1902009c24d05e60b0c29c40098012010400980b7111d004e00480410026223c01888488083223c51888db036621cc430823d000222fc3058009002601cc46b88150846010415e8801001e1f8447483310bce1efc33685490aba077c424404190c200040cf8013001222fc305807311ae00a443c80410aba18c2020c01300820a42014c029052102de0a7844701fa23aa009c0090026115c0008171109205e40898081888e03f2009c84900260204424408f817200aa040c08f11b60204349863d111e236c143887310c2000445f860b102a02dc2ae82bb0cce24341cd40b783d20732047c8db01021a4c31e886110e6000445f8009101e1122040c009111e235c0bc8235007200040b88135022500c6315814f000205c40bc803102ba050c040811301a2111c4114081829e0b1417c8221063901e615c85e080e70b440394075811601e2039c07302e216940cd827e80e718ac0b885a507210106004802900620504113818901b22114020828f018a037402a81e30892074a004c0091091009e0ce826c80130024009c281111d0026424888f002601cc4308001117e22f4439823d0012107c08182b9015201d407e802710f2218415c8001117e02a411e87ff0c4a02c451c886d0e0200742f3870f02420b7c147867d00ce037a009c073000222fc43088bd10e608f4004841f02060ae4054807501fa009c315817107ba05fc096833107ca1d4c38585e0801301cc013800902f201cc013817101ce))) (q (q (ReplayFast.packedGroup 6 0x5e000841d069e190c15980170f7219b2006c45b11b60ea4061400b9102218400288d705ea267446d8815000e228c439800b0576006c04f88010e121d4401188bf063611cc00785d90d360ccc00687d30aa61c9a011c00110c2001417a899d11b620043808905000e1ffc1a88223118e107401382351091006e430800511ae0bd446d800b057621cc11e8815000e009445187ff005221e400d88bf0636091c1cd87010e1224143698ac3006607e4079401b8002001c014887910c2001446b82f511b6002c15d8873133a20541a8822300fa231c1a7841d0036011c121870905c60b8400ec6d30055006e424802f102a01f446b82f511b6218445187ff0146025c00b87010f720d143f5816d02de1f5408683ff0d36008c47384350acd005e0008025120a1d540ac8ac307f60ff40cb83cd07820ffc3b3400b800a235c003800b0521001e0d9888100022054430800506a221cc00388db05ea07c422d823100e6235c1628879002e114c45e401780020b9432485110b320ae411e802511461ffc19a818104861c0438488e9118e02e405e80bb024224d439a84b316f206f434180e308d60f0c3bd84070ec20ebc20883370d45001e148879510c221cc40a88a3000a001c0a4801312de04d42538200800f1e54439881510c2228c00280070d26004c10f819f0022006c43c8051089207a2009c0010d26166440080130a521c02003c0010f2a18f4331886110e608f440a88a30ffe25bc0038801013e0af4380870911d2241436987510f7e00dc4638017117e0c6c00789650bb204cc004833106760ccc08b82710aa60bac4d84017800225bc11a8005005e00e44398351002e109c00e887902c211e445a80b9145a101c097847d062607dc5eb8896806f00043aa809f004a0d3c060841d0302042c0ac83fb02660024175803d032e0f3c23b401d800a007403283bd026a080200ec001000a109c11a803906a204d4222836f0402225c24f865d0a82250420387210555005e4b78235005e06240458117023a25441de8016800f25bc11a87950c7a2184439823d102a009445187ff000a001c15d821f117e067c18d839b0e021c24383890502421d4437d85d9006e21e41728479003a2b0c14b81bd0176039402086a10dba012403781730ace077201bc00107361c243698701120a08f426c82df00ca1914373867d00ce2df405e81c680371e54430873905761f14385853e8023004400d4013800218f440082bd0e0223a448289350f7e2a6c08c80128067000416f828f06d209bc03381c716f900a600280288063088c24080f308d217f44ba402785761e5433180c1013606045018161052601a2005c08b005e04740ea8189077a0a3c00584850cb217ec0504017800202d40ff8033041e14aa009cb490c7e0ddc3bd4009826e2b1a003c11d077a00bc14380c301b20bec00340058832000400983b30a22218445187ff0b6e00141a88815130600240a781f1004e08c415c8139115e08f400b88790032231c316801d0baa22f41e980310e2a1c7c3d1870904b205cc0b7836901aa195c2c985bf042e075c1228a490c8100c631681390da61dc449980b913fe103a00ec00110c222bc11e881511461ffc0238305146a1c0405d803f007a241412282710d4609a40b788a88033000411e8a66802f053c16282f90b5601fc07e40099102004c46d869910c2260c40a83b3002e0024148401780ee1dac4bd4009800221cc00988db0d3221844ce8983102a144445187ff000a002400e8583118e18b400b8879056e243400c401d91b6218415d8699133a205445187ff0f861c2412f863f008e0e0c2528838802f000416181d90526236c34c8815140e157415d899d13060ecc288802511461ffc3b885830bb606c401d8791002e1f6c3358a1509262824026816f0f720854088890500850026000887313062054009851111461ffc00283510312089c06c800910f200c42c18301003900c646d864310c20acc439823d0d32267440a802511461ffc38a871f0f861c24561825f0c7e2d24023838304b61cfc1ff86dd02a600c200ec8db0c8621841598873047a1a644ce8983102a0ecc01288a30ffe1dc400e870111d2241409087bf1586239c12f863f169215240f281b7093a0a5409d8274803b000443088db0d3220541598091130621cc3ff88a30a22160c2ed88c70ee21b4c321823d133a0094023838304b6028c06681850316065c25a815314061c3c38d89090dca0a545a483d08013000406c8815000a0d4417c81d9003a00240f480ed0fb2113421e8439086602240e0401d81b22a14113818903da015c02c820506520262009c8810932004c46b814f000a016c3398849005e08d410085c9062a0e2c2d1886b112e00740e040138366220400088d710c220544c1800511b61e54451835110e608f400982bd013e04e44008949060a28d43808709118e02e401e89050ee218b44248369005e08d400e81f70b9208042d183ab112e12541c4846b0202103a009c8490002236c430800511ae004c15d8873047a20544c1879511461ffc01780e910f2190c01b87010e1223a436987510f7e027402288bf0866067c12381e100a6203458580a50bb22adc3168553078a17ac186861e80a7000443082bb10e6260c40a8351117e10cc0cf824716160f9431683c506be2a442054045846a) (ReplayFast.packedGroup 5 0x1834003827b05160a240058511004a201c3ee882f106a1094006883d001220fc1a780c116b6160c05f86d10332051c38a870900be1b143778797047205ea006c001084a002c1d980050b3a001c5e083d90006029c512883103b2013c20a820b08d61154249860304061daa004c001000a001c5e0835108522c1c1e983f3090e00b40fe80b2800f00141458a81000a09ec000801b000a0f6400780070022004c22d8231001a20f441787dd106a108c03c823d0e021c24383890502421b4c004801d10620b94138804b02e600f4357401d88ae0b140ce84d08037001c008845300270b6c00240118002003c0058511000a001c1ec863d0c1a1a4c15d855d0e72095c3dc87c5042624d438589cb05be00444008a8e8023000426c8831054e2a3a007ca81000a0a240f8884b00161a4c00283d9001e004400381f1118211cc44a80130f5d00465408005051207c4425800b0d2600141ec800704f60364144800f105e20f40538011106211642248a9d01ba00d417481c906fe07d402c81ea801f2a040028007043e0a2413d81f100160f64425860d105e20d4009400d85120012003c0050cf200340058007000a0f6400780831259003e000800507b21a5c1d98511001e0b6c002814f05aa06745ff844f0919003e00085990c7a183402e400d800a19e4002800b000e09ec006800503e20b6a006c00507b207c4460800d0512000431e842507661a5c2cc8025105e1f7441a883d014e0ec44a6854d08ea11bc393800f11562a9c4da819909e9003e09d803f02a1002e1b58004800f0004002800306a2001c005896e801b000431e86190ab61f043a18ae480170a2416c40078c4e0f4c214806c800b06cc4408001102a00140038861114621cc11e800d013e006c45f800b11b6053c0f8807905721c04384896d120a231c079836902e61a9a005c001102a006c45f8423001a2184439823d0016001400388a30ffe0d4415e800f0bc61f8419d81c1101a1c3c3c386cd07920da431687ab06b200c200dc00110c2205400688730016144400387ff000a0d44111807d118e10745ad801b00f60ae404f8795095215740be401b80020d4411188c7083a0d3c03e802503e201ec4ce8801002f12a438082df0eaa192c16b83fc801b00044308873047a002c2db8815000a001c01288a30ffe0d4422d802911b621e4159800d117e067c211839b12da1c0438488c7120a1b4c240862d158600cc07986510bfa18dc2d7840f03de023a006c001000a116c46d8861000e00a443c82b3133a21cc11e800b0a22205445187ff06a2088c03e88c7083a2d6c4248199001a157400b804704862d04384810f0039)) (q (ReplayFast.packedGroup 4 0x2c144800d00120a2c001884b03e20ae4540883f105e25b4229883c8007001400382890516000c006896f00160f64000860d004a20fc4178807069e107440080c1002d0036000800500120a2c00383510856120433884070bfa0f6c0798303018d0026002827b00120034005800505120f64425883f105e07c415c81bf0272027c00c40098002002c00283d905160024409800d05120dac403884b0fba20d4417883d027210940f8823d00f20ae4384880d147224843a883c907ca0d644f5400d800a09ec002828b001a00141ec800b057a16743068289004a000c008896e801b001413d800505160f6400582bd0512002440380811079002e0028289001a002c22d800f0516006c009884a803709ec002401387b20aec00083d9100e20fc417896d043e20f2007c00100160524002800700060d44145842b090219c413d83a3080e0f6c03080c68017002c00282891096053c16a819d17fe113c54e400b800a09ec00780050b3a0f64006828900160a2c15d860d004a00460008511100e1f744178835107e1094236400f800a09ec002828b0b3a003414483d90012007a006c011000a0a2c13d80d9001a0524007828900410046006821e801f0004002800700060d4421584810ce20e8c20383db045a047a006c1f103760004002859d07b2) (ReplayFast.packedGroup 0 0xa81cb000a09ec000800507b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h36 h60 h92 h100 h110 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3934 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1149 7),Z2198,(R u121 Z2942 121)⟩,⟨⟨Z387,(R Z4069 u32 32),Z387,Z387⟩,(R u92 Z1431 92),Z2414,Z3236⟩,⟨(R u110 Z682 110),Z1588,Z2642,Z3563⟩,⟨Z895,Z1905,Z2795,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1213,Z2236,(R u57 Z3015 57)⟩,⟨⟨Z453,Z4096,Z453,Z453⟩,Z1494,(R u110 Z2465 110),Z3321⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2684,Z3610⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),Z2833,Z3830⟩⟩,⟨⟨⟨Z179,(R Z3992 u20 20),Z179,Z179⟩,(R u57 Z1244 57),(R u110 (R u101 Z2311 101) 110),(R u57 Z3111 57)⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,Z1528,(R u121 Z2529 121),Z3385⟩,⟨Z788,Z1732,(R u101 Z2742 101),Z3675⟩,⟨(R Z1044 u5 5),(R Z2059 u100 100),Z2883,Z3877⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4031 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1313,(R u110 Z2374 110),Z3155⟩,⟨Z605,Z1564,(R Z2588 u122 122),Z3454⟩,⟨(R u65 Z847 65),(R u36 Z1839 36),Z2770,Z3753⟩,⟨Z1121,Z2117,(R u57 Z2921 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1169 71),Z2219,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z415 65),(R Z4073 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1438 92),Z2424,(R Z3259 u128 128)⟩,⟨Z699,Z1592,Z2646,Z3569⟩,⟨Z903,(R u101 Z1932 101),Z2799,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2252,(R u121 Z3029 121)⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1498,(R Z2486 u128 128),Z3327⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),(R Z2696 u100 100),Z3644⟩,⟨(R u92 Z998 92),(R u101 (R u71 Z2000 71) 101),Z2843,Z3835⟩⟩,⟨⟨⟨Z259,(R (R Z3996 u20 20) u60 60),Z259,Z259⟩,(R u57 Z1251 57),(R u110 Z2359 110),(R u57 Z3118 57)⟩,⟨⟨Z545,(R Z4150 u60 60),Z545,Z545⟩,Z1535,Z2544,Z3401⟩,⟨Z800,(R Z1760 u100 100),Z2753,Z3707⟩,⟨Z1058,(R u57 Z2070 57),(R Z2907 u128 128),Z3881⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4037,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1358,(R u110 Z2380 110),(R Z3181 u46 46)⟩,⟨Z628,Z1569,(R Z2592 u122 122),Z3477⟩,⟨(R u65 Z856 65),(R u37 Z1875 37),Z2776,Z3758⟩,⟨Z1126,Z2141,(R u57 Z2925 57),(R Z3910 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),Z2223,(R u57 Z2955 57)⟩,⟨⟨Z436,(R Z4077 u32 32),Z436,Z436⟩,(R u92 Z1444 92),Z2435,Z3263⟩,⟨(R u7 Z714 7),Z1604,(R u36 Z2653 36),Z3575⟩,⟨Z911,(R u101 Z1937 101),Z2804,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3983 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1224,(R Z2271 u100 100),(R u121 Z3039 121)⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,Z1506,(R u57 Z2497 57),Z3335⟩,⟨Z758,Z1712,(R u37 Z2710 37),Z3654⟩,⟨(R u92 Z1014 92),Z2025,Z2856,Z3854⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u110 Z2366 110),(R u121 Z3136 121)⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1540,Z2560,Z3436⟩,⟨(R u1 Z814 1),Z1791,Z2758,Z3713⟩,⟨(R Z1072 u69 69),Z2086,(R Z2911 u128 128),Z3886⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4046,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1364 u28 28),Z2388,(R u110 Z3192 110)⟩,⟨Z644,(R Z1577 u32 32),Z2615,Z3500⟩,⟨Z873,(R u101 Z1891 101),Z2784,Z3762⟩,⟨(R u7 Z1135 7),(R u110 Z2154 110),(R u57 Z2929 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3960 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1203 u20 20) u32 32),(R u36 Z2228 36),(R u57 Z3011 57)⟩,⟨⟨Z444,Z4088,Z444,Z444⟩,Z1472,(R Z2459 u46 46),Z3278⟩,⟨(R u7 Z723 7),(R u92 Z1638 92),Z2677,Z3589⟩,⟨Z935,(R u101 Z1941 101),Z2811,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3988 u20 20),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1228,(R u37 Z2291 37),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,Z1517,(R u121 Z2516 121),Z3339⟩,⟨Z771,(R u36 Z1726 36),(R u101 Z2732 101),Z3665⟩,⟨Z1024,Z2051,Z2862,Z3873⟩⟩,⟨⟨⟨Z290,Z4021,Z290,Z290⟩,(R Z1309 u28 28),(R u110 Z2370 110),(R u121 Z3143 121)⟩,⟨⟨(R Z572 u28 28),Z4163,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1544,Z2565,Z3445⟩,⟨Z833,(R u36 Z1822 36),Z2766,Z3719⟩,⟨Z1083,(R u121 Z2102 121),(R u57 Z2917 57),Z3896⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4062 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1425 92),Z2406,Z3232⟩,⟨(R Z675 u46 46),Z1583,Z2623,Z3524⟩,⟨Z884,(R u101 Z1898 101),Z2791,Z3775⟩,⟨(R u7 Z1143 7),Z2193,(R u121 Z2938 121),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z389 1),(R Z4070 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1433 92),Z2415,Z3237⟩,⟨(R u110 Z685 110),Z1589,Z2643,Z3564⟩,⟨Z897,(R u37 Z1911 37),Z2796,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1215,(R u36 Z2238 36),(R u121 Z3026 121)⟩,⟨⟨Z454,(R Z4097 u60 60),Z454,Z454⟩,Z1495,Z2466,Z3322⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),Z2686,Z3612⟩,⟨Z950,(R u101 (R u71 Z1988 71) 101),Z2834,Z3831⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3993 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 Z1245 57),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,Z1529,(R u121 Z2532 121),Z3386⟩,⟨Z794,Z1755,(R u101 Z2745 101),Z3701⟩,⟨(R Z1046 u5 5),(R Z2060 u100 100),Z2884,Z3878⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4034,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1314 u28 28),(R u110 Z2375 110),Z3158⟩,⟨Z609,Z1565,(R Z2589 u122 122),Z3456⟩,⟨(R u65 Z849 65),(R u36 Z1840 36),Z2771,Z3754⟩,⟨Z1123,(R Z2138 u46 46),(R u57 Z2922 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3945 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1171 71),Z2220,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z421 65),(R Z4074 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 Z1439 92),Z2427,(R Z3260 u128 128)⟩,⟨Z705,Z1594,Z2647,Z3570⟩,⟨Z906,(R u110 (R u101 Z1933 101) 110),Z2800,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3980 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1221,Z2255,(R u121 Z3036 121)⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,Z1499,Z2488,Z3328⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),(R Z2698 u100 100),Z3645⟩,⟨(R u92 Z1001 92),Z2011,Z2845,Z3837⟩⟩,⟨⟨⟨Z261,(R Z3997 u20 20),Z261,Z261⟩,(R u57 Z1253 57),(R u110 Z2361 110),(R u57 Z3123 57)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1536,Z2548,Z3432⟩,⟨Z804,(R Z1761 u100 100),Z2754,Z3708⟩,⟨Z1060,(R u57 Z2074 57),Z2908,Z3882⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4040,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1359,Z2382,(R Z3182 u46 46)⟩,⟨Z631,Z1571,(R Z2593 u122 122),Z3488⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),Z2780,Z3759⟩,⟨Z1127,(R Z2142 u46 46),(R u57 Z2926 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2224,(R u57 Z2956 57)⟩,⟨⟨Z440,(R Z4078 u32 32),Z440,Z440⟩,Z1447,(R Z2456 u46 46),Z3266⟩,⟨(R u7 Z716 7),Z1605,(R u36 Z2659 36),Z3577⟩,⟨Z914,(R u101 Z1938 101),Z2806,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3984 u20 20) u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1225,(R Z2275 u100 100),(R u121 Z3041 121)⟩,⟨⟨Z487,Z4125,Z487,Z487⟩,Z1507,(R u57 Z2499 57),Z3336⟩,⟨Z759,(R u36 Z1723 36),(R u37 Z2716 37),Z3656⟩,⟨(R u92 Z1016 92),(R u36 Z2028 36),Z2857,Z3861⟩⟩,⟨⟨⟨Z285,(R Z4014 u60 60),Z285,Z285⟩,Z1282,(R u110 Z2367 110),(R u121 Z3137 121)⟩,⟨⟨(R Z569 u28 28),(R Z4159 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1541,Z2562,Z3437⟩,⟨(R u1 Z817 1),(R Z1813 u100 100),Z2762,Z3715⟩,⟨(R Z1075 u69 69),(R u121 Z2093 121),(R u57 Z2914 57),Z3888⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4047 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1365 u28 28),Z2389,(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z647 u69 69),Z1580,Z2616,Z3501⟩,⟨Z881,(R u101 Z1892 101),Z2786,Z3763⟩,⟨(R u7 Z1137 7),(R Z2167 u122 122),(R u121 Z2935 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1209,Z2230,(R u57 Z3012 57)⟩,⟨⟨Z450,Z4090,Z450,Z450⟩,Z1473,Z2460,(R (R Z3289 u32 32) u60 60)⟩,⟨(R u7 Z725 7),(R u92 Z1643 92),Z2678,Z3591⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1962 7) 37),Z2813,Z3827⟩⟩,⟨⟨⟨Z141,(R Z3989 u20 20),Z141,Z141⟩,Z1235,(R u110 (R u101 Z2304 101) 110),Z3105⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,Z1518,(R u121 Z2519 121),Z3373⟩,⟨Z776,(R u36 Z1727 36),(R u101 Z2734 101),Z3666⟩,⟨Z1025,Z2053,Z2880,Z3874⟩⟩,⟨⟨⟨Z293,Z4024,Z293,Z293⟩,(R Z1310 u28 28),(R u110 Z2371 110),(R u121 Z3144 121)⟩,⟨⟨Z594,(R Z4165 u60 60),Z594,Z594⟩,Z1546,Z2566,Z3446⟩,⟨(R u65 Z840 65),(R u36 Z1828 36),Z2767,Z3721⟩,⟨Z1089,(R u121 Z2106 121),(R u57 Z2918 57),Z3898⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4065 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1427 92),Z2408,Z3233⟩,⟨(R Z677 u46 46),Z1584,Z2626,Z3531⟩,⟨(R Z887 u20 20),(R u101 Z1899 101),Z2792,Z3776⟩,⟨(R u7 Z1145 7),Z2194,(R u121 Z2939 121),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1165 71),Z2217,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z398 1),(R Z4071 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1435 92),Z2418,Z3257⟩,⟨(R u110 Z687 110),Z1590,Z2644,Z3566⟩,⟨Z899,(R u37 Z1915 37),Z2797,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3977 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1217,(R u36 Z2241 36),(R u121 Z3027 121)⟩,⟨⟨Z455,(R Z4098 u60 60),Z455,Z455⟩,Z1496,(R u110 Z2472 110),Z3324⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2688,Z3613⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),Z2837,Z3832⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3994 u20 20),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u57 Z1248 57),(R u110 Z2356 110),(R u57 Z3116 57)⟩,⟨⟨Z532,Z4143,Z532,Z532⟩,Z1530,Z2537,Z3388⟩,⟨Z798,Z1757,(R u101 Z2746 101),Z3703⟩,⟨Z1051,Z2064,Z2885,Z3879⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4035 u32 32),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1339 u122 122),(R u110 Z2376 110),(R Z3179 u46 46)⟩,⟨(R Z621 u5 5),Z1566,Z2590,Z3467⟩,⟨(R u65 Z851 65),(R u36 Z1843 36),Z2772,Z3756⟩,⟨Z1124,(R Z2139 u46 46),(R u57 Z2923 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1172 71),Z2221,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z424 65),(R Z4075 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1440 92),Z2430,(R Z3261 u128 128)⟩,⟨(R u7 Z710 7),Z1595,Z2648,Z3572⟩,⟨Z909,(R u101 Z1934 101),Z2802,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3981 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,Z2261,(R u121 Z3037 121)⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,Z1500,(R u57 Z2490 57),Z3333⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1703 65) 101),Z2700,Z3651⟩,⟨(R u92 Z1007 92),(R u36 Z2022 36),Z2850,Z3840⟩⟩,⟨⟨⟨Z264,(R Z3998 u20 20),Z264,Z264⟩,(R u121 Z1274 121),(R u110 Z2362 110),(R u57 Z3124 57)⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,Z1538,Z2551,Z3433⟩,⟨Z806,Z1765,Z2755,Z3710⟩,⟨Z1067,(R u57 Z2076 57),(R Z2909 u128 128),Z3883⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4041,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1362 u28 28),Z2383,(R Z3183 u46 46)⟩,⟨Z635,Z1572,Z2594,Z3489⟩,⟨Z864,(R u101 Z1889 101),Z2781,Z3760⟩,⟨Z1128,(R Z2143 u46 46),(R u57 Z2927 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3957 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1186,(R u36 Z2225 36),Z2999⟩,⟨⟨Z441,Z4085,Z441,Z441⟩,Z1469,(R Z2457 u46 46),Z3267⟩,⟨(R u7 Z720 7),(R u92 Z1633 92),Z2674,Z3578⟩,⟨Z917,(R u110 (R u101 Z1939 101) 110),Z2807,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3985 u20 20),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1226,Z2276,(R u92 Z3088 92)⟩,⟨⟨Z489,(R Z4126 u60 60),Z489,Z489⟩,Z1508,(R u57 Z2503 57),Z3337⟩,⟨Z765,(R u36 Z1724 36),Z2722,Z3658⟩,⟨Z1019,(R u36 Z2029 36),Z2858,Z3866⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,Z1288,(R u110 Z2368 110),(R u121 Z3138 121)⟩,⟨⟨(R Z570 u28 28),Z4160,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1542,Z2563,Z3439⟩,⟨(R u1 Z823 1),(R Z1814 u100 100),Z2764,Z3716⟩,⟨Z1076,(R u121 Z2096 121),(R u57 Z2915 57),Z3889⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4048,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1366 u28 28),Z2392,Z3211⟩,⟨Z652,Z1581,Z2618,Z3505⟩,⟨Z882,(R u101 Z1895 101),Z2788,Z3764⟩,⟨(R u7 Z1139 7),Z2170,(R u121 Z2936 121),Z3924⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3965 u32 32),Z61,Z61⟩,Z1210,(R u36 Z2232 36),(R u57 Z3013 57)⟩,⟨⟨Z451,Z4094,Z451,Z451⟩,Z1487,(R Z2461 u46 46),Z3317⟩,⟨Z728,(R Z1656 u128 128),Z2680,Z3593⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1971 7) 37),Z2815,Z3828⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3990 u20 20),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u57 Z1239 57),(R u110 (R u101 Z2307 101) 110),(R u57 Z3106 57)⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,Z1519,(R u121 Z2523 121),Z3382⟩,⟨(R Z782 u32 32),(R u36 Z1728 36),(R u101 Z2736 101),Z3668⟩,⟨Z1028,Z2057,Z2881,Z3875⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4025,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1311 u28 28),(R u110 Z2372 110),(R u121 Z3149 121)⟩,⟨⟨Z599,(R Z4166 u60 60),Z599,Z599⟩,Z1551,Z2567,Z3449⟩,⟨(R u65 Z843 65),(R u36 Z1831 36),Z2768,Z3722⟩,⟨Z1102,(R u121 Z2109 121),(R u57 Z2919 57),(R Z3899 u20 20)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z4066 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1428 92),Z2409,Z3234⟩,⟨(R Z678 u46 46),Z1585,Z2639,Z3545⟩,⟨Z891,(R u101 Z1901 101),Z2793,Z3778⟩,⟨(R u7 Z1146 7),Z2195,(R u121 Z2940 121),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3940 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z410,(R Z4072 u32 32),Z410,Z410⟩,(R u92 Z1437 92),Z2420,(R Z3258 u128 128)⟩,⟨(R u110 Z696 110),Z1591,Z2645,Z3568⟩,⟨Z902,(R Z1931 u46 46),Z2798,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1219,Z2250,(R u121 Z3028 121)⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,Z1497,(R u110 Z2476 110),Z3325⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2691,Z3620⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),Z2841,Z3833⟩⟩,⟨⟨⟨Z247,(R Z3995 u20 20),Z247,Z247⟩,(R u57 Z1250 57),(R u110 Z2358 110),(R u57 Z3117 57)⟩,⟨⟨Z540,(R Z4144 u60 60),Z540,Z540⟩,Z1534,Z2541,Z3390⟩,⟨Z799,Z1758,Z2748,Z3706⟩,⟨Z1054,(R u57 Z2067 57),(R Z2906 u128 128),Z3880⟩⟩,⟨⟨⟨Z334,Z4036,Z334,Z334⟩,Z1341,(R u110 Z2377 110),Z3180⟩,⟨(R Z623 u5 5),Z1568,(R Z2591 u122 122),Z3469⟩,⟨(R u65 Z853 65),(R u36 Z1844 36),Z2773,Z3757⟩,⟨Z1125,(R Z2140 u46 46),(R u57 Z2924 57),(R Z3909 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1174 71),Z2222,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4076 u32 32) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 Z1441 92),Z2432,(R Z3262 u128 128)⟩,⟨(R u7 Z713 7),Z1600,(R u36 Z2650 36),Z3574⟩,⟨Z910,(R u110 (R u101 Z1936 101) 110),Z2803,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3982 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1223,Z2265,(R u121 Z3038 121)⟩,⟨⟨Z484,Z4117,Z484,Z484⟩,Z1505,(R u57 Z2493 57),Z3334⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3653⟩,⟨(R u92 Z1011 92),(R u36 Z2023 36),Z2855,Z3841⟩⟩,⟨⟨⟨Z267,(R Z4002 u32 32),Z267,Z267⟩,(R u121 Z1279 121),(R u110 Z2365 110),(R u121 Z3132 121)⟩,⟨⟨Z548,(R Z4155 u60 60),Z548,Z548⟩,Z1539,Z2557,Z3434⟩,⟨Z811,(R u36 Z1773 36),Z2757,Z3712⟩,⟨(R Z1070 u69 69),(R u57 Z2080 57),(R Z2910 u128 128),Z3885⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1363 u28 28),Z2385,(R Z3184 u46 46)⟩,⟨Z637,(R Z1574 u32 32),Z2601,Z3495⟩,⟨Z869,(R u101 Z1890 101),Z2783,Z3761⟩,⟨Z1129,Z2145,(R u57 Z2928 57),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,Z1198,Z2227,(R u57 Z3010 57)⟩,⟨⟨Z443,Z4086,Z443,Z443⟩,Z1470,(R Z2458 u46 46),Z3272⟩,⟨(R u7 Z722 7),(R u92 Z1637 92),Z2675,Z3579⟩,⟨Z932,(R u110 (R u101 Z1940 101) 110),Z2808,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3986 u20 20),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1227,(R u37 Z2287 37),(R u92 Z3098 92)⟩,⟨⟨Z492,(R Z4127 u60 60),Z492,Z492⟩,Z1509,Z2511,Z3338⟩,⟨Z769,(R u36 Z1725 36),(R u101 Z2729 101),Z3663⟩,⟨Z1023,Z2031,Z2859,Z3868⟩⟩,⟨⟨⟨Z289,(R Z4019 u32 32),Z289,Z289⟩,Z1293,(R u110 Z2369 110),(R u121 Z3142 121)⟩,⟨⟨(R Z571 u28 28),(R Z4162 u60 60),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1543,Z2564,Z3441⟩,⟨(R u1 Z827 1),Z1817,Z2765,Z3718⟩,⟨Z1077,(R u121 Z2100 121),(R u57 Z2916 57),Z3895⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4050 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1373 92),Z2404,Z3221⟩,⟨Z673,Z1582,Z2620,Z3521⟩,⟨Z883,(R u101 Z1896 101),Z2790,Z3774⟩,⟨(R u7 Z1141 7),Z2191,(R u121 Z2937 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1212,(R u36 Z2234 36),(R u57 Z3014 57)⟩,⟨⟨Z452,Z4095,Z452,Z452⟩,Z1488,(R u110 Z2463 110),Z3319⟩,⟨(R u71 Z736 71),Z1659,Z2682,Z3595⟩,⟨Z944,(R u37 (R u7 Z1973 7) 37),Z2817,Z3829⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3991 u20 20),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u57 Z1242 57),(R u110 (R u101 Z2310 101) 110),(R u57 Z3110 57)⟩,⟨⟨Z500,(R Z4137 u60 60),Z500,Z500⟩,Z1520,(R u121 Z2525 121),Z3384⟩,⟨Z787,Z1729,(R u101 Z2738 101),Z3670⟩,⟨Z1032,(R Z2058 u100 100),Z2882,Z3876⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1312 u28 28),(R u110 Z2373 110),(R u121 Z3150 121)⟩,⟨⟨Z602,Z4167,Z602,Z602⟩,Z1553,Z2580,Z3451⟩,⟨(R u65 Z845 65),(R u36 Z1834 36),Z2769,Z3724⟩,⟨Z1105,Z2112,(R u57 Z2920 57),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z386,(R Z4068 u32 32),Z386,Z386⟩,(R u92 Z1429 92),Z2411,Z3235⟩,⟨Z680,Z1586,Z2641,Z3546⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z2794,Z3780⟩,⟨(R u7 Z1148 7),Z2197,(R u121 Z2941 121),(R Z3933 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
