import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (lf 57727112241189) (lf 8043744303020015894674) (lf 130307497500845)) (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532083) (lf 104576584825608357357961242) (lf 2023639)) (node (node (lf 5972877333) (lf 117660227125306) (lf 5972877333) (lf 5972877333)) (lf 4228341807) (lf 140202833862815) (lf 3285391)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 876621) (lf 1892455) (lf 3359035))) (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 121510330785989) (lf 140203773485287)) (node (node (lf 10035389081661512712200) (lf 10469531676) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 3422871575) (lf 68725987057749) (lf 8523833451)) (node (node (lf 10404369013426501148690) (lf 16912449600) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187619047702560) (lf 123710025212121) (lf 3260687)) (node (node (lf 87046201075363972919820304) (lf 139654889193596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5436448837) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 130303739125901) (lf 103367511405016791359471638) (lf 958547)) (node (node (lf 10403111059) (lf 1597480) (lf 10403111059) (lf 10403111059)) (lf 855787295844155546) (lf 123709890928845) (lf 140754468831452)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042054213) (lf 7181492323) (lf 3277083)) (node (lf 11476967587) (lf 1695823) (lf 7315742763) (lf 3211601))) (node (node (node (lf 9664798854) (lf 11543085063) (lf 9664798854) (lf 9664798854)) (lf 16040468655) (lf 6510288983) (lf 1859795)) (node (node (lf 14295474325) (lf 11543371820) (lf 14295474325) (lf 14295474325)) (lf 12685107357) (lf 1826911) (lf 1153061708850118878)) (node (node (lf 8117414157133615890572) (lf 14362001487) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 98531217785703672605851654) (lf 107598382910851810972958756) (lf 3506473)) (node (lf 15369281699) (lf 6510223377) (lf 68726792478765) (lf 3277149)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 10920940888539839889416) (lf 51133264076821) (lf 1067481769849749676)) (node (node (lf 1695889) (lf 15301640199) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 14967070931) (lf 2105591)) (node (node (lf 5972959241) (lf 138550948364346) (lf 5972959241) (lf 5972959241)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3416479)) (node (node (lf 2214846493) (lf 126458199326806) (lf 2214846493) (lf 2214846493)) (lf 12175328519692063703106) (lf 108203214782563847118798886) (lf 3244349))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (lf 129205167055019) (lf 119311307415701) (lf 1144045712696787118)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 1396180759832051734) (lf 68725718556749) (lf 2072701)) (node (node (lf 120409073885339) (lf 1695811) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 141302345490593) (lf 3457297)) (node (lf 123156108132508) (lf 6241755205) (lf 57731273498665) (lf 3375433))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 122609976631495) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026781) (lf 123709890863261) (lf 1153060608667254972)) (node (node (lf 88521223397525) (lf 17047249022) (lf 88521223397525) (lf 88521223397525)) (lf 46734412128261) (lf 15772459235) (lf 3522845)) (node (lf 15235080355) (lf 909391) (lf 16040960235) (lf 3391829))) (node (node (node (lf 9887797112474236461060) (lf 524295) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 5973385289) (lf 8389566565)) (node (node (lf 2080563219) (lf 123156845821996) (lf 2080563219) (lf 2080563219)) (lf 139100906021021) (lf 53332690001951) (lf 1148553160883421374)) (node (node (lf 2080595991) (lf 15301640271) (lf 2080595991) (lf 2080595991)) (lf 8486466157489704943750) (lf 130307766132963) (lf 3326251)) (node (lf 1026915284114751620) (lf 1728595) (lf 8389501005) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 102762089264516544363790356) (lf 7449960551)) (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 12685041829) (lf 1810525) (lf 2105577)) (node (node (lf 1261056276323024904) (lf 589888) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 140200551866527) (lf 53332689952801) (lf 3522821)) (node (node (lf 2214830097) (lf 126458870415456) (lf 2214830097) (lf 2214830097)) (lf 1925325) (lf 128108608643271) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 972894631594852500) (lf 202317522370664)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 105180088500219139439820828) (lf 14020088513050675216444)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 811075) (lf 9445746397716005191840) (lf 3375385)) (node (lf 2617548835) (lf 14027432133) (lf 7047258185) (lf 3490121))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 9076798002144061571222) (lf 1007667)) (node (node (lf 1946329093) (lf 15435874344) (lf 1946329093) (lf 1946329093)) (lf 68723570860061) (lf 139103053717661) (lf 14093884496544902529118)) (node (node (lf 121508719730843) (lf 14362001480) (lf 121508719730843) (lf 121508719730843)) (lf 125908377247941) (lf 15772442787) (lf 3391779)) (node (lf 24741763391523) (lf 1958095) (lf 16040943787) (lf 3539285))) (node (node (node (lf 112711552966797) (lf 1597575) (lf 112711552966797) (lf 112711552966797)) (lf 11879694480) (lf 15101272279) (lf 8523800679)) (node (node (lf 5838725143) (lf 139649520484396) (lf 5838725143) (lf 5838725143)) (lf 139100905906333) (lf 105784551419033653416149022) (lf 17249050849)) (node (node (lf 10805829787) (lf 16912449615) (lf 10805829787) (lf 10805829787)) (lf 99135754527527676485877828) (lf 130307766132901) (lf 3457325)) (node (lf 3154452519) (lf 6107619411) (lf 68726792429613) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 10994736881380318601250) (lf 102762974726248130400518164) (lf 7449927727)) (node (node (lf 1140957193) (lf 10469310492) (lf 1140957193) (lf 1140957193)) (lf 1351829) (lf 68725718605909) (lf 8523849851)) (node (node (lf 32437539397651) (lf 14362001472) (lf 32437539397651) (lf 32437539397651)) (lf 139650795946142) (lf 12986944728738600517664) (lf 3326221)) (node (node (lf 4362346513) (lf 138553766936676) (lf 4362346513) (lf 4362346513)) (lf 1925315) (lf 9076870068535266394278) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 11068532865973856010252) (lf 52232641470535) (lf 202317388120144)) (node (node (lf 10134659219) (lf 11543085096) (lf 10134659219) (lf 10134659219)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (lf 1859779) (lf 1859683) (lf 3490073)) (node (lf 6644097059) (lf 13758931085) (lf 15638257893) (lf 3244363))) (node (node (node (lf 2751602697) (lf 10469212167) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 1777753) (lf 111830139851395718072385586)) (node (node (lf 117108525670547) (lf 11543248940) (lf 117108525670547) (lf 117108525670547)) (lf 68723570745373) (lf 9298167940976811344028) (lf 14093884494345342271550)) (node (node (lf 6936696433977169445004) (lf 16912449608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1026932878448541828) (lf 64328745918501) (lf 3375401)) (node (lf 55528088969221) (lf 6510223437) (lf 7315742821) (lf 3473751))) (node (node (node (lf 253969) (lf 1105999) (lf 253969) (lf 253969)) (lf 417827) (lf 6241869907) (lf 974951)) (node (node (lf 117657878806662) (lf 12482838586) (lf 117657878806662) (lf 117657878806662)) (lf 69823350956091) (lf 123710025195735) (lf 3195139)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 99135754527527676485877768) (lf 1062977070778040484) (lf 3424567)) (node (lf 127005338427555) (lf 14295916691) (lf 130307900350637) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 57727112241161) (lf 1744981) (lf 139104127393965)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (lf 1466531) (lf 14967087323) (lf 17114783975)) (node (node (lf 2214780937) (lf 123157785346106) (lf 2214780937) (lf 2214780937)) (lf 4228341791) (lf 140202699612375) (lf 3293443)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 745551) (lf 65428391796839) (lf 3391803))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (lf 4228177943) (lf 53332555767837) (lf 8523833435)) (node (node (lf 102815008792731) (lf 17046683712) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047702560) (lf 123710025212113) (lf 3293455)) (node (lf 123705863954589) (lf 6241787981) (lf 1908841) (lf 3211591))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 130304007577741) (lf 103367511432038939215052822) (lf 958515)) (node (node (lf 12013723795) (lf 589864) (lf 12013723795) (lf 12013723795)) (lf 846779546229620890) (lf 139103322218709) (lf 140754468831420)) (node (node (lf 85837127663781805736280076) (lf 16912449603) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 46734143692805) (lf 6913024035) (lf 3326235)) (node (lf 15235063971) (lf 663631) (lf 7449960547) (lf 3244369))) (node (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 5973401673) (lf 1859763)) (node (node (lf 14295408773) (lf 13892943916) (lf 14295408773) (lf 14295408773)) (lf 16980091067) (lf 53332690034775) (lf 1153061708850118846)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 98531217821735768159698950) (lf 107598678058756990325784612) (lf 3522857)) (node (lf 11611185285) (lf 101553310987325458780586000) (lf 8389501029) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (lf 1333122667058085896) (lf 51132995510293) (lf 1135037413930401964)) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 1548467) (lf 14967070875) (lf 2023657)) (node (node (lf 1261025489326342152) (lf 139650460008506) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 8523341871) (lf 9371950412022486253726) (lf 3449251)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 1695949) (lf 108203214755541699262988326) (lf 3277117))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (lf 129205167022243) (lf 121510330671253) (lf 7449976937)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 1396180759026647062) (lf 51132995575837) (lf 68727731888189)) (node (node (lf 120409073868947) (lf 1597519) (lf 120409073868947) (lf 120409073868947)) (lf 565315) (lf 141302345441441) (lf 3490065)) (node (lf 123156108132496) (lf 7315497029) (lf 7047274569) (lf 3408201))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 118211661586583) (lf 974899)) (node (node (lf 1220629) (lf 14362001448) (lf 1220629) (lf 1220629)) (lf 68723839311931) (lf 139103322218653) (lf 2089087)) (node (node (lf 88521223397517) (lf 647240) (lf 88521223397517) (lf 88521223397517)) (lf 55531042021381) (lf 15369789603) (lf 3440927)) (node (lf 15235113123) (lf 1712335) (lf 15906726115) (lf 3424597))) (node (node (node (lf 9887797121270329483268) (lf 1105984) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 6510288969) (lf 8389566549)) (node (node (lf 188435) (lf 125355869110316) (lf 188435) (lf 188435)) (lf 12684992669) (lf 69825498701855) (lf 17249067261)) (node (node (lf 6375596059) (lf 15302516836) (lf 6375596059) (lf 6375596059)) (lf 48933703852101) (lf 128108474425541) (lf 3375405)) (node (lf 1368103) (lf 5839167571) (lf 8389500973) (lf 3293535)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 102762974726248130400632852) (lf 8523735147)) (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 12685041813) (lf 53332555817045) (lf 2105561)) (node (node (lf 1261056276323008520) (lf 647232) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 105015844126878) (lf 53332555735073) (lf 3547567)) (node (node (lf 4362346525) (lf 138553498501216) (lf 4362346525) (lf 4362346525)) (lf 1794255) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (lf 59926403915789) (lf 990909030104334484) (lf 1657385143260479568)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 94902964506261946789871642) (lf 105181121531399715726917660) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 9445746397716005126304) (lf 3408153)) (node (lf 2885984291) (lf 15906513101) (lf 7047258153) (lf 3539273))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 9076770979996205891734) (lf 811091)) (node (node (lf 5704491029) (lf 16912449576) (lf 5704491029) (lf 5704491029)) (lf 35738221912093) (lf 139103053652125) (lf 14093884496544902529086)) (node (node (lf 88521223348365) (lf 15033172040) (lf 88521223348365) (lf 88521223348365)) (lf 125907840311429) (lf 8634112179769926238370) (lf 3309861)) (node (lf 55528088969251) (lf 1712209) (lf 15772442795) (lf 3359063))) (node (node (node (lf 918828891648401540) (lf 589831) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879678096) (lf 15101272277) (lf 8523800663)) (node (node (lf 712727) (lf 12482773050) (lf 712727) (lf 712727)) (lf 1135011022429847708) (lf 105785658228184424664121374) (lf 141304291885280)) (node (node (lf 10805829783) (lf 16913129596) (lf 10805829783) (lf 10805829783)) (lf 99135164195684672269221896) (lf 128108474179749) (lf 3522861)) (node (lf 6912548903) (lf 6107586579) (lf 59930162339885) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 121510599237843) (lf 8523735087)) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (lf 12684927125) (lf 51133398294557) (lf 8389615723)) (node (node (lf 50031738724379) (lf 15033172032) (lf 50031738724379) (lf 50031738724379)) (lf 35738356260897) (lf 12986944728738600452128) (lf 3162383)) (node (node (lf 6509830161) (lf 139653278580836) (lf 6509830161) (lf 6509830161)) (lf 1925339) (lf 8781695141208057757862) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 130304007577771) (lf 52232641372183) (lf 974965)) (node (node (lf 10403094675) (lf 12482723880) (lf 10403094675) (lf 10403094675)) (lf 94905178124557991190806554) (lf 139103053766869) (lf 141304224653501)) (node (node (lf 51129505521685) (lf 15301640259) (lf 51129505521685) (lf 51129505521685)) (lf 1613893) (lf 6913040483) (lf 3522841)) (node (lf 6644129827) (lf 15906611405) (lf 15638249700) (lf 3260747))) (node (node (node (lf 4899086345) (lf 10470088732) (lf 4899086345) (lf 4899086345)) (lf 11879702699) (lf 48934106603593) (lf 2023651)) (node (node (lf 14295408787) (lf 11543273516) (lf 14295408787) (lf 14295408787)) (lf 11658900734477227884572) (lf 9298167940976811278492) (lf 141304358887615)) (node (node (lf 8117414157133615939732) (lf 17046683720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630279) (lf 59930162274341) (lf 3408169)) (node (lf 10773348923200854310916) (lf 6510223433) (lf 8389501035) (lf 3490135))) (node (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 417811) (lf 6241869851) (lf 974935)) (node (node (lf 117658348609670) (lf 12482895930) (lf 117658348609670) (lf 117658348609670)) (lf 4362592303) (lf 140202833862875) (lf 3227907)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 99135754527527676485861384) (lf 1044961022799544484) (lf 3473719)) (node (lf 95668720124038) (lf 14698602707) (lf 139104127639725) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (lf 1333088032240467976) (lf 51132995624981) (lf 1135037413930598604)) (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 1466515) (lf 14832853203) (lf 17114783959)) (node (node (lf 5972959255) (lf 125356808634426) (lf 5972959255) (lf 5972959255)) (lf 8523341883) (lf 140202699579551) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 123159664394326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 876623) (lf 61029808136231) (lf 3522875))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 129205167038635) (lf 117112149942421) (lf 140203773452463)) (node (node (lf 11879456909) (lf 10469572636) (lf 11879456909) (lf 11879456909)) (lf 1396149972701069334) (lf 53332555702301) (lf 8523833403)) (node (node (lf 102814874558611) (lf 589891) (lf 102814874558611) (lf 102814874558611)) (lf 175926223028256) (lf 141302345490653) (lf 3326223)) (node (lf 123705863938193) (lf 7315529805) (lf 7047274597) (lf 3227975))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 119311441748167) (lf 1007735)) (node (node (lf 14161207443) (lf 647208) (lf 14161207443) (lf 14161207443)) (lf 1548349) (lf 123709890928797) (lf 140754468700348)) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 55530236715013) (lf 106993846205060452603936802) (lf 3375389)) (node (lf 11476983971) (lf 647239) (lf 7449960491) (lf 3342673))) (node (node (node (lf 24740957921293) (lf 12482723847) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 53332287332425) (lf 1728691)) (node (node (lf 954848892909928580) (lf 116559775957036) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916399599773) (lf 69825498701915) (lf 1153061708849987774)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 963883583311200390) (lf 107598678076771388835266596) (lf 3162411)) (node (lf 15369347237) (lf 123159329751244) (lf 7315693645) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333122667058069512) (lf 64327672045589) (lf 1135037413527748780)) (node (node (lf 1433735) (lf 15435874311) (lf 1433735) (lf 1433735)) (lf 1466533) (lf 14698569883) (lf 2023641)) (node (node (lf 1261056276323024916) (lf 548928) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 8523341855) (lf 1843297) (lf 3482023)) (node (node (lf 6509830175) (lf 139652339056726) (lf 6509830175) (lf 6509830175)) (lf 1679555) (lf 108203214782563847118569510) (lf 3326269))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 837765199746654370) (lf 990910679573217476) (lf 7449976913)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 1396180759831953430) (lf 68725718556701) (lf 14020088513050675347548)) (node (node (lf 981871590655615122) (lf 1695939) (lf 981871590655615122) (lf 981871590655615122)) (lf 581699) (lf 9445746397716005191888) (lf 3358995)) (node (lf 123156108116112) (lf 5167947789) (lf 7047274537) (lf 3424585))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 9076798002144061571270) (lf 1007715)) (node (node (lf 1946329107) (lf 15033172008) (lf 1946329107) (lf 1946329107)) (lf 33539064438813) (lf 139103053717709) (lf 69827243663455)) (node (node (lf 86322065875085) (lf 1695816) (lf 86322065875085) (lf 86322065875085)) (lf 97926090784102505085681668) (lf 15772475619) (lf 3178785)) (node (lf 8338730055520019054755) (lf 1695943) (lf 15906726059) (lf 3473749))) (node (node (node (lf 95118293082253) (lf 1597447) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 123709622509781) (lf 7852564565)) (node (node (lf 5838659603) (lf 126455380754476) (lf 5838659603) (lf 5838659603)) (lf 16980091053) (lf 69825364451359) (lf 141304359002337)) (node (node (lf 6375596055) (lf 15435874383) (lf 6375596055) (lf 6375596055)) (lf 57729796874309) (lf 125909316706469) (lf 3391789)) (node (lf 2751782947) (lf 6107603027) (lf 7315497005) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 102762974708232082422267924) (lf 7449960495)) (node (node (lf 927837191354318982) (lf 17046683655) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548453) (lf 68725987057755) (lf 1908953)) (node (node (lf 1269787) (lf 1695808) (lf 1269787) (lf 1269787)) (lf 139650796044462) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 6509830173) (lf 139653010145376) (lf 6509830173) (lf 6509830173)) (lf 1925327) (lf 131407143526599) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 11068532865973856059428) (lf 990910679573102740) (lf 202317522370640)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 114852565098911132447113276)) (node (node (lf 18143888236565) (lf 14362894422) (lf 18143888236565) (lf 18143888236565)) (lf 1630403) (lf 9445746397715736690848) (lf 3424537)) (node (lf 3422855203) (lf 14832738501) (lf 57731139051561) (lf 3162443))) (node (node (node (lf 2751537157) (lf 3506559) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 9076798002144061472918) (lf 811059)) (node (node (lf 5704425477) (lf 17046683688) (lf 5704425477) (lf 5704425477)) (lf 68723839311917) (lf 9298167940976811344076) (lf 14093884496544902398014)) (node (node (lf 121506840682645) (lf 15301640264) (lf 121506840682645) (lf 121506840682645)) (lf 125908377182341) (lf 1876069) (lf 3260711)) (node (lf 24741763391493) (lf 53331750395977) (lf 1071986469458690218) (lf 3408215))) (node (node (node (lf 918828892453732493) (lf 1105992) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 123159866687700) (lf 1040503)) (node (node (lf 5838725143) (lf 12482797626) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 105785658228184424395685918) (lf 3162371)) (node (node (lf 12819112095) (lf 17046683727) (lf 12819112095) (lf 12819112095)) (lf 99135754491495030974873608) (lf 130307497435301) (lf 3359031)) (node (lf 6912598055) (lf 14430150867) (lf 68726792233005) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 119311307530437) (lf 69826438324271)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (lf 103366039732372) (lf 68725718605853) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 15301640256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1441187619047702560) (lf 12986944728738332016672) (lf 3211535)) (node (node (lf 6510092321) (lf 138553901154406) (lf 6510092321) (lf 6510092321)) (lf 1053962173398220994) (lf 9076843046387410583718) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 103367511432038939215151174) (lf 1007733)) (node (node (lf 12013707411) (lf 524328) (lf 12013707411) (lf 12013707411)) (lf 855787295844221098) (lf 121510733455517) (lf 141304224522429)) (node (node (lf 51129237020685) (lf 15302418532) (lf 51129237020685) (lf 51129237020685)) (lf 46734412161093) (lf 7181475939) (lf 3195163)) (node (lf 87650737709102135901454371) (lf 14832738445) (lf 1925227) (lf 3342667))) (node (node (node (lf 4899282953) (lf 327687) (lf 4899282953) (lf 4899282953)) (lf 11879702695) (lf 5973401685) (lf 2023635)) (node (node (lf 10537312389) (lf 13087637548) (lf 10537312389) (lf 10537312389)) (lf 11658900736126696652828) (lf 9298154428528259072156) (lf 141304358756543)) (node (node (lf 8117414157133615939724) (lf 14227767375) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 56630687899719) (lf 107598678076773038304280644) (lf 3424553)) (node (lf 11611185315) (lf 53331750363153) (lf 7315742765) (lf 3539287))) (node (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 3959840803) (lf 6376087579) (lf 2089207)) (node (node (lf 2214780949) (lf 13893058618) (lf 2214780949) (lf 2214780949)) (lf 4362592287) (lf 140202833862871) (lf 3252619)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 647245) (lf 1062975421309026468) (lf 3506487)) (node (lf 126455515504774) (lf 14430134419) (lf 139104127590605) (lf 3539297))))) (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 1333122667058085924) (lf 46734814781461) (lf 1135037413930598572)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 14832853147) (lf 16577781975)) (node (node (lf 2214764553) (lf 126456320278586) (lf 2214764553) (lf 2214764553)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3350935)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (lf 876635) (lf 108203214782563847118798918) (lf 3195197))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 1396180759832051750) (lf 68725987057693) (lf 8255266875)) (node (node (lf 120407060603027) (lf 1597512) (lf 120407060603027) (lf 120407060603027)) (lf 175926223011872) (lf 123710025212065) (lf 3408145)) (node (lf 88521290514576) (lf 5436448781) (lf 57731273498697) (lf 3342663))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 122610110881991) (lf 974947)) (node (node (lf 14161240211) (lf 1695784) (lf 14161240211) (lf 14161240211)) (lf 35738222026797) (lf 139103322218701) (lf 139104060407996)) (node (node (lf 85837127663781805736230924) (lf 17046683715) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55531042086981) (lf 15504023779) (lf 3391773)) (node (lf 12013854883) (lf 778319) (lf 7181459499) (lf 3375445))) (node (node (node (lf 24740957888517) (lf 12483354682) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 6510288981) (lf 135255098540210)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 1035941177349128326) (lf 107598678076773038304034852) (lf 3309867)) (node (lf 15369281669) (lf 114912791199888) (lf 7315693613) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 102762974726248130400632900) (lf 1957999)) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (lf 1466517) (lf 999920078253867162) (lf 17248887001)) (node (node (lf 1261056275651919880) (lf 1597504) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 140200551866543) (lf 53332690051153) (lf 3514795)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 1794253) (lf 131407277777123) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1053937981860438178) (lf 990910679573217428) (lf 1657385143260479568)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437512784544167936022) (lf 68725718491165) (lf 14020088513050675347516)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 680003) (lf 8302034753247350751392) (lf 3490067)) (node (lf 1335331) (lf 7315628109) (lf 57731273269289) (lf 3457353))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 8191327264458147414166) (lf 1007699)) (node (node (lf 5704425491) (lf 15301640232) (lf 5704425491) (lf 5704425491)) (lf 68723570860077) (lf 121510330736797) (lf 69826438225983)) (node (node (lf 121506572230805) (lf 14227767368) (lf 121506572230805) (lf 121506572230805)) (lf 97926681079912863791333380) (lf 15504007331) (lf 3359011)) (node (lf 1351717) (lf 1827023) (lf 16040943843) (lf 3490133))) (node (node (node (lf 95118293049477) (lf 1105987) (lf 95118293049477) (lf 95118293049477)) (lf 11879694508) (lf 14564384981) (lf 2023543)) (node (node (lf 253975) (lf 138550008840236) (lf 253975) (lf 253975)) (lf 16980091037) (lf 69825364418591) (lf 17249067233)) (node (node (lf 86441664369572614550798358) (lf 15436734566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 44535120437257) (lf 130307766132933) (lf 3440941)) (node (lf 56627600613411) (lf 5704933395) (lf 68726792429645) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 102762974726246480931749908) (lf 8523735143)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 1548437) (lf 53332555816989) (lf 140753999036632)) (node (node (lf 32437673631771) (lf 14227767360) (lf 32437673631771) (lf 32437673631771)) (lf 139650796044446) (lf 106389051217826615441096736) (lf 3178765)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 1794243) (lf 9076870068535266394310) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 11068532865973856059404) (lf 1761367) (lf 202317522337872)) (node (node (lf 82814444134824463330082835) (lf 139648446742556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 14020088509751603462204)) (node (node (lf 18143888187405) (lf 15033172035) (lf 18143888187405) (lf 18143888187405)) (lf 1728707) (lf 9445746396616225063072) (lf 3473689)) (node (lf 2886000675) (lf 15906480325) (lf 7047028777) (lf 3195211))) (node (node (node (lf 4899020805) (lf 3539327) (lf 4899020805) (lf 4899020805)) (lf 7449468967) (lf 9076798001593970114710) (lf 679987)) (node (node (lf 10537312403) (lf 102266124582956) (lf 10537312403) (lf 10537312403)) (lf 68723839311901) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 121506572181645) (lf 15435874376) (lf 121506572181645) (lf 121506572181645)) (lf 954875284410613892) (lf 55531981545509) (lf 3309863)) (node (lf 55528357437477) (lf 5436448841) (lf 1941613) (lf 3424599))) (node (node (node (lf 139271) (lf 1695751) (lf 139271) (lf 139271)) (lf 483379) (lf 6376104027) (lf 7986798679)) (node (node (lf 86871553228934) (lf 13087752250) (lf 86871553228934) (lf 86871553228934)) (lf 4362592315) (lf 105785658223678075989245982) (lf 3187075)) (node (node (lf 14966595743) (lf 17047347326) (lf 14966595743) (lf 14966595743)) (lf 99135754527523827993837576) (lf 1062977070778040516) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 14698586323) (lf 139104127639781) (lf 3473761)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 119311307530389) (lf 110621361574202983892762670)) (node (node (lf 5436088337) (lf 10469507100) (lf 5436088337) (lf 5436088337)) (lf 4228276263) (lf 53332555767885) (lf 8389615675)) (node (node (lf 10404369013426501156891) (lf 15435874368) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 175926223028284) (lf 12986944727638820388896) (lf 3244303)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 1679437) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 103367511432038939215151126) (lf 958563)) (node (node (lf 14161191059) (lf 548904) (lf 14161191059) (lf 14161191059)) (lf 855787295844221082) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 85837127537679366701088780) (lf 15435874371) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 55530505183301) (lf 6778806307) (lf 3244315)) (node (lf 11208532131) (lf 15906480269) (lf 7449976939) (lf 3178833))) (node (node (node (lf 9195012228) (lf 1105960) (lf 9195012228) (lf 9195012228)) (lf 12819243183) (lf 53332287348809) (lf 2023603)) (node (node (lf 117108525670533) (lf 11543314476) (lf 117108525670533) (lf 117108525670533)) (lf 12685107373) (lf 9298167940976408625308) (lf 140203773386943)) (node (node (lf 8117414155484147122316) (lf 14228774996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98530627489893313900199942) (lf 107598678076773038304280612) (lf 3457321)) (node (lf 125905692565667) (lf 5436416017) (lf 68726792478821) (lf 3490139))) (node (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (lf 3959840787) (lf 8255135771) (lf 2023655)) (node (node (lf 1543675913) (lf 116560715481146) (lf 1543675913) (lf 1543675913)) (lf 8523358271) (lf 123710025162911) (lf 3260675)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 745549) (lf 1062977070777794724) (lf 3522871)) (node (lf 22542605918217) (lf 14698569875) (lf 139104127590573) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268e24b84e30a31 0x26961ec84a50a3d 0x269e21f86570551 0x3d607a84e905fa) (w 0x7d60fa86190b11 0x26a625f84d30739 0x104620886410831 0x19ec07984610881)) (q (w 0x162432a82a68833 0xd0420749ab83e6 0x26b647c890511fe 0x26be0d281a30129) (w 0x1aba4d8c7750551 0x130c36049b38d3e 0x1bec41a87b8936b 0xa724dbc00d0712))) (q (q (w 0x21c18949b98196 0x131c1ce49bb810a 0x21043e449bd896e 0xe724e0c793137f) (w 0x1e6a4e1c4bb099a 0xfec22b49c58e26 0x27264138806938f 0x3437dc6fd0df5)) (q (w 0x1be441d871c8dfb 0x45c4e5c00d0102 0x51c0a080670232 0x273e41b8794939b) (w 0x7a24e8c1c30aa5 0x1dd24e9c0110036 0x275e3c889d5909a 0x7cc18e89d9854e)))) (q (q (q (w 0x213440649db8cf2 0x277e17b88f893bb 0x20fa4f0c9a91149 0x27963c989e39082) (w 0x1e4a4f3c3210d62 0x279419049e99082 0x279e0ce89e693d7 0x27b625a84c10739)) (q (w 0xc823e7c70f0f9d 0x7942bc49ef833a 0x27ce1fa845693e3 0x1c924fac4a70a31) (w 0x1e9c392c0810e0e 0x27e6036824e93ef 0x19e42c486550555 0x27f6070829c93f7))) (q (q (w 0x1ac24ffc82d0cb1 0x213441e4a01895a 0x20b632c86b1105a 0x1132501c8410e65) (w 0x27cc4a84a0587ea 0xd5a4f9c0e701e6 0x281e333857b07ee 0xc92504c84d0f21)) (q (w 0x28364a98a0b833a 0x1622507c69708e6 0x255c4618a1183e6 0x253c50785a30b72) (w 0x18ec334866b12aa 0x1dd438a87910c7e 0x283e3bd870d1026 0x18c416285d70d85))))) (q (q (q (q (w 0x2842509c60f063e 0xe7250ac63f0c76 0xa541458013140e 0x1b0436281fb0bfa) (w 0xbd45094a078b3a 0x281a509c6e10dca 0x249c23889bd06ca 0x151c34b8875129a)) (q (w 0x255c4aa8621141a 0x168c46185ad0b66 0x207c50789591426 0x183c3ba87150f22) (w 0x1b84372826d05ea 0x1b1406989e0940f 0x199c39a828b0226 0x16743ca84450e16))) (q (q (w 0x18842a3832512b2 0x255c4aa819d0cd6 0x16cc1018953129e 0x1164238846f0b5a) (w 0x249c2d186971186 0x15e2101c1eb129a 0x18c433385d7051a 0x1c342ce8825088a)) (q (w 0xc944aa87970a8e 0x254c4a7819d0cda 0x278634b847108de 0x25544f9866d129d) (w 0x255c4f085b90b26 0x25440f5860f03e6 0x254410188c301e6 0x281c15482a701e6)))) (q (q (q (w 0x18ec37282f50dc2 0xfdc33342038c86 0x27ce41b87d693c3 0x20dc3bc4a0790a2) (w 0xaa4507c851141b 0x284e17f80f30daa 0x114250bc4d10d8d 0x3cc270895107ea)) (q (w 0x212c15486d501ce 0x28663c887150eea 0x183c4ab85470b31 0xa9c36981eb03e6) (w 0x18f431d87751096 0x1c4c42b4a1b8c86 0x7840f38020943b 0x28860c98326943f))) (q (q (w 0x10fa511c4e70a31 0x3da512c7150fa6 0x286a0bcc1790182 0x674513c3251412) (w 0x254c48888c305fe 0x1bc4348868912b6 0x28641924a298dd6 0x254c48882ff033a)) (q (w 0x1bc4349868912b6 0x2554336894f0dd6 0x190c31e863b1452 0x138422889509433) (w 0xaa436a80e701e6 0x190c31e863b05fe 0x2142514c84b0eea 0x2542515c811106e)))))) (q (q (q (q (q (w 0x28a4154846f01e6 0xbfc321863b0eea 0x18f431d8a12945b 0x21344254a138c86) (w 0x28c608a82b6945f 0x277a3bfc7130efd 0x20dc40849df8502 0x1e6c50e86d49023)) (q (w 0x212e504884a8f37 0x1a044a884e71425 0x287642586d29413 0x10c2513c2ff144d) (w 0xd54071857b0d1e 0x199414282830042 0x28bc40f468f8cc6 0x28d64f188209467))) (q (q (w 0xb5c14e80e11149 0x1e4418f4a37858a 0x286c51dc7151473 0x230c344869105fe) (w 0x25543478911146e 0x253c49388750cd2 0x286e50c89590cd6 0x165a51ec5470ccd)) (q (w 0xd941ce8a3f8b92 0x199c1db83f507ee 0x249c2a385790af6 0x114a520c875129a) (w 0x3cc4a88a4387ea 0x255c0f982ab01ce 0x1c543ba8a4106ce 0x254c0ce83270f22)))) (q (q (q (w 0x28dc50d895b0dde 0x1a4c34489111186 0x2534493868f0d22 0x2554321863b10ea) (w 0x2564335894f0cd2 0x1e4c193468f9432 0x20fc0ce87091437 0x18f421984910d66)) (q (w 0x21d450f83f901b6 0x254c335894f124e 0x17ac48882d50dde 0x255434781e511be) (w 0x291650c89590cd2 0x29142b6c56d0ccd 0x1a3c50f83f9050a 0x249c43a866912aa))) (q (q (w 0x28644ac866b129e 0x20fc42087f2948b 0x28a417f8a3a907f 0x237c349891105aa) (w 0x1a3c50f83f903ca 0x249c43a866912aa 0x28644ac866b129e 0x10c2347ca4512b6)) (q (w 0x1fec3fc4a198ae6 0x1464514c7990ff3 0xbfc4ec831e948b 0x1a3e344868e93b3) (w 0x19f44ad81f313b1 0xc9a4ecc6430c76 0x27644ab4a4793ca 0x130c21749d98cfe))))) (q (q (q (q (w 0x256433489549493 0x293617681e51497 0x293e08a80e70191 0x294617a84e10dc9) (w 0x28b4154843f12b6 0x1e4438a87750fa6 0x190c320863b064e 0x1b12516c0f30d1e)) (q (w 0x25644528a5389a2 0x295634782d505a6 0x1a5a52bc4731491 0x28b44a84a199432) (w 0x1a3c50c845908de 0x19f4504895a94b3 0x29660ce8a5914b7 0x254c23989d91431))) (q (q (w 0x79446f8a5514b2 0x24441fc80db0d1e 0x270a4ecc2951186 0x286636186c50bf6) (w 0x256252cc3b70d91 0x25540f486691432 0x2534493829513b2 0x276600d80110d1e)) (q (w 0x1e041548a4f056d 0xc743c887150eea 0x229447c819305ee 0x18f431d82ef05c6) (w 0xb1448883f90c86 0x36c14289d9053a 0x19fc2dc8a40949f 0xb1432189db12ae)))) (q (q (q (w 0x1a5c23789509483 0x285415585a301e6 0x183c2a3895703e6 0x256c33e86e30cce) (w 0x203452082f505fe 0x1a3c321863b0eea 0x1e441934a4187f2 0x25541628a410e2a)) (q (w 0x13142174a418cd2 0x22944a9847314bb 0x290452fc193033a 0x276414e8a4f12b2) (w 0x36c1fc89111186 0x1a2c33349d9850a 0x27b42fc85490af2 0x25544a68927085e))) (q (q (w 0x273c18e49ed8cd2 0x3cc3bcc2a90ef2 0x18ec1fa8a4192a2 0x296c3334a4f8c86) (w 0xd544a980210a96 0x249c527843113da 0x2564334895510ea 0x29024f6c8a50326)) (q (w 0xbdc0c989ed08de 0xb7c52688a511f2 0x190c31d82ed05d6 0x15ea4f6c2c513b2) (w 0x28b4520c661083a 0x254422c866912aa 0xbdc3bc4a2d88de 0x28b44ac82e311f2))))))) (q (q (q (q (q (q (w 0x1a34237895101e6 0xb14321863b0d2a 0xfd419d84308ef3 0x75c2f389510ac2) (w 0x16e4154895501e6 0x1a5c3ba88030b46 0x1e4c33f87150e12 0x276c18e89570f22)) (q (w 0x1a3c321863f0c76 0x205c4e283268e13 0x25542dc8957142a 0x1a5c30786690b46) (w 0xb8c33e86e312b2 0xbdc17f88f912b6 0x230c3bc870905ea 0x27b446f82c50d1e))) (q (q (w 0x28ec3ba4779852a 0x3cc17b82a913db 0xfd4170895111f2 0x1de40c98a5f114a) (w 0xa2c16286430c76 0x28b61cd84da8ef3 0x1eda3bcc7791221 0x2041c4871d1076)) (q (w 0x1dd442687309477 0x2986426881e949b 0xd623bcc2970ef1 0x10c450f83b5007a) (w 0x21d4493829d085e 0x130c2bd8a4a94c7 0x28dc1904a4b8856 0x254c52586c512b2)))) (q (q (q (w 0x22940c9810d08c2 0x298c065829901c2 0x1dd438a87310f22 0x254417f80f30552) (w 0x1a04345868d12b6 0x196c32e865f0cfa 0x276434786430c76 0x199a525c9110ef2)) (q (w 0x19a44aa8a638a96 0x2994362895894cb 0x5f40964a658d1e 0x256c15f820314cf) (w 0xbd417b82ff11f2 0x1b144ac8a37149e 0x1de43478a6507ee 0x8414782991496))) (q (q (w 0x249c4ec887501c6 0x244407088a50326 0x293e2a88666946f 0x255433489591386) (w 0x253451b842314c6 0x38c010828f1496 0x28de49389d910ea 0xaac532c9d50eb1)) (q (w 0x255c0f985a9040e 0x70c0df89550b3a 0xa0c14e81cf143e 0x190c31d8875124e) (w 0x7cc2ce895694d3 0x172c4e14a6b83d6 0x256a536c6c50d86 0x10fc27084e70406))))) (q (q (q (q (w 0xaac3be870f0fb6 0x25344938a6d14d6 0x1a3c32186410c76 0x198c2bd4a6b81e6) (w 0x255450f8355053a 0x8453589590cd2 0x25441b280f314d2 0x1a54239846f12a6)) (q (w 0x21d44a6892708b2 0x230c488877913b2 0x23e2525ca371496 0x1c2417a82f7057a) (w 0x17344528a550326 0x1b0c4e184d111be 0x19a44ac86c51432 0x249c14e8a1f12aa))) (q (q (w 0x27643478875129a 0x28dc46189110ef2 0x295438449c39496 0x19a44ac8a1911be) (w 0x10c4010835512aa 0x199414189df14be 0x230c51b8a4b1386 0x249c4ec87791222)) (q (w 0x1c263478875129a 0x254c163819d13b5 0xbdc4ab89bd11be 0x230c2dc85f70bfe) (w 0x1b1436188f91222 0xa7432f82810d2e 0x1a3c321894d124e 0x19b44aa866b12b2)))) (q (q (q (w 0x254a3bcc709129e 0x15c44de869714b6 0x249c36286c30bee 0x19ac4ac868f129a) (w 0x1de4488866d12aa 0x199a2b8c709129e 0x1de634b828f0ad2 0x256c4de8a0912a5)) (q (w 0xe7424287790cfa 0x1b0c36285f70776 0x249c4a6866b12b2 0x253c33689550ae2) (w 0x15c6488868f0e12 0x28bc3f847798d1a 0x80c513895a9387 0x254c4528483032a))) (q (q (w 0xeec4de89a9073a 0x249c36286c30bee 0x2444461868f129a 0x25642b887790d2a) (w 0x253c33689550cd6 0xfec4a842038e12 0xaa41ce866701e6 0x15e43ba83b70bee)) (q (w 0x1e442a387150af6 0xbdc4ed831d12ae 0xa5434a88c30326 0x18ec4a689270516) (w 0xb1433689550c86 0x23e417788a51222 0x19ac4ac820305c6 0x276a2b8c709129e)))))) (q (q (q (q (q (w 0x212c191477585ee 0x15c634685708ef3 0x26a633f85b90d2d 0xb1432181930ee9) (w 0xb8c47c82ef114a 0x256410189111186 0x15c44d489570cd6 0x1c244a7866d12aa)) (q (w 0x287418f42038d1e 0x1c2631e863b0ae3 0x260a3aac81b0ea9 0x824dec97b0dde) (w 0x201247bc8f710ce 0x1dbe3b78805906e 0x2524ecc3f90191 0x824efc87f12be))) (q (q (w 0x17fc36149319262 0x27a64f488029413 0x1e4c3b6c8410ed9 0x1cf641d873c9433) (w 0x105250ec68508a1 0x1c2c3fa4a1f87d6 0x289e1fb842e8e17 0x159a51bc7930639)) (q (w 0x1dbe2f882390ede 0x2084401c8411005 0x295631c85671497 0x21143b8c8270ee1) (w 0x1f24420882094b7 0x1c4c3a44a5f8c72 0x97c0ba80948e93 0x29ae410863894d3)))) (q (q (q (w 0x29b640388270f99 0x1aba537c8271089 0xda252dc23914b6 0x1ac21b4c67f0d02) (w 0x17c43574a718c9e 0xbdc18e4a738d32 0xedc1da86c094eb 0x29e62a3857a94ef)) (q (w 0x15e23a3c8410e8d 0xa7253dc1e50bfe 0x29fe1768a7d83ba 0x1152540c5470aed) (w 0x99404a4a8389fa 0x2a1e17a82be950b 0x1a5a544c2210491 0x2032545c67d0dd6))) (q (q (w 0x128428f480d94c2 0x2a36517883c94c3 0x19842174a8f8daa 0x2a4e17486c49523) (w 0xafc16181751509 0x2a5627386d4950b 0xafa383c7070f79 0xfd42174a978632)) (q (w 0x8841614a9989a2 0x2a7618289229537 0x2a7e27e86850dc9 0x7ac0e64aa18dda) (w 0xc3c18880949547 0x264c16a88e8954b 0x2aa61638908954f 0xafa555c6eb0d89))))) (q (q (q (q (w 0x1edc1c44aad85be 0x2abe2a585788f6f 0x2ac61f68499082d 0x1142559c6510d61) (w 0xc141544ab587d2 0x20dc3e54ab78cea 0x1b5255cc8430f97 0xad255dc64b0ca2)) (q (w 0x191436b4abd8d4a 0x122c28446d78db2 0x2140d646d982fa 0x16b44d541a98352) (w 0x6b633a82ff0c2e 0x18a413682670579 0x1a643574abf8b92 0xafc24586e89583))) (q (q (w 0x2b161f086389587 0x1ed637b87b50711 0x2b1e05582610129 0x10b2564c9d51079) (w 0xbfc18f4acb87ee 0x2b3e27d86e0959b 0x2b4627c83fb0899 0x252569c3f70865)) (q (w 0x1741f14ad58156 0x20438d86f70f7e 0x81c10682550def 0x6d40ed4255813e) (w 0x2ec243812c836b 0x1f4e42687d283b7 0x139c31b843d103e 0x10d256bc6770c2e)))) (q (q (q (w 0x2b4a56cc4c308e6 0x291c3574ad38976 0x16e42cc4adb833a 0x1944325857095bb) (w 0x16a40f9820695bf 0x29ce3348a7295c3 0x157c571c64d0d5d 0x11402382aa95cb)) (q (w 0x2ba64f2831e95cf 0x1a7c17b8aeb8d5e 0x19d454786ae95db 0x2632547c69f060a) (w 0x7cc1534aef81e6 0xf6c1bc4af18cf2 0x19342af4af38b6e 0x273c39a4af58d6a))) (q (q (w 0x2be63fd873895ef 0x2bee0f88301054d 0x1eea57ec071049d 0x1f84380c3890e02) (w 0x2bfe163831e8f77 0x832580c6f11329 0x1740894b0383aa 0x2c12583c469160b)) (q (w 0xd042084b05832a 0x2c2e1a08a1e9613 0x1052584c4651611 0x432586c5630ca6) (w 0x159a587c467033a 0x1572588c3410b62 0x200c3ad4b138a76 0x1f2650187c8962b)))))))) (q (q (q (q (q (q (q (w 0x280e3af88270e6d 0x2c5e02e820d0226 0x64c1904b19833a 0x1ee63dc83889637) (w 0x147a58ec2c91635 0x273c3d64b1f87b6 0x6741bd83251643 0x273c3ae4b2387b6)) (q (w 0x834592c325139f 0x2bc4532820a964f 0x2ca613b82f703e6 0x1ce4105870f0ec1) (w 0x1ce6514851e8e1f 0x15f2595c0d31609 0x79414e4b2d8772 0x1d7641b875c965f))) (q (q (w 0x1c6a598c9cf0419 0x1efe04087bf1072 0x1d7a599c2770ee9 0x1c4126470d8e1a) (w 0x1e545068af08ebf 0x19ec07989b0966b 0x5f409847158e2a 0x2cde19d83769363)) (q (w 0x295a38ec71d0101 0x1c4c39d4b39852e 0x1cd641b87348e27 0x1cee2358af71609) (w 0x19a459dc5e30d5d 0x2c162358b04967b 0x201a59fc46b163d 0x65428f480794de)))) (q (q (q (w 0x2d06403855c94df 0x2d0e079867b0551 0x1abc5a2ca350c71 0x2d2655c8412968f) (w 0x2d2e02e83db06f5 0x2bb2589c3411625 0x3ac4e54aed8596 0x193c2094b4d81de)) (q (w 0x2d464eb8b42969f 0x2d4e17b8277063a 0x2d5633584a10825 0x15062a08543136d) (w 0x150e20a8a6d0ab9 0x29b61f5845b0682 0xa725abc7f50a3d 0x2d6e2188b598cca))) (q (q (w 0x157a5aec67f133d 0x14ec2d48ae1162a 0x44457b832696bf 0xa0416f829c96c3) (w 0x2ace3218ab296c7 0x10c25b2c2a30215 0x1ef41c44b6787ea 0x2da625386b08f7b)) (q (w 0x11c42284b6b8d3e 0x2dbe33d898c96db 0x1f5a5b8c679133d 0x1f5e28c870b8e16) (w 0xdc421e87d30f51 0x1a0c2a7866696e7 0x1e8641a87a096eb 0x1bd641c86f50019))))) (q (q (q (q (w 0x1ab25bbc6990da9 0x138c21e4b799086 0x8840e643f187e2 0x2dee2e8822e89c7) (w 0x2df607384e108a1 0x13625bfc0e708a1 0x165a26cc4df071e 0xf6c31c44df8a8e)) (q (w 0x2e0e1f584409703 0x103a5c2c6490825 0x2a0a5c3c6b10c9e 0x120c2264a838d0a) (w 0xfac2094b89890a 0x194c20385629717 0x2e360368158880f 0x240c48584e71201))) (q (q (w 0x2e4624382be971f 0x1c825c9c3bb09a9 0x7ac15347219036 0x2e5e34c86b0972b) (w 0x113e227865d08a9 0x11561e783cb0a69 0x1b8a5ccc60f0c6d 0x20e43a64b9b8c42)) (q (w 0x183c2d04b9d8e36 0x2e765ce8080973f 0x103a5d0c4e10a29 0x89415e4407880e) (w 0x2d265a486b09747 0x2e961dd83bd0495 0x85a5d3c4830dc9 0x1da2003c11d000e)))) (q (q (q (w 0xe2610b83890e0e 0xc5618b808f0629 0x47400686fb0e7d 0x1bee11181cc862f) (w 0x1ffa383c2210579 0x342a287050f1e 0x1da642689fe8a8b 0x29a23ffc54b0399)) (q (w 0x21343c049ff8156 0x1e163ce87848f03 0x922534c4e10dd1 0xd041bb4ba98446) (w 0x1be637c800c9757 0x2025d6c11502b9 0x3cc21f47218e42 0x14c25d8c3eb175f))) (q (q (w 0x2d3c3584bb389fa 0x2ede29d8588976b 0x1340bc4bb98c2e 0x1b661e786d882f3) (w 0x2dea0edc14f03b5 0x12c02f4b7b84ce 0x3e602680f880bf 0xd921b3c33506cd)) (q (w 0xf3c2834365866a 0x142e1e7850a8a0f 0x27422a9c3390aa5 0xf4431449d18672) (w 0xd6619983588c53 0x1422200c3370801 0x13c0fd4509879e 0x189e1e8862683f7)))))) (q (q (q (q (q (w 0x3ea0fec04f03f9 0x13407b40fb809a 0xf961e583e481ef 0x1821f3c3cb07cd) (w 0xccc1ab404b8096 0xd5e19a836880c3 0x13d21b4c3d1158d 0xf0c1f144f5878e)) (q (w 0xd7e024835e87c7 0xd8a1b0c04906c1 0xcac1a643638092 0x13ce1e384f2869b) (w 0x13da278c3c709e1 0xf2430f44f7878e 0xd3e195834e8c3f 0x2ada0fbc04703ed))) (q (q (w 0xa0c53f4ab784ee 0x2ac63358ab094ff 0x7d2563c68116d9 0x19b458841f58cf2) (w 0x2db622e8bb09623 0x2afa3bac2c70ee9 0x19b45364abf87a2 0x2cae2328b2a94db)) (q (w 0x3d22a0c3310a81 0x19a43b740f58cf6 0x2c363368b0c8edf 0x2d3258bc5b7162d) (w 0x16dc58c4b4d808a 0x273616689cc9633 0x3212ac3c304a9 0x1bfc00647058e0a)))) (q (q (q (w 0x36381800c8dff 0x202017c711005d 0x1c6c04047038e3e 0x20639180808e23) (w 0x28238dc72b0141 0x1c9c050471f8e52 0x1c8e39780b68143 0x5ba05bc72d016d)) (q (w 0x1d440de416f8e96 0x6f63a781bc8e4f 0x1962240c7df0901 0x20c432c4729905e) (w 0x196641986588e57 0x6f205bc84d016d 0x209c3d741bd909a 0x1cbe41388128e5b))) (q (q (w 0x1c7a3a5c8271049 0x1fec3d8471f904e 0x1d463fd87da8e9f 0x1c8a38dc7fb0e35) (w 0x1fec24047238ff6 0x1e0e42087828903 0x1ca2393c8410e4d 0x20dc3d647299082)) (q (w 0x1cae41b872a8f5b 0x1d8a3b9c79d0ee5 0x1e7401747638f3a 0x1e7641c87e2805f) (w 0x1c423b2c8390ec9 0x20ec3c347119072 0x1be641d86f88f0f 0x1e923d7c83b0f6d))))) (q (q (q (q (w 0x206c37f47a5906a 0x1ec63f687ea8dff 0x202006c7ed0019 0x1e3c38c40818fda) (w 0x1d0e3c787428e33 0x1c123c6c78f0f19 0xce401047058f1e 0xcce19980208673)) (q (w 0x821c6c38d0041 0xe640104337866e 0xca619480208733 0x8219ac3350041) (w 0x21b40104397872e 0x1ede49580208f1f 0x823edc92d0041 0x237401047df924e))) (q (q (w 0x1fae46080208fc7 0x823f6c9490041 0x228c01047fb927a 0x206e4a080209027) (w 0x82412c9350041 0x25140104827921e 0x8649c8020905f 0xe7200ec01d0739)) (q (w 0x7c1ce4015802a 0xe76438839c803f 0xd821afc32d06bd 0xcb41b14361865a) (w 0xd7e1e2835e86c7 0xd8a1b0c3c506c1 0x21ec3ed4363878a 0xd9e1e683668fb7)))) (q (q (q (w 0xd5a1b2c3cd06c9 0x21bc1944357879a 0xcd602883348653 0x1eda020c0410f1d) (w 0x21ec1ce478f90f2 0x1ede43a87de873b 0x1faa3efc8630fc5 0x225c3f647e390be)) (q (w 0x1fb644587fa8fd7 0x206a3fdc85b1025 0x220c4124813911e 0x209643f89309037) (w 0x20ba413c86b104d 0x221c010482f9126 0x20c633d8b6c8043 0x2c623bac2770ee9))) (q (q (w 0x59412a483388d6 0x8843ed809484ab 0xccc2194835843a 0x20e600e8824906f) (w 0x167a095c12b072d 0xb0a2cdc59b0cb6 0x4ae1cb812b0512 0xb0a41dc6650865)) (q (w 0x121c0958841850e 0x12bc34d87b88257 0x213635b86af093a 0x2762436c5e3119d) (w 0x12c01f486f8512 0xedc219404b86aa 0xee421948718776 0x92e4388ba50496))))))) (q (q (q (q (q (q (w 0x21c61448287072d 0xd9a43fc5490ccd 0x228e22784510d0e 0x23061448125057d) (w 0x23761448ba30039 0x243e29b86dd0a5d 0x165a493c2e513f1 0x1c6a495c6830c42)) (q (w 0xad2496c06507be 0x7c410882a70c8a 0x3445a6493184ee 0x1740898111125a) (w 0xa9a496c95d125e 0x74410249358cea 0x174496893983da 0x1cd43ae8931129e))) (q (q (w 0x1e543cc89d50f02 0xbdc58e81930f22 0x22ac4648917059a 0x75c106493d91ca) (w 0x26a42d1897d1283 0x11ac4bd86f10d2e 0x25fc4a7867f00ba 0x64c3ca89db0eba)) (q (w 0xb3413b82f7163a 0x232449e8917128b 0x1c6a49ec8e51156 0x2d324a4c06507ba) (w 0x44406889491272 0x253c4bd805d160a 0x1d744bc893108e2 0x2d4c4ea87810e6a)))) (q (q (q (w 0x64c3c887950f32 0x257449782f7163a 0x245c4a4c459059a 0x260445588e5127a) (w 0x18e249ec8ff1192 0x191c39349db8bce 0x7b40e88213054e 0x23e44988277169a)) (q (w 0x164492894b11be 0x434089805500ba 0x1e544ea87810e6a 0x1c9e19087910f26) (w 0x1741938af70225 0x1c9e39382f711f2 0x1ef24fcc0d30326 0x193c35384130956))) (q (q (w 0xacc15a847f0c7a 0x9dc3828b4d0422 0x1a5a159c0eb01a6 0x199c37583670b22) (w 0xa141fe88d508a6 0x6bc10987e3157a 0x15c02d86810566 0x43408988cb01ce)) (q (w 0x1e044df87351686 0x1e443c9879513aa 0xbdc58e80d30326 0x22fc46188d304ee) (w 0x22e445d88c510ba 0xb4c46b405793f2 0x15e02b847f8592 0x15e4255c3b700c1))))) (q (q (q (q (w 0x16e42a386a78af6 0x73c0eb88b11633 0x2bc445985b7041a 0x1e443ca89d50eba) (w 0xb1c17b805d063e 0x227444c88a504ee 0x262202bc0571136 0x22725b6c67f0d02)) (q (w 0x2e9623f889b058e 0xf4c2d189db12a9 0x1bc429b86971352 0x25644a9895716da) (w 0x119c22e84690eea 0x64c19387970e96 0x2eee23488f913b7 0x2eee5dd846911bd))) (q (q (w 0x2eec5dec4691185 0x2efc23488a4977f 0x15e49e8ba500ae 0x27de1e289f706c5) (w 0x1c7a5e0c6811231 0x1cb41bc89f700ca 0x2f0e13b893115e2 0x2f0c5e2c2a30415)) (q (w 0x174386804501de 0x2f0c08b816e978f 0x5be39683790092 0x27dc33c81f30555) (w 0x25c0b783030602 0x12436083b307ce 0xf4c2708379178e 0x168c13b85370a62)))) (q (q (q (w 0x1cc43c089d50e6a 0x17408987370e5a 0x744104416f81a6 0x128c58f4bc383da) (w 0x1cd43fa816f1236 0x17434b80d30226 0xaca0b7cbc11222 0xace022890d1226)) (q (w 0x19c1a181d5005d 0x1d8c4df8bc30566 0x27dc1bc87b30f56 0x27543c0893115e2) (w 0x11402e827701a6 0x2d340f8820a805f 0xdec19683c50686 0x1d643d48bc306f2))) (q (q (w 0x1d74411406780ba 0x175c10586390567 0x19c01782a30d82 0xbe1e9805d0b46) (w 0x1d2c36085d70c71 0xf4c017810f0e6e 0x6240c8891b0a6e 0x244402e816f032a)) (q (w 0x34c5e086970b46 0x19e39a8b56805f 0x654582816f87b6 0x1bc4488891b0946) (w 0x1b944914b5781a6 0x2d7633e8b5c9783 0xbd40f984e11782 0x2d0c55b82ab1062)))))) (q (q (q (q (q (w 0x19ec13b89d50fa6 0x1744884bc181e6 0x2f04398810f178f 0x2d5c0178bc181e6) (w 0x1d44220402f81a6 0xbc4904bc98efa 0x2ada5e5c8f3113e 0x2d325e6c10f149a)) (q (w 0xb3444f4bcf83da 0x2f465e588f3059b 0x24425e9c6f11235 0x236445e8bd108d2) (w 0x47202bc93d00ae 0x11f418b4bd18e7e 0xadc36a8213062f 0x9dc33a86a5157a))) (q (q (w 0x147424984f697ab 0x1bf41ee87e70a3e 0x24e43f3c0ef169a 0x3540778bd51273) (w 0x6743938111019e 0x24c44568471115e 0x1cd43ae87f91686 0x1e644ea8781145e)) (q (w 0x17418f87910f2a 0x2284452827705ee 0x27e444e8859114e 0x2d4a5ebcba508b2) (w 0x18ec5c24bd9833a 0x27341808930970b 0x147c032836d1786 0x1c343fa81470822)))) (q (q (q (w 0x27543c08747137e 0x1cc439987370e6a 0x244c488805d160a 0x128c0698869121a) (w 0x2464238891b032a 0x34c22c8bc108b2 0xc045ab89208603 0x19f4372430188b2)) (q (w 0x23cc180889e86db 0x13c2166c8f3059a 0x138428c43018fd2 0x2f060f88bce939b) (w 0x15c49e8bd70599 0x11645d289f89787 0x2f0c46c8bcf9136 0x10425e1c057127a))) (q (q (w 0x2334251851f06de 0x44c46584711186 0x26fc39a87f91686 0x1e4c3ca879913aa) (w 0xbdc0c98b1d0f22 0x2f6e069827708b2 0x2f0c45d8899117a 0x20e202bc93d00ae)) (q (w 0x11ac5794839803e 0x253c1ad8bc380ba 0x1b5407384e1089e 0x260c33a86a5156e) (w 0x1b1437886eb12f6 0x28bc3d68b4312f2 0x2c743c8879513aa 0x22ac13b82f705da))))) (q (q (q (q (w 0x1b125eec8ff1302 0x2f864ac8bdf85da 0x104c07384e11569 0x119c2518b0f0a32) (w 0x34c4a8868f12a6 0x2f0449a4ab58326 0x2f8e49b8965132a 0xcac5e08b85054d)) (q (w 0x128c28f84110786 0x43402a805917c6 0x2ad25c2c0d30226 0x1fe43c989bf0de2) (w 0x2d0c5788b6d0f32 0x2c1c13b879113aa 0xbdc58e87950e6a 0x256455ac0d30326))) (q (q (w 0x1e5439a8b0717c2 0xbdc0698193163a 0x7c00e87fa97c7 0xd6c02e8af297cb) (w 0x39c270844f114a 0x2d0c55b86d5115a 0x1e544ea8a2f0f5a 0x19d435283250f22)) (q (w 0x22bc45b819d08ce 0xbb436286f10dd6 0x9dc17b8be3116a 0x7c00e88f697c7) (w 0x1cd458288f897cf 0x242c17f83250f2a 0x1b1437886eb1206 0x2424069819305da)))) (q (q (q (w 0x2f765ee8be3113a 0x17140f6811b0711 0xa9c15b86d304a6 0x269433a86a5157a) (w 0x28bc3fc897b1306 0x1bc437589d50f02 0x2c7436287910f32 0xbdc17682c90326)) (q (w 0x25744c088ab04ee 0x94e11888ff125e 0x26fc39a87f91709 0x1e4c3ca879913aa) (w 0x9dc0c98b1d0f22 0x1a4c5ef4b8585ee 0x1cd4583895897c7 0xbdc1908be98f2a))) (q (q (w 0x242406982c90326 0x11641298be3116a 0x2f04153425397ba 0xc1433a8277156e) (w 0x119c0b78b2a97bb 0x27e20b7c1950946 0x2f8e5eb89db93b6 0x2e94431886710b6)) (q (w 0x1b1242dc93d00ae 0x73c4dc486385de 0x2fae4ea8af0927b 0x32c3c08a3102b5) (w 0x11ac18f87270f22 0x253c163819d0d4a 0x9dc472897b1306 0x1e0c3c94a3185ee))))))))) (q (q (q (q (q (q (q (q (w 0x2fb6163831f056e 0x16dc5888b150419 0x282c4744bef80ba 0xf842784bf195fe) (w 0x1f9402c81990e3e 0x18c3a0873d0e42 0x45423e815d023a 0xf24352813317da)) (q (w 0x2fd6205851e97e7 0x16dc1ed8b0706f6 0x11325fbc46700ba 0x2fdc47c4bf98cc2) (w 0x1e6439a87ad0ff2 0xbfc5fdc3250f2a 0x2ff6481890b033a 0x2fda5ffc6910d89))) (q (q (w 0x1f7a600c7ad0ff2 0x2fca601c01d003e 0x1b4c36a80eb01de 0x19d43528ab715ce) (w 0xb1c49882771686 0x2fdc4ad4bf385ee 0x260c4ca819d180b 0x30260ce8bf6980f)) (q (w 0x2fcc46f8a3111d2 0x1cd43d687f9180e 0x1e644ea8781145e 0x2fc43c887950f2e) (w 0xbdc36286f10dd6 0x6745fd4a3185de 0x218c3788bf39206 0xbfc555890a97f7)))) (q (q (q (w 0x28c447f82ef17f6 0x22ba42dc85b1463 0x276e5d2897b13b6 0x22ac4a789451259) (w 0x25164508bd4925b 0x276c496846713f1 0x24c43ca87350f32 0x1e443c08ba513aa)) (q (w 0x2fee0c982f715fe 0x2f5c4a44c078a62 0x3bc2708945180e 0x2b9c36a821301d6) (w 0x19d43528abd156e 0x1e044ea8277174a 0xbdc57f8791145e 0x14dc1e98638980f))) (q (q (w 0x1f9a605c5a30bae 0x229c45088a508ce 0x7b40758bfb125a 0x1cd457382a70552) (w 0x2d0c3cc87f90f2a 0x2e944ea893104ee 0xbdc57f87910f02 0x22923f3c9db033a)) (q (w 0x2fec4968c0d97ee 0x1f9c32282b50426 0x1eb439a89db033a 0x9dc3cc87f90f2a) (w 0x1e045d289d51262 0x302c17b8aff0f22 0x2db43cb874b0d2e 0x1e444ea8af11686))))) (q (q (q (q (w 0x1b0417b827715fe 0x252445547e7980e 0x1f9e3f3892d97ae 0x1c9e0698bbb0e4d) (w 0x226c4728193179e 0x216c0118ba50fce 0x3bc5fd89448fcf 0x2adc573821301d6)) (q (w 0x1e045d28675157a 0x2fc43c889d5145e 0x84e17b82770de2 0x84c45b8ab51305) (w 0x2eea109c92d0dd6 0x226c4728b85179e 0x1bac3788ba50426 0x84e42d80230fce))) (q (q (w 0x23fc0c98bd70e4d 0x2e94109889d11ae 0x94e12982139462 0x1c9e0068767042d) (w 0x1cd43d687f91819 0x67419287950f32 0x13841ad844e8fcf 0x28bc3d686d515e6)) (q (w 0x1e443ca805d08d6 0x25e40ce8325129e 0x1a442cc485b92f6 0x26144c884510cc2) (w 0x2eaa496cb6d0de2 0x7c19b49458b6a 0x114402883fb07fa 0xf6451d4949889e)))) (q (q (q (w 0x16cc31c8ac513b7 0x184c4a48933130e 0x175c2fd86030bfe 0x139436383c916da) (w 0x1b5430784e1125a 0x1e5c517874b0da6 0x11dc278492d8f22 0x28bc4df86d50822)) (q (w 0x1fa41bb87a90f56 0x2f7439089f70686 0x16dc4a4c19901fa 0x254c192805d08d2) (w 0x2bc45a1893712ca 0x2adc0778ae70d4a 0xbdc33a82a703e2 0x216c4968a0b04ee))) (q (q (w 0x39c07781eb03e2 0x1a9455b82a715ce 0x2bc45a186f10cea 0x301242dc2f704ee) (w 0x1e6439a87ad0ff2 0x24b60ce83250f2a 0xbdc42d8983132a 0x25ea42dc6eb0de2)) (q (w 0xd3c2084a319416 0x17408481070b66 0x7b40d98205040e 0x11f415d82170006) (w 0x6ce13b837f08ee 0x16dc19e83d706f5 0x3cc220836100ba 0x13c43de845d07d6)))))) (q (q (q (q (q (w 0x1d9c3f487a70366 0x20439087250f3e 0xc940c581990e22 0x24dc30d86170c26) (w 0x1a9433a82f7110a 0x3ac086434f8792 0xd3a55ac11d0166 0x1a9436986d51416)) (q (w 0x26521a7c2f70cea 0x2144518834f1416 0x1c3439687510f22 0x27545068783137e) (w 0xbdc3bb877b0efa 0x113c0738ab6869f 0x258c1e783cd12ee 0x8c41a78b4310b6))) (q (q (w 0x1bc417b827705e2 0x5821a7c6930dd6 0xd3c037885b81ba 0x2ff21a7c2f10d8a) (w 0x23fc36286f10dd6 0x84c12982f1069e 0x27543c88a0a8427 0xcf41bd425385ee)) (q (w 0x11041b0805d0b6e 0x1ef422e83eb01e6 0x1fa43d381b309e2 0x1c84392879f0ece) (w 0x62c0cc87110102 0x186c30b8613064a 0x94c4c9852f07a6 0x1a9436986d509c2)))) (q (q (q (w 0x25c44a188910cea 0x1ddc4df878305ee 0x1d443bd872d0e1a 0x21444ea87910efa) (w 0x282c4c941b3941a 0x1e440d989a10dde 0x1cda0d9c2f713aa 0x1434379434f8e5a)) (q (w 0x25225c2c6cb1463 0x3bc352867505ee 0x11424a4c46900ba 0x138406581cf16b2) (w 0x1d7436a8b07041a 0x1e443ca8a2f0e6a 0x2e142db8949064a 0x39c0f8895900ba))) (q (q (w 0x19d43528ab7054e 0x262c4b889431122 0x9dc5788b4316da 0x2fdc4ac4b8585ee) (w 0x1cd43d687f91757 0x67419287950f32 0x1bbc5e7c9931777 0xbdc0d98b851342)) (q (w 0x6ce34982eb0462 0x64c0698be91639 0xbdc0d98b85916a 0x264c27085308367) (w 0x19d435282530daa 0x2f5e506885105ee 0x138427e88311315 0x268450589930a62))))) (q (q (q (q (w 0x27543a8879117ae 0xc925ebc2f70efa 0xa9c0f889490f36 0x2d0c33a86a5156e) (w 0x1e6e17b827715e2 0x13843cd84fd1341 0xd0459189930a62 0x1a5c4d485a31332)) (q (w 0x2db44ce805d08d2 0x2d0c578898b17c2 0x25c44a1889117ae 0x1e6e0d982f704ee) (w 0x584036807107cd 0x43c27080cb0a66 0x2564079883100ba 0x94c4c984711316))) (q (q (w 0x26043be8af90ea2 0x29e2129c45905d6 0xd044cc85b903ca 0x16dc59149498676) (w 0x16d41bb4a7980ba 0x264c4a48a789647 0x262c4ce847112b2 0x11641298b4315e2)) (q (w 0x6cc17b82770f36 0xbdc4c08b851302 0x2f5403c8bdc8367 0x26040ce8baa84a7) (w 0x1fe43ca87ad0e6a 0x1e6e17b8aff0f32 0x47427887430fdd 0x1b5407580ef08fa)))) (q (q (q (w 0x19d43528ab717da 0x1e6c4c986ef1342 0x1e444ea8b43145e 0x1e6e17b827715fe) (w 0x75c4ac85e71621 0x26043cd89a91332 0x2bc44ce87931006 0x9dc57f879113aa)) (q (w 0x24e23cdc13305ee 0x44c07580d504a6 0x264c02e819d0222 0x1e6c22c847112b2) (w 0x250c44889810266 0x1d7439a8a2f12e2 0x24c43cc87f90f2a 0x2d0c4c58781058e))) (q (q (w 0x9dc57f879113aa 0x2f8c45a425385ee 0x6cc47782c704a6 0x6ce10989811212) (w 0x186c1538a0f0da5 0x1c72109c67503e2 0x6340cd82dd0f0e 0x127c28f4253832a)) (q (w 0x184c390870107c2 0x1b5436984eb09ca 0x1df450687f910a2 0x44c1a78af28f0f) (w 0x15406a8911069f 0xd8c07581ed0dfa 0x2d0c5788ab7054e 0x1e243c587a50f0e))))))) (q (q (q (q (q (q (w 0x119c489890d10d2 0x9dc35282130cea 0x1e245ab82dc8f13 0x119c489886904a6) (w 0x248c352821317a6 0x1a129c2770dd6 0x1b54369847d0b8a 0x1e0c42882b7157a)) (q (w 0x1e3528777141a 0xadc36a847d0239 0x2bcc3d48781145e 0xd8c07581031222) (w 0x1c5a18af1156e 0x1c943a087670f4e 0x6340cd87210102 0x19d44898869032a))) (q (q (w 0x1e13b86a50426 0x1b540b5847d1569 0x2be44288741056e 0x1df450687870f06) (w 0x19d423382770eee 0x3541a742dd8d4a 0x3bc2338bdd13ee 0x2eb21a7c05d156e)) (q (w 0x1e0438f82b700c6 0x2823c3c7310e6e 0x45403182b70f06 0x2c1c065815b02c2) (w 0x1741ed834f0f0e 0xb745a18af11222 0x244c4868869113e 0x2d5c13b86a50426)))) (q (q (q (w 0x119c4918253000e 0x2f7c48b8bd30dd6 0x2a72003c23105da 0x1e5ef80070dd6) (w 0x18e4050c5b71221 0x144430987bd0bda 0x214436a86d309ca 0x24343bd8a0d0e96)) (q (w 0x1d8c3d942539226 0x16dc579820d05bb 0x27dc08181d51222 0x2d0c5788ab717ba) (w 0x6340cd872504a6 0x19d4489890d10d2 0x94e13b86a50426 0x2be43fc8bf71221))) (q (q (w 0x17b63bd877d0e5a 0x127c06a8613136d 0x147c58386d30926 0x119c3fb873710a6) (w 0x8cc31c478787b6 0x1c343a5871f041a 0x16dc1ed834f0f0e 0x3ac0f6891100ba)) (q (w 0x2d0c5788ab7054e 0x1a9410982530bda 0x236423389230cea 0x245c434890d1226) (w 0x94e13b8bd30dd6 0x7c00e8015104d 0x24442348bca869f 0x1b1416282ef059a))))) (q (q (q (q (w 0x1c129891711b2 0xbe234802e84a7 0x24422f6c6eb1245 0xbbc44f82cd005e) (w 0x1b14162891711b2 0x1c12983050bda 0xbe1f78412800f 0x8e2129c0151805)) (q (w 0x3ac05b406580ca 0x15410440b787de 0x1e0d98006859b 0x1c7e02e85b70419) (w 0x1e1e02c819b0225 0x1e2627284eb1475 0x85c3cdc11d0575 0x20439087670e82))) (q (q (w 0x1fbe23488f8842f 0x23ca498c01517cd 0x2142003c1b3000e 0x14ec2c549398f5a) (w 0x2ad63d688229293 0x19e40f985a91291 0x1c0c3d283609293 0x13cc3ce874c96af)) (q (w 0x11dc02c81670342 0x104c087810d1062 0x1df44df8af90ea2 0x3cc1f5845d0eee) (w 0x6cc00389208e9b 0x19c430b86d2800f 0x1e763398a948367 0x165c19d835b06e1)))) (q (q (q (w 0x18dc2eb860f0aee 0x151c396874b0c72 0x2e1630987ae952b 0xbe418f884b0365) (w 0x183c3184bab8d4a 0x1ef25e5c5d7175b 0x29525e9c493093e 0x2eb252ac5e707b6)) (q (w 0x10f25eac6e30e96 0x18a25ebc6d1140e 0x2f7e2cb859d04d6 0x1e543d687351811) (w 0x6ca5f0c7990ff2 0x4c0724be38d4a 0x16e42bc4be78036 0x75c4734be98a8e))) (q (q (w 0x1a943ce4bed930e 0x34c251841297e3 0x1fe44144bfb88ce 0x292e525863097fb) (w 0x208c41487131801 0x30061ed86371056 0x10fc601c7d30e61 0x30161f58467161e)) (q (w 0xc92603c7f90a31 0x22ba604c19d17c2 0x157a605c19d0326 0xbe43ce4c0d83ae) (w 0x26fc5844c0f8d4a 0x200c3d54c118e66 0x128c6088b2a9827 0x185c6004c1581a6)))))) (q (q (q (q (q (w 0x168c2dc88f9120e 0x114021810e982f 0x2f9600a8be49833 0xd3a60dcb111221) (w 0x183c371434f922a 0xbe458e4c1d85ea 0x20e600a8838983f 0x18c2610c5f70d8d)) (q (w 0x2141384c239466 0x7ac2cc408f811e 0x30962af82070a72 0x18c2184c3090da9) (w 0x1b5a613c6130bb2 0x157a288c6370a22 0x1b42614c5d90a7a 0x2e02615c6170ce2))) (q (q (w 0x2f841934c2d8b6e 0xbe45f14be1833a 0x7c00e87e2985f 0x1d543a04c31802a) (w 0x6dc23e811d03ee 0x1b4c07580ef04ae 0x2af415b8c2f0daa 0x1e045178ab7054e)) (q (w 0x9dc190879113aa 0x1d56352867505ee 0x19d407984e71809 0x171404d87889867) (w 0x51c4d2851f04ae 0xa9c55e86d50da6 0x1e0451787470ff2 0x1e443c9879913aa)))) (q (q (q (w 0xb2406984a3163a 0x67423382f704ee 0x2c3a4d2c6a50cea 0x1b1a587cab7149a) (w 0x183c2cc4c358bfe 0x14e40f588d1186f 0x1da41538c2f0da6 0x10543e389d5145e)) (q (w 0x1a9433a82f704ee 0xdc449c86d49873 0x114c228835b09c2 0xd042d88c3907d2) (w 0x232c07388c307b6 0x119c17b8c33161e 0x1b1a49cc6a50cea 0x1f8c142829d048a))) (q (q (w 0xbbc0b08a7f00de 0x19b40658938961f 0x22e461a88cf161e 0xb1c34486930d22) (w 0x269444c875505de 0x22f446688d5033a 0x217446286f10dd6 0x231c6184939917e)) (q (w 0x30c64318898961f 0x138429889a51199 0x2c743c88a2f0daa 0x19d43528c3117b6) (w 0x24e445f885d118a 0xcec01f49a585ee 0x30c60a3841100c6 0x30c42518bb31199))))) (q (q (q (q (w 0x2d0c08988cb00a6 0x27543a389bf0e6a 0x1e4c3ca8295052e 0x34c58e8bbf0f22) (w 0x15c44c8bdb0326 0x1b1416282ed05de 0x22f417b89a511aa 0x232446982771272)) (q (w 0x1e003885f1176 0x30a42b383470f5d 0xc1c30d86d280a7 0xf645c240578d4a) (w 0xc22183c6390c62 0x1c6a184c6a509d6 0x1da21a3c05907c2 0x1b4249cc32f0662))) (q (q (w 0x6824d2c3c9078e 0x59c36a41a1973a 0x66c1a3416582ca 0xfb423b8412868f) (w 0x62c0b6810c970b 0x2efe0cc8324973b 0x2f6e37c87e509e1 0x30c6197832b0829)) (q (w 0x12ce38087e10965 0x1f8620983a90829 0xb41064c338f5e 0xf1c28e402d80aa) (w 0xce43334c398786 0xbbc44d4c3b866e 0xe842084c3d85da 0xf2431b4c3f8746)))) (q (q (q (w 0xbbc44f4c418786 0x11402181109887 0x311e2498518988b 0x2bfa624c2771271) (w 0x18543dc4c4b85f2 0x185637c86fd0e3a 0x9e10380270415 0x2e1420987e10965)) (q (w 0x77457e801e8967 0xb240cb8320989b 0xc1c1f0871c989f 0x73c10343078c72) (w 0x6640894c5183d6 0x37447b4c5380b2 0x74c2af4c5581ae 0xc34185871c98af))) (q (q (w 0x316e17a86e298b3 0x20ba41cc95f1071 0x25cc00f8015003a 0x95c3df83e298bb) (w 0x10523dfc6310c72 0x1ef438283ef019e 0x17662f285d90ab6 0x30a402985e50f5d)) (q (w 0xc0e18182a880a7 0x82a628cc510b31 0x83262fc20d0362 0x15f2630c05503b2) (w 0x6643814c638a96 0x319e0f882a698cb 0x31a61538bc10551 0x31ae0e881ed040d)))))))) (q (q (q (q (q (q (q (w 0x1bf4581c0551605 0xfec3334c6d98d6 0x24ec4448a3a98df 0x236c51d4c7192d2) (w 0x28ea639c8e110c2 0x315a60ccc191862 0xcac2074c578a7e 0x17a43564c75865e)) (q (w 0x6ec15d4c778952 0x37401042bb8ed2 0xada63cc8af01ae 0x1eec258416982d2) (w 0x1eee2e886e88963 0x31ee0c680ef0221 0x28ea63ec199064d 0x28ea63fc885126e))) (q (q (w 0x103a640c895128e 0x9dc5784c8387da 0xd2c0ec8b0c990b 0x582643c803137e) (w 0xa0c62a88f700de 0x34c14e889d050a 0x228451d4c898196 0x14fc37e4c8b90b2)) (q (w 0x3743c74c8d8f72 0x3bc1814c8f81ae 0x9dc57d430384ee 0x1e6e2e2879a95f7) (w 0x1da2648c53d0ab9 0xb445004c938aae 0xfbc3944c958d3e 0x35c412427f84fe)))) (q (q (q (w 0xa641274c9781ba 0x326e1b183789933 0x327645980d71025 0x104263fc96518fd) (w 0x2b6a64fc8430f96 0x2f8a650c69f0596 0x9dc1828af1141e 0x19ac25089e69947)) (q (w 0x32962338b5493cf 0x1ab41bd87ad1085 0x329e33584a107b6 0x9dc5f88a0f1685) (w 0xd046534bf1860a 0x119c2f185b300ba 0xf6c0ca8a60994f 0x6240a04ca988d2))) (q (q (w 0x170c3b44117822e 0xf840cd8a609957 0x11745c54a6188ce 0x325441f8ca89717) (w 0x1cb43e64ca98cd6 0x310455a8378995b 0x1ab2657c3c3078a 0x19ac23384a1193e)) (q (w 0xbac06b829c993f 0x287e22e8a1e9963 0x327645980dd1939 0x6fc5f484ab0af5) (w 0x165c31281fb0026 0x12ae33f85470b3a 0xaaa659c7510ef9 0x17ac5a34cb59792))))) (q (q (q (q (w 0x1bbc2388bb2968f 0x32de2dc84aa9767 0x32e60698193160d 0x170408e87430f79) (w 0xadc05a82b5056e 0x1574329840e8b83 0x32f61a085b51977 0x1f2620a87c9021d)) (q (w 0x32fe34084710d2d 0x165c660c26b03f5 0x3032661c67f0b3a 0x73c1024cc58be2) (w 0x19a42f18ca0998f 0x19cc27386d09943 0x332e65388f89993 0x297a666cbe111f1))) (q (q (w 0x193c47c89ad07b6 0x19ac2aa85e31996 0x23fc25084670b46 0x297e39a87f4935b) (w 0x32241ed8067160d 0x26b448281e511f2 0x333416282d511ae 0x23fc23384a1033a)) (q (w 0xbfc33a86d480cf 0x240427e890b0d32 0x13843e98a2f1062 0x1740f9820a935b) (w 0x24142dc88f9120e 0x1d6440f86390bc6 0x14c429b83d3135a 0x32262d186910d2a)))) (q (q (q (w 0x3b407881ef0c29 0x161c1a1833d07be 0xddc1bc8b830b16 0x1743d987dd102e) (w 0x18c20f7c35d08d2 0x240a19ecac1146a 0x19e47f80671912 0x16243078c5b054d)) (q (w 0x18ba51ac67903e6 0xdea644c6d11466 0xd04326855d1826 0x17433585e3194e) (w 0x23ca653c3db08d2 0x291c35b406780ce 0x119c3eb88309997 0x1a6c34e87bc8faf))) (q (q (w 0x19842184ccd8d5a 0x334627e8a04999f 0x2d7c3ac864317d5 0x1be25f5c1d715c2) (w 0x2d7a669c27904f6 0x73266ac1d70bce 0x19443694cd78456 0x154068811299b3)) (q (w 0x337601d835899b7 0x1dea66fc42d085e 0x5cc07b4ce18e5e 0x25640b788d299c7) (w 0x334c17e871c99cb 0x1645a682ab055a 0x277438681f50416 0x19e4398873713aa)))))) (q (q (q (q (q (w 0x16042dd4ce783e6 0x3b42a081ee99d3 0x1f845c1849b0686 0xfac1ae8b8b143e) (w 0x1c4c23480d30cee 0x1ccc4df87310fa6 0x1624397879681db 0x19c40f982ff064a)) (q (w 0x126e525855c83df 0x15065a18cb31061 0x20bc383c2870e0d 0x1cd40894a4b9182) (w 0x1a042378a049967 0x33b64ea82a699d7 0x33be19189e50d5d 0x1d2c3cb4cf18bd6))) (q (q (w 0x33d6191863919e7 0x242c5c782ff0da9 0x18f431d867d0d02 0x10cc2ba86c699ef) (w 0x24045c78bae99f3 0x24c267dc6410c76 0x19942174cfd899a 0x15f42a4893099ff)) (q (w 0x340647e86bf099a 0x17dc361868910fd 0x33e425d84cd1262 0x23dc1fc828511fa) (w 0x33e614a81e703c2 0x16bc598cb31064d 0x340e47c819d00ba 0x1c7c3ae8795064d)))) (q (q (q (w 0x297444e88f90326 0x228a682c1cf08e6 0x10c2683c0e709c2 0x151c661456d8ada) (w 0x11bc6818365120e 0x28bc67b856d0d2a 0x240c0ce83270f22 0x242447982d51a0a)) (q (w 0x23dc14283f919f2 0x7940f088bb11ae 0x15b643381cf03ce 0x241c67bc5470b39) (w 0x275415581eb03e6 0x22ec02e81110e62 0x190c31d868d0d2a 0xd9447c819d08b2))) (q (q (w 0x11bc48080f310ce 0xd5447b4cf991e6 0x199414282830862 0x1acc56482aa9a07) (w 0x3cc484890703e6 0x240468085b90bae 0xfd4242857b0afa 0x10d42188ccf0922)) (q (w 0x22ec321863d0c76 0x33e4681829d058a 0x1eec0e64d018ada 0x10fc17a81eb09c2) (w 0x1f4c5a182ab19f6 0x3cc088873113aa 0xfd41fb8901003e 0x190431d88fd0cba))))) (q (q (q (q (w 0x2dd448347bb8c86 0xaac17f81f31216 0x44439889d50552 0x26a2682c6430c76) (w 0x1a043334d098de6 0x1eec68280f31202 0x340c479819d0a96 0x23e402e846b06a2)) (q (w 0x240c67c88bb1a02 0x5f409747bb8ada 0x24040a884871146 0x219c07380f313b2) (w 0x19f451e412f87f2 0xbfc0f9890b120e 0x1cc44ea82a90556 0xfe4217812f0222))) (q (q (w 0x11ac02e87bb11ee 0xa74680835511f2 0x23cc45d819d1a06 0x190c31d890319f2) (w 0x273c105412f8ada 0x241c0f98a2102a3 0x15242bc8be90b46 0xbcc44e89310bf2)) (q (w 0x10bc52b8a5d096a 0xb14479847311fa 0x1eee47c805d06a2 0x18ec0f9835d1969) (w 0x2fa24e7c6430c82 0x273c48385b9147e 0xd9449880f308c6 0x19741fa83f71202)))) (q (q (q (w 0xd4447c87bb0cc2 0x22ec681829d11fa 0x219c2b6812f08e6 0xbcc2fc89308f77) (w 0x131425a84c10afa 0x1eec56c8435199e 0x4bc2398d03053a 0x24c2097c8fd0ada)) (q (w 0x15b647e85f70bfa 0xc9a3ddc01101ed 0x16c431c89d999e6 0x175c479819d07b6) (w 0x240c36286c1058a 0x2414334890914ae 0x28f621388f9025e 0x23cc4858b8f1425))) (q (q (w 0x19a448486eb1427 0x11bc480812f120a 0x242452b8a3d147f 0x28f609789050cd2) (w 0x147c65ac72d0fed 0x1740ce846b06f6 0x33e61ed88bb11e6 0x33e253cc46b14f1)) (q (w 0x28f421784910b62 0x242452b890311f2 0xcec09789050cd2 0x33ec17a8b9a947b) (w 0x28fc4ea87d31686 0x273c08889070e62 0x240422c864301e6 0x134444e819508de))))))) (q (q (q (q (q (w 0x13344988a571206 0x242447e8ad30866 0x17409789050cd2 0x273e51e843111f2) (w 0x242452b867d1425 0x240409789050cd2 0x273c51e843108de 0x147c5fe8638939f)) (q (w 0x273e4e788ba9427 0x44251ecc231991 0x8343b08af901e6 0x65c47c85b500ba) (w 0x2b6421a890308b2 0x8345018110947f 0x2ff62da805d1407 0x3cc67cc46111f2))) (q (q (w 0x64c17688d703ae 0x19a448482ef113a 0x1d8c38f88f899f7 0x168c2b08d019016) (w 0x1bc436086970bae 0xcec20e8cfb1206 0x240432e863f147e 0x75c177889d07ea)) (q (w 0x273c47982ed11ae 0x241445d86691212 0x17447c4a3f825e 0x11842d18a0319f7) (w 0x106c35e89030d2e 0x75c0c98a3f0986 0xbb417788d7113a 0x19a448488f30cba)))) (q (q (q (w 0xfd448080f31176 0x106e0978905139e 0x22ec479819d19f1 0x73c1fa890101e6) (w 0x273c332841b053a 0x1b124e7c12f120a 0x33e62618a3f8de2 0x242420d89cf1206)) (q (w 0x4be09789050cd2 0x1b1436184b70ad9 0x273e3ca831c8837 0xbfc270836d1215) (w 0x1f4c5a1883105ea 0x3cc086873113aa 0x190c65f890108ba 0x2274479819301a6))) (q (q (w 0x2414378841b05de 0xdb633589090cda 0x2c5c0ea81d119cd 0x241c47c84691972) (w 0x64c1b685a30b72 0x219447a88fb01a6 0xbb446b88f30c7e 0x22ec20d82ef113a)) (q (w 0x241433589090de2 0xdb609788ff0cda 0x242c480835d15ad 0x2b5e1ed867d0d02) (w 0x183c673c6eb0dc5 0x305c60082f51216 0x11940ce8c0915ae 0x168c2dc890711f2))))) (w 0x23cc1b689030c82 0x19ac484866d120a 0x56bc12f11fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,990908478737612924),(6,14942159955973048942596),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1008895386771816544),(19,1333122667058085893),(22,1333122668937158661),(23,102762974726248130400124947),(32,89070240825351),(37,69218862224584632934957189),(41,65305546117986417163236324783140913188),(43,1720444884563222575),(47,1122436),(48,116561924366468),(50,90673421238057828436123665),(51,576946557049323257460460830761),(64,14942214005766452543494),(71,1450143),(80,7046955049),(91,15237393438341951815699),(118,3133412608693857115653157280271954743100940294),(122,103374594995274042564943903),(123,10604437650),(124,14362534034),(125,14362591383),(139,85837127663796649277497364),(149,66801232054392092378579076),(151,959368985144369210),(168,1445712657742348296),(178,14093884496544901898271),(180,777463219196383572383053897751),(183,436895897998401565),(188,1269911),(208,1947304459941199242945950717706246),(212,15033704604),(214,13209264942486424920105),(217,1720444884832018494),(218,10773348927049614794756),(222,124825206662251983023669283),(237,121506639339669),(247,314470019275912684100320043040),(250,1612345848116297775),(251,10847144907794660253730),(253,11678310562),(254,15436464295),(257,958536),(265,4686022467964981600297),(267,15768827496442123310264593983873584913044992463107832351424518),(293,527425932905113608858195280020),(297,8634058124478226202668),(298,49183545452349638165994009288706891782),(319,1032478869355459468289701797907),(345,3023145),(349,562198644826971060146155781478788217724954),(358,10920940888539839889413),(366,2695465),(384,14757827656764711682078),(385,170432221634591),(387,500916747792812261799893425865210026246150),(388,14093884494344469569567),(394,17047216314),(395,1926992330709070757955680296026116),(404,89070240825411),(409,887298196832829572),(410,109412279795844),(411,950348591616016516),(412,1022406185653944452),(414,38388006981260940847939644),(419,1932097569207492620),(422,11953868503918762827780),(423,128657491853376),(427,16577519750),(428,125358017388676),(431,179226167279687),(432,179227241021511),(433,179227241136199),(434,14362927238),(435,15436669062),(436,1076457628526428294),(438,1013412180672815162),(452,2150158270771006118235230364327970),(454,923326993851793540),(459,986377388634980484),(460,1058434982672908420),(462,128657491853447),(497,12396644407632368042000),(498,15034097868),(499,14027423888),(504,103367511445551387431854150),(512,981902380739747986),(515,484618585038254266976980523600410250084373),(520,12544200349672429617172),(524,1540284404713799750),(525,77380587539285586558271546),(551,999917878962077846),(554,1153045214162182304),(575,837764093053476893),(576,129661795582611912733114394),(589,35062907538966403307290692),(597,9408884439714383954118),(600,2150173130585465956269840052797468),(601,31058292597392628380069232249604641961585353654292),(620,1135030266232471708),(623,9076870068535266418886),(625,68311208692245968312369315),(632,12913153249393756520478),(633,12913288357932669026334),(634,12913288357932668993566),(635,12913288357382577635358),(643,1008928926708973726),(644,1144037465621479582),(645,1144036915530088606),(648,945897415875403523769355452449),(672,423386199433396274),(673,19275996696640531701773557191911440404),(674,2150187987981889525463080228667396),(681,1053968771944571042),(694,9335119980317432561722),(696,38387896309803694959345724),(717,1071984270166769830),(736,234973840395912376422046390803157348393671558875545623),(748,31058203384883097094581233867923788404965060427780),(758,141304223744064),(778,151100326310065394000640701755082638671876),(783,13503584176538450182190),(787,131407344877742),(788,139654017663150),(812,130568490055422470280331314),(839,17247936584),(851,8560320698774942154884),(875,1720444884026638398),(876,139653010940059),(890,14351864145614343290884),(891,15952379017738503676527144149050269702),(892,14499438098204019703812),(893,71032730632416633300484259),(894,14647012050793696116740),(895,14794586003383372529668),(896,14794766178158820032578),(897,14610172612439680614406),(898,15089733908562725355524),(899,855787295844180131),(900,4685999976356130570300),(901,2892119),(902,3481897),(903,1265568672647528456),(904,14351918195407746891782),(905,3547417),(906,227054990114866),(908,3350797),(909,15827666720806311919624),(910,14462598659850004201478),(911,162732620193828),(912,14794640053176776130566),(913,129660319644891343849947155),(914,15089787958356128956422),(915,2150098839976533167854894152990724),(916,126035018231867610875183154),(917,127243944051482240049889330),(918,3481929),(919,3481959),(922,3449113),(924,11843246595068828188704),(925,11843246584620313190420),(926,3219739),(929,3350811),(931,3416349),(932,3547421),(933,3481969),(934,51676294206979771213604201679762456596),(935,3514697),(936,3514711),(938,38385793119742474458497052),(942,3449129),(943,71334187369105191335133341),(945,3547433),(946,3186987),(948,124826092412252981700476978),(950,3416365),(951,309516445619203629735683063820),(952,3481901),(953,3547437),(954,3800322045598559969312),(956,1724914395572043808),(959,3547447),(960,3383611),(961,3416379),(962,3547451),(963,10330613578822467092497),(964,21103644608692609047026881621257224198),(966,3350845),(967,89070240825423),(973,3501600854952173199940238378237804597796372498),(974,14093884496543493054526),(976,3252549),(978,3252551),(982,3449161),(983,14499618272979467206722),(984,3318111),(986,14352044320389790793794),(987,89070240825416),(988,14610298737421724516418),(989,10604437637),(990,15053020595190753755202),(991,500913590795172821426545852503259776942086),(996,287228688618555570703380414472),(997,3449173),(999,3514709),(1001,3383639),(1003,3579091739247999885344),(1005,113810326306948),(1007,774708206148550700),(1008,102762974708232082422341652),(1009,89070240825384),(1011,47151686016162544082034716),(1013,1144003375592931454),(1014,1026909785281298532),(1015,102260554768442),(1020,3514721),(1021,729668911339962396),(1023,8449410519962276364451),(1025,3416421),(1026,3449189),(1027,3121509),(1030,3023207),(1032,3449191),(1033,1035916984536039526),(1037,963859390498111574),(1042,954852191243370580),(1043,89070240825408),(1046,2535603293493636200440489587474482),(1047,1134996176338190460),(1048,188022797295701),(1049,3578997148809330720788),(1050,463041867043928677747883294852),(1051,544758000333823975430472908932),(1052,1053962173800874068),(1053,990909029164671124),(1055,3121505),(1056,846779545692692634),(1061,3137857),(1062,8032775075259130370905942308388893),(1069,8117414157133615825029),(1073,140754468700317),(1078,125352715067432),(1079,7859155233203050152083),(1080,986391134744920196),(1087,1108014716319056050),(1105,8191327264458147020934),(1120,855787295844049043),(1134,539804124335263322627856769171),(1147,837758600931737658),(1159,77077323026176458423263392),(1171,71333523232275341860118673),(1173,9408897951063156211910),(1174,76771438561931424862552105),(1176,8634058124478226317370),(1178,1396185707634376742),(1180,15237560108917600051250),(1182,103366038691861),(1184,10920940921525658525704),(1186,812119194395164532798566768648),(1188,1612345298226036777),(1233,106389051204313617468227613),(1234,1720444884832141391),(1235,846844682976075229936818307094),(1236,140752992379096),(1237,886458764233279465124794974249),(1238,1022606482755163025088086286394),(1239,8301962670360853979270),(1240,1004422576154566802),(1241,14020088509751603200059),(1242,1153060608667295957),(1243,2150158270771006118228631549427716),(1244,103366039732245),(1245,12819316881),(1246,1157541660923265108),(1247,3416405),(1248,2793793),(1249,3137889),(1250,3547457),(1251,9076798003793328914582),(1252,3481957),(1253,1582191371073917402547305542893572),(1254,12987512183940916641824),(1255,1891547581784752160),(1256,1053968771944571045),(1257,125355869642899),(1258,3383607),(1259,2629943),(1260,202864257892384),(1261,17614238560735380225211550519596810246),(1262,3383655),(1263,954858789118541908),(1264,1108009767845666994),(1265,3416445),(1266,3121473),(1267,37783433305407044301865020),(1268,2924865),(1269,1715907196317302816),(1270,170978420703292),(1271,1441205211435089980),(1272,1062977070778040493),(1273,3449175),(1274,106390084249006641569333277),(1275,30830781559934586322026502),(1276,460565681671414689996348923933),(1277,108210298332288151586127894),(1278,959370086669648029),(1279,927846538478362758),(1280,114852565098911130903347229),(1281,31435318121604709502599176),(1282,9076798002144061595846),(1283,3137879),(1284,1153060608197230765),(1285,175928370536510),(1286,3449143),(1287,3137847),(1288,108203214782563847118798889),(1289,32644834489262066599854112),(1290,13208395738412560998441),(1291,1139540462392541341),(1292,2629933),(1293,228702781145120),(1294,9408839395470833500310),(1295,12544308435513730695188),(1296,175926223011869),(1297,106390158035981836896362528),(1298,124825944730198607066185750),(1299,990912329042010260),(1300,2892097),(1301,3137895),(1302,9298217482222181122204),(1303,3383679),(1304,141304291885153),(1305,3137905),(1306,59489240992254495541658438211455041577),(1307,1873533183275270176),(1308,226503757905980),(1309,2150158270771006118235229424582662),(1310,38387896273773801046286423),(1311,139103322210492),(1312,8560320693827207323812),(1313,9076770979996407218326),(1314,11843246596168608317472),(1315,209461327659040),(1316,9335065929974743187604),(1317,623979210713081393398359818364),(1318,2547993),(1319,1108014715043725475),(1320,1153061708848947263),(1321,1153060607123488925),(1322,287233524912197396325061730340),(1323,1139534415078768788),(1324,9445872497405053149372),(1325,309521886338974361763350609932),(1326,8302007727800892760212),(1327,2892057),(1328,1585335794821406737),(1329,1108011416508842147),(1330,2548009),(1331,1004422574141300882),(1332,1148553160883159135),(1333,228705667186768),(1334,267426484283635823224025587732),(1335,12986944727638820388893),(1336,14020088509750529646652),(1337,14020097521898190503981),(1338,1441187618913476640),(1339,140754468577477),(1340,3578997150460208988201),(1341,1139538264443338925),(1342,846774598091694228),(1343,139099832082580),(1344,1062977070912282820),(1345,9408852906269715513494),(1346,510088122598982573651716604038),(1347,846779546229489727),(1348,71333560175304735051776163),(1349,140204712984792),(1350,3137917),(1351,38388006981259840396427323),(1352,1022438076189417620),(1353,1153060607593242781),(1354,8620633218177509302064873290203209),(1355,76773726363571665916641434),(1356,9335025397028340605076),(1357,6936818042713255731354),(1358,139642272211003),(1359,1153061707440644286),(1360,1148557008301646014),(1361,8338730055519884828711),(1362,9408767324131020636294),(1363,9298167914030587977789),(1364,9297996750854388424749),(1365,140204712886460),(1366,855786745484386458),(1367,1062977070777532579),(1368,12544348970109400285204),(1369,1711436584052031539),(1370,3023177),(1371,170432825614358),(1372,3121493),(1373,1720444882952634419),(1374,94905362591999278646181930),(1375,9372022480060139659442),(1376,14020097521899197530172),(1377,631423777755086811763161129138),(1378,1657384043480358929),(1379,1013431976379170966),(1380,3121463),(1381,990912329042010308),(1382,175930383802428),(1383,9445881518900173873371),(1384,9076811514592278274246),(1385,1139531116543770772),(1386,7600855791170697281670),(1387,8597020489251054633001),(1388,1139534415078654100),(1389,37783433390988083753132092),(1390,9076870067985376362662),(1391,4685968426419526008883),(1392,1333122121328828452),(1393,14020088509751603519548),(1394,7708197100478817945883887129821220),(1395,170432221560839),(1396,209461327675452),(1397,37783433390988081605623868),(1398,563013732344012859),(1399,139652339056663),(1400,1396172513494843433),(1401,99135496273106796059893768),(1402,63145550647122476612680803369643114532),(1403,2629913),(1404,3514649),(1405,1396180759630700585),(1406,71334187369106840803901597),(1407,1441187619047694381),(1408,1157564759190519904),(1409,1333122667326545925),(1410,10330613570576129957908),(1411,10330559527380601536532),(1412,102762421346446116274118676),(1413,841834289289466078668469641236),(1414,7221379649562506678158901750562836),(1415,128657491853352),(1416,13134568224771998818340),(1417,881448370804924730888380129353),(1418,2924841),(1419,3246955742288083681300),(1420,1040457422232387716),(1421,1441187619047702557),(1422,1441187619047694365),(1423,12986944727638820331552),(1424,2695489),(1425,812119194395110487953636663304),(1426,163281839308832),(1427,31434469665955660085592072),(1428,3837386673831293558792),(1429,10330613577175347306525),(1430,8707894651364148805773),(1431,1031427680707649684),(1432,31434469656948460830851080),(1433,3800322046149255307296),(1434,1445712109395918889),(1435,99139185693987378546917384),(1436,1139534415078768829),(1437,14020088513050675290172),(1438,1711436586065633340),(1439,1585320401322975264),(1440,115154464449364470646194244),(1441,170430141284402),(1442,209464213700688),(1443,37783433390985883588984877),(1444,2535603292888287801877792377241620),(1445,99135754568064471178706985),(1446,23576488659887274667933700),(1447,102763233088753752615854100),(1448,176477455237170),(1449,391848905736151072),(1450,102763306790159455309414420),(1451,252563344724350988826827685894),(1452,116011094540436),(1453,7969952814327913545876),(1454,16576921702),(1455,4280131070491999150116),(1456,3246919723936156663816),(1457,102815948374164),(1458,10330460429496497635336),(1459,972895731307806868),(1460,114852565098911131708653597),(1461,114852565071879086100930589),(1462,16576725078),(1463,139652339056759),(1464,139653412798583),(1465,19608222541185615862841066156418711620),(1466,1148544912666804387),(1467,14093884498194169839678),(1468,15495828038947439476828),(1469,131403183644834),(1470,9076770979996205047831),(1471,9076798002144061571095),(1472,1657384043480358985),(1473,103367511405016791560798230),(1474,102762974739760578751537172),(1475,7708157486397560741648699153219644),(1476,9076793500193768792262),(1477,12544308438262644121620),(1478,56825896815999337094086801),(1479,9371954913421210411066),(1480,8154447273364238590130),(1481,9298226489421435977940),(1482,1396207701625126962),(1483,14020097521899197399100),(1484,202326179381328),(1485,9445881518899972595902),(1486,10330604571624823054356),(1487,9076838540037124833391),(1488,12987512183940916641872),(1489,8670825501939333480621),(1490,837764099160416317),(1491,9445881518899032973502),(1492,71335294173751263376998563),(1493,572013781887451195),(1494,202326179414120),(1495,12618104422856315822162),(1496,12618104422856315822165),(1497,1148541614803312800),(1498,7708157486397560741648699153154068),(1499,108203214782563847118823462),(1500,108203546859985970909716518),(1501,76166901865147815436992553),(1502,5973385256),(1503,175926223028241),(1504,23576488637372025310150660),(1505,1477234008990990377),(1506,10920940900634669015048),(1507,4295303177),(1508,93998336303003415255498774),(1509,202326180470888),(1510,4685869343926504292360),(1511,76170591335559747286319145),(1512,14610226646838981910546),(1513,123314344747336099095494722),(1514,128457814215573246764220520),(1515,2576168112700718162342902378414150),(1516,436896996973314107),(1517,15952663001186538795149480332208685060),(1518,767561210629697880426195058692),(1519,76775866397583089350754502),(1520,3579051196404516487209),(1521,1720444883556614203),(1522,8634058124478226071580),(1523,116559172567189),(1524,129757876101284),(1525,3984960646212380631081),(1526,8412679162495584509989),(1527,3984951630217771032612),(1528,69825498636347),(1529,67706708470056360352366633),(1530,871539107355043175212773539861),(1531,871608929904729690296656666656),(1532,9076820523440800456902),(1533,12544308441011288948765),(1534,30528623901011674745012246),(1535,139103859081404),(1536,33249297399065531889557536),(1537,2810137),(1538,292183169190855145392263315476),(1539,15827743316089871466528),(1540,3579051196404516503593),(1541,123155771826209),(1542,881448370804924729788666847273),(1543,14093884482798926438459),(1544,84930765507130335947202580),(1545,2924873),(1546,3726679198787327827997),(1548,31060032055518113646962482346217244499054543667216),(1549,13134568224771998744612),(1550,1153061708849078335),(1551,1441221704109482013),(1552,1139539913710731452),(1553,210563859578984),(1554,3969935580539473968679928652049837540841431076),(1555,1657394489042206821),(1556,13134604256868827963428),(1557,1720444884832018526),(1558,1657384043010400297),(1559,1720444883556638779),(1560,12544308436063486500884),(1561,534980375342558108005023515616144156803092),(1562,1139536614571606189),(1563,9076843046387410321519),(1564,1585320401054588960),(1565,9076599814069012185220),(1566,139100904849436),(1567,12544182333624384331796),(1568,24696913999),(1569,139100905013276),(1570,153937533730823),(1571,106389051217826065685323808),(1572,15237560108917600051259),(1573,1441221704109482029),(1574,4787228088294237852349361030455453),(1575,11806353092076257107997),(1576,6004202381119869449360043687084073),(1577,10330573033781437038609),(1578,837758601670074426),(1579,107598678076773038303813667),(1580,14462819353826145992710),(1581,1153061708850118719),(1582,1135035763589218428),(1583,1333122667058061320),(1584,1333122671084642309),(1585,1062975419295498403),(1586,119686534126683053747322886),(1587,11437512784544168009769),(1588,6287839154557777913122190098825220),(1589,1333122667326545955),(1590,983013855540463450477589315590),(1591,1108009767845683378),(1592,564532698138107373520033136656),(1593,425883413369146834369548369936),(1594,12544308438262711230531),(1595,14020088513050675159117),(1596,1008895386972848156),(1597,1261061227883520008),(1598,175926223011857),(1599,554629177676250378731163729936),(1600,5152044032257279188555372718964752),(1601,102762974726249779869425732),(1602,1396172513494917161),(1603,1032473428561955796012945801221),(1604,314473646569911892749279019088),(1605,3164318368661698062457567396986896),(1606,17614319712659435622169271163013873668),(1607,89070979162191),(1608,107598678076774687773073476),(1609,8376937259345317296042598409322533),(1610,14020088509750059687965),(1611,954852191981707348),(1612,8707709976289488314508),(1613,6653437518339196809129379519602696),(1614,1035916984737120284),(1615,37783433354953238614933524),(1616,563005485268607035),(1617,69825901060137),(1618,12544348973407935283220),(1619,37782769240641387679522857),(1620,4612122914325386453021),(1621,1022575349041176433238810968114),(1622,2793801),(1623,468422745060352008),(1624,801735852434890899),(1625,1896063823782248456),(1626,2892105),(1627,1148544913942151366),(1628,10330559527382212223005),(1629,59157542118928731860879056489618776132),(1630,59157542118928731750158057451490451497),(1631,140753059455191),(1632,16040386722),(1633,1044962122311188642),(1634,881451091183166767883662762025),(1635,1333156202162733064),(1636,14093884496544365551703),(1637,37783211994021603979001888),(1638,8276163990502950416001006710652994),(1639,1022435876964696212),(1640,77078097811945552831226054),(1641,1769950940862922756),(1642,522474188402171945),(1643,71032730672951778725888163),(1644,14093884494345342009395),(1645,10330573020586693599237),(1646,125358017388693),(1647,8412706208291128754380),(1648,2941239),(1649,10805764242),(1650,1134975282328543261),(1651,1148557009711120574),(1652,15638233191),(1653,122060220833990),(1654,1860051521451212838),(1655,309521886338974364513270726688),(1656,309521886338780708079892013088),(1657,3023169),(1658,32644834412686027782586400),(1659,9076843046387611910310),(1660,139103322153148),(1661,102258474033161),(1662,626468390193292657315880058938),(1663,990910679572963476),(1664,1607887325445300260),(1667,7969961829220125237271),(1668,9372081023559512359128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c30b8ce71215 0x6746048c0105ea 0x185c0f74c178b5a 0x275c19241ef8b5a) (w 0x305c47c4d0395e2 0x18fc0f7890b0cfa 0x23cc1b68903033a 0x4bc47f866b1212)) (q (w 0x1f5c2068c049a0b 0x30160ce863b01e6 0x301448084470955 0x1bac34b86e509c2) (w 0x2b5c1b689031216 0x2424336890511e6 0x4bc47f867f0cd6 0x23cc1b68bf295af))) (q (q (w 0x2b5a097c12f11fe 0x241c09782f505fe 0x4be45d88f31a0a 0x199a1b6c1950219) (w 0x12ec67e4ad78cfa 0x7d45a64bf391fa 0x298e1418a62980b 0x1bc44848669120a)) (q (w 0x240465f868107ea 0x11ac23188ff1206 0x1bc465f4cfd88d2 0x117448489031202) (w 0x23e2682c66b08ce 0x33842c44cfd99fa 0x16b40f986170556 0x242c483890101e6)))) (q (q (q (w 0x18ec33e867f0d02 0x342e45d86430c7e 0x33ee57c8cfb021d 0x241c2a783650b39) (w 0x219c15581eb03e6 0x3cc45d86430c76 0x1df2686cd0b1202 0x32c0798d0d19f6)) (q (w 0x240467e88bb025e 0x10fc601810c99f7 0x241c54a87369a1b 0x305c2db8b07120a) (w 0x23e40ce866d07b6 0x32fc237890311fe 0x342c09780cb0d2e 0x1b3c28e4d0f9176))) (q (q (w 0x1e543fa8637064a 0x44c39b87350e96 0x67402e83db0b6e 0x240c48588f91a23) (w 0x23cc68786f10dd6 0x22ec09780cb19f6 0x1746594cfb99fa 0x64c51088f90f2a)) (q (w 0x38444e88f305ae 0x33ec484866b11fe 0x33f445d812f0196 0x33ee14b812e9967) (w 0x1b1267ecb1711f1 0x32c41989030986 0x28d2419c8bb025e 0x23e2687c9d513ba))))) (q (q (q (q (w 0x22ec46b81d71066 0x17ec5f9483391e6 0x15b2689c6c30d8a 0x20cc482854b13c2) (w 0x342c67d86c31a26 0x65c50948338506 0x284e25183db08ca 0x240c3458c1711e5)) (q (w 0x241c47c8cfb0836 0x23fc33689050b72 0x20ce65988bb1066 0x20ca60bccf30c61) (w 0x2402419ccb30d22 0x116423180e71486 0x1e5439a81130216 0x23cc16b81931442))) (q (q (w 0x342c070889d0196 0x19ac47f812f00ba 0x16e41b388f91176 0x20cc4848669120a) (w 0x23da419ccb310ce 0x4bc659c0db01c6 0xe42bf4cfb9066 0x65c0f7403986aa)) (q (w 0x1bac48188f31216 0x315444e863f0de2 0x19ac484812f1066 0x342e45d8cfb11fe) (w 0x242409782970d85 0x342c67d88ff0cd6 0x19b44828547120e 0x1a685ccfb11fe)))) (q (q (q (w 0x27e235cc6b90352 0x15a468288f308fe 0x227445d8d0b0bfe 0x2424097883318aa) (w 0x23fc33689050cd6 0x5bc47c447f99f6 0x20cc62a889d1206 0x22ec67d88ff025e)) (q (w 0x27e414b841a93f3 0x24243368905025e 0x341667d88ff0cd6 0x315468286f10d71) (w 0x19ac484812f1066 0x18235cccfb11fe 0xa6c2be803b14ee 0x1ae44fc86f10836))) (q (q (w 0x19b4484890508fe 0x4bc67d88ff0cd6 0x82c0f98906825f 0x1cdc0e7870d17d2) (w 0x34c0c98cb9162e 0xa6e234805d0b6e 0x106c14d82ef1139 0xa542bc429b8de2)) (q (w 0x23cc14d88f888ff 0xbfc59a8acc8537 0x20ce37889b48d73 0x20cc47f829b1175) (w 0x1c4c65c88ba8537 0x34c50f87d11067 0xd0409782ef113a 0x2c5e0bb850a93f3)))))) (q (q (q (q (q (w 0x34c0c987ef19f9 0x22ec46b889d03ae 0x23cc17687ef85de 0x1bc4361829b120a) (w 0xa6c4da88fe8537 0x1d8c38f429b8de2 0x159a67dc80b18ab 0x2b640eb833b1a02)) (q (w 0x4bc176829711ae 0x1b1448285a30bae 0x22ec37884c30536 0x159c0eb88ba99fb) (w 0x23e41a088331016 0x227449885fb11ae 0x23f426384cb096e 0xa6c2eb88f3025e))) (q (q (w 0x33f447f89050b46 0x1fbc4794833947e 0x20cc67e88ff120a 0x32e23f7c83305da) (w 0x23ec177889d01da 0x3b6097886511ea 0x24040768acb11fd 0xd9c47c88bb15a2)) (q (w 0x16e42b786bf120e 0x1a2c3f7841b0ada 0x23cc37888670d2a 0xdda345c5a30536) (w 0x1f4c3a7844101fe 0x29b42ae88011012 0xfac097853b0682 0x1fbe22d835d0cee)))) (q (q (q (w 0x1fba419c26d0c4d 0x3b445d47ef8b4e 0x24142d5841b11e6 0x1a2c65f89010fde) (w 0x23e414d86f10bae 0x9ac255862881db 0x17dc2a385970b3a 0x219c1b284030536)) (q (w 0x32fc07689070cfe 0x1b1214dc6f10d16 0x34c44e841b8996 0x4bc45d805d0f92) (w 0x23e422c890107d6 0x1bc465f867f0d2e 0xa6c48289f90682 0x32fc48088f301e6))) (q (q (w 0x1bc4076890711f2 0x2ce436240ed8d16 0x11cc26186970cba 0x1bc434580ed11fe) (w 0x10f44df87d481db 0x43a14dc3eb0826 0x1b0a345c2ab149a 0x1fbe36284bf0ada)) (q (w 0x214421e864f1991 0x161c40a88110ea2 0x82c2c28af2902b 0xf6c235805d0c6e) (w 0x16162dc88f9120e 0x1b124fcc4650a3d 0x241465e8a3f8922 0x20843f789bf1006))))) (q (q (q (q (w 0x284c2328639113a 0x240c09783db0b6e 0x1b0c2eb88f301da 0x315441547ef91f2) (w 0xf6c568c6391427 0x16cc0eb88f91673 0x12ec3624cc991ae 0x3324482856d19fb)) (q (w 0x23fc68986c30bae 0x15b607689030fde 0x1e5c3a58c2d11f1 0x240c2eb819d064e) (w 0x1fbe16288f301da 0x1612680c56d0d82 0x1eb43a5847f0b46 0xc9c3ca87970eba))) (q (q (w 0x2fcc44e8549032e 0x240c3f78d0109a2 0x15b416288f301da 0x235c2f38cc888ff) (w 0x240c23f890505da 0x18c223fc56d01da 0xf6c4fc45858bce 0x1e643fc88f90fdf)) (q (w 0x22742518197064e 0x23cc076890305de 0x11fc47f856d058a 0xf6c2db863688ff) (w 0x27e651483248adb 0x1b8c27082f50a3a 0x17244194bf38dc2 0x11fe23f88ba9067)))) (q (q (q (w 0x31a2664c03d00c1 0x282a680c6570c92 0x193c3ce484b9096 0x194c2b24d05887e) (w 0x3cc23089a69a17 0x276e1f089da934f 0x199a689c4bb085d 0xcfc1b84d158a9a)) (q (w 0x1e26273878913ee 0x10b268bc6a31475 0xfac21e4d1987ea 0x345e3508d169a37) (w 0x1fe40898bf506e5 0x1e543cc87350f5a 0x6741ed805b064a 0xc94679863486e7))) (q (q (w 0x1c4438b806897eb 0x332666485769a3b 0xe442fb8d1f97d2 0xd742c64d218a8e) (w 0x3496514851c9a47 0x28343a888511a09 0xebc28a4d058efa 0x1a8c51d830713b6)) (q (w 0x63c0cf861b0c26 0x214419286d70f3a 0xc1e3ca87f51046 0xc1c50689f3134d) (w 0x219447a88fb05fe 0x117c45d85b70ce6 0x240c4858901171e 0x60405c80f6860f))))))) (q (q (q (q (q (q (w 0x10c24f9c453089a 0xcec68883f50196 0x302453c846b11fe 0x23e418382ff1176) (w 0x11fc375890b0d26 0x3b6076890311e6 0x10d223fc3db0a39 0x23fc23980e1098a)) (q (w 0xa725c7c33b0682 0xb5418f4d27839e 0x34ae19d855c9a53 0x178c696cbe91209) (w 0x6b456089070bae 0x1e4c4ea89dd13c6 0x24240978acd0f22 0x36419c4d2f81da))) (q (q (w 0x227447f842f0072 0x219c24884a70942 0x110a01cc54b0cc2 0x1ab44844d31940e) (w 0x161c51d80ed0b7e 0x13a428783d507ba 0x110c1bc864f0ca6 0x278c39683f10882)) (q (w 0x1ccc39b87d313ba 0x23ec0ce81110e62 0x19dc097886511ea 0x1742d7835d08be) (w 0xf766988b7687ab 0x2ee21f8c6dd1439 0x20fc28a44438b4a 0xd741bc45878d5a)))) (q (q (q (w 0x124421645bf8b56 0x2ee6656837a8dbb 0x32b61908af70221 0x28ea698ca2f16ed) (w 0x34b2699c61b0c26 0x1a6c3574d2d839e 0x3c421f4d358bb6 0x16b430c863681e3)) (q (w 0x128423889029a6f 0x4bc50f84111202 0x34e622c80ed1212 0x157469dc64d0d59) (w 0x2d165a286b69a7b 0x10ba69fc5e30c71 0x19342ae4d418922 0x1ab44f187d49a87))) (q (q (w 0x1ae430b8ade9a8b 0x1a7435846b985fe 0x6cc30b8c229a8f 0x352e065810a9a93) (w 0x353633e86910dc5 0x39c48186951505 0x353417a82ad1416 0x162c307835d1202)) (q (w 0x219c1b386790b12 0x242c3ae87950b02 0x1d644ea89dd035a 0x7cc47c805d0416) (w 0x11c42274a838b46 0x15b44818d4f89fa 0x3cc4808d4d0c1e 0x2bc415582f501ce))))) (q (q (q (q (w 0x6b44858a830caa 0x1d744ea89dd1046 0xd9c02e820b0eb2 0x16042d1886711f2) (w 0xaaa541c1f30cf2 0x26b447f4d4d99a6 0x227429b8535098a 0x240c1e986910d2a)) (q (w 0x282c31c82d7030e 0x1e54411831f064a 0x178c2d187590eba 0x3b448485b9120a) (w 0x29724d6ca83120e 0x1f225acc0e116b2 0x23fc23480cf07de 0x1c745c786f916b2))) (q (q (w 0x62c4818695113a 0x282c5e082c505ae 0x23ec5df831f064a 0x2424097886511ea) (w 0x24146308c5f01da 0x73c10581f10b72 0x1742d189ad0e3e 0x2e3e541890711f2)) (q (w 0x444248818700cd 0x4bc2018469197a 0x3b448485e300ba 0x35461758b5880cf) (w 0x42c6a9c0cd0df9 0x22740c982d7109a 0x19c47f84731aa2 0xf6c1ef89031782)))) (q (q (q (w 0x278c39a874b0c72 0x1e543cb89bf1006 0x75c46b8b8f0f26 0x1c7c62f8c61039e) (w 0x23d447d89ad0416 0x1742d1812f10ca 0x16e448285e311f2 0x2a0c48380ed1212)) (q (w 0x18e41ef8a3a80cf 0x1e5c4f1874b1a6a 0x288424e84af0f26 0x26b60c982d71996) (w 0x24c44d783b10a6d 0xfdc37186210c4a 0x13140708a5d086a 0x23f443386ef08e6))) (q (q (w 0x2f1408846258cfe 0x20ac498c7130ec6 0x11ac0ce83db0c72 0x2ad41bd4b8f80ba) (w 0x126451d4ab58c72 0x1f444058cbd1922 0x33c0874bc58682 0x317c63082a30df2)) (q (w 0x2f1438987630416 0x2ad41eb83df0e3a 0x189447f84690682 0x26b444e8b8f1206) (w 0xbec17f82fd1216 0x1742f1806705ea 0x241c2dc88f9120a 0x23d447d85a31506)))))) (q (q (q (q (q (w 0x3b4484812f10ca 0x33c06a86f880cf 0xa8c38e810f07af 0x24c41058c5f0332) (w 0xbf417d87130ec6 0x11ec256811e8c4b 0x47e1f780b70826 0x24141bb835b0955)) (q (w 0x47c37c81d9005a 0x1cc439b870d0e3e 0xa7c48383d7021e 0x4bc0f981ed0546) (w 0xbf420180ed1212 0x1f443d982ff1216 0x23d4432805d0c4a 0x2402016c73d11f6))) (q (q (w 0x39c1ad83e908a6 0xddc20a8d39143e 0x4bc06a8343021e 0x104e3778696823f) (w 0x674480890308e2 0x1740878b0701e6 0x1bbc65f473d8cfa 0x24045fb8903135b)) (q (w 0x240250fc0f301fa 0x67433d8903135a 0x1cf450f81110556 0x275457c811f19a6) (w 0xb410587590ec2 0xbfc485867d00ce 0x18943fe87d10f66 0x23ec47a886500ba)))) (q (q (q (w 0x1b9c27e8900805b 0x183c30f835d0dde 0x18dc1bc89030bb6 0x1c741ef8a610c72) (w 0x1ff4415802d1032 0xbf448586250f66 0x23ec17a82fb05fe 0x3b4484886511ea)) (q (w 0x2994156402d80ba 0x178c24d46258416 0x241429c860f0682 0x241c255859d0b3e) (w 0x3cc31281eb03e6 0x11c448083650cf6 0x219c33e86ef0d2e 0x1740768909025e))) (q (q (w 0x200c2ae449b8806 0x178c1a084ab909e 0x151c30789050da6 0x19fc2ce859f0a72) (w 0x18940f581f3120e 0x219c21b80f306ca 0x242434c805d025e 0x1b4a39ec67501da)) (q (w 0x304c2ae48199846 0x151c482834106ee 0x167c2cc835b0a72 0x4be09788190c1e) (w 0x241446b81e517d1 0x4bc2eb85e30bd6 0x1740f581f3120e 0x19d407689090d32))))) (q (q (q (q (w 0x4be39e89010d02 0x2efc13c861b1699 0x1e5415386d3023e 0x28bc4df8af90e9e) (w 0x1d6c3b0875d13aa 0x4bc10586250eb2 0x19d439e89010d02 0x240c24d890b0d32)) (q (w 0x23d447d802d1812 0x17403380ed1212 0x13845638902805b 0x24045bb8a0b07ea) (w 0x39c0798a2f0f2a 0x82c31287590eba 0x2cda08fc0ed1212 0x149442a842d0e9e))) (q (q (w 0xd6c27086f30daa 0x11bc52188a30d2e 0x39c079890107ea 0x2424485869910ce) (w 0x9d4693412f81da 0xaa438f82c50196 0x1dfc3b1831f021e 0x126e02e89c50e26)) (q (w 0xddc659833b199d 0x167c2cc835b0a9e 0x1ecc42b86d30c1e 0x3b448486990936) (w 0x241c33f812f03d6 0x23fc485811f03e6 0x4be033805d005a 0x4bc239846f060d)))) (q (q (q (w 0x18c2097c02d11fe 0x151c30789050bc6 0x20ac483859d0b3e 0x189424d81eb03e6) (w 0x219c480836501e6 0x4bc33e80ed1212 0x44a183c06700ba 0x1e5421887350196)) (q (w 0x67453c8a0b0676 0x11bc34b86ef1206 0x19f4183849b87ea 0x23fc02e8067025e) (w 0x126c485412f805a 0x19bc33d86751202 0x23fc02e8067025e 0xe42bc412f805a))) (q (q (w 0x241446b851f03ca 0x175c2f185eb0ffa 0x6741ed8b8f1262 0x242434b86ef1206) (w 0x19f402e806701da 0xe609782ff1216 0x178c5018d2d120d 0x2e3c07983d50bae)) (q (w 0x11bc4818901033a 0x4bc17d803908e6 0x3b4484802d11fe 0x32cc14e402d80ba) (w 0x34bc331854f058a 0x1c7c30781cf0b32 0x1e54517875d0da6 0x242434c80670f22)))))))) (q (q (q (q (q (q (q (w 0xe617f867501da 0x2274097c0e114b9 0x241c01c831f05ae 0xbfc08f81eb03e6) (w 0x32fc377890b0cea 0x2404481868107ea 0x11a4231846b11fe 0x3b4484802d08b2)) (q (w 0xb62db805d00ce 0xe62ef81d3136d 0x60421784830a11 0x1a046758a4313e6) (w 0x1462033c3f508de 0x1102076c6d51386 0x9a40fd411f8cae 0x4443898856860f))) (q (q (w 0x1c721eac19d0f3a 0x128428c449b99a6 0x19be0ce859f88ce 0x214c3bf872f0359) (w 0x331c14e41ad90ae 0x219616b8cca8e7b 0x219e141828511ed 0x1b92016c02d11f1)) (q (w 0xff447ac0f702fe 0x23de27e844d089e 0x1cbc15586550b15 0x19e43ee87d90efe) (w 0xaac670858a91f3 0x23e422086570ca6 0x19e4079846306ba 0x23ee0e7857a91f3)))) (q (q (q (w 0x442482c18101ed 0x7b44e549ad94be 0x1f942794a1f83e2 0xb601688f29507) (w 0x26fc2508a711949 0x16946a44a7193c6 0x104e33e8412958f 0x1aba59bc19d064d)) (q (w 0x10ba5c7c69b0bc2 0x22ea5dfc3f508de 0x124435a402d805a 0x2f163288b429177) (w 0xd325fbcd430d5d 0x1aba37ac6f50f3e 0x12746a34c138ca2 0x14f629e8c8c9847))) (q (q (w 0x1572646c3db0a29 0x1aba659c4150ca6 0x27f22efc69b0bbe 0x2d3c3564cbd85d6) (w 0x1a1407b8456998f 0xcdc19a881b09fa 0x115e1ce801d003e 0xcd40268685138d)) (q (w 0x2cb2693c3971036 0x1a146374b2d877e 0x99413481cc98df 0x17423581129a5b) (w 0x2b560b88ad49a5f 0xfd423684c319bd 0x19343298bd699bf 0x19cc22f84e7102a))))) (q (q (q (q (w 0x22a45f2481586ba 0x2ab61408aac9153 0x2f5e4df88031619 0x174416180c10259) (w 0x2b2435840c18736 0x2b2613b82cb15e2 0x29225f2c4fb0dc9 0x6746974a4988da)) (q (w 0x14ec2d285889a73 0x9dc18282ae9a87 0x20f44ee8d42855f 0xf3c3704d478c2e) (w 0xa143f54d5587a2 0x1ab43388d469aaf 0xabc507879c9a8f 0xabe33980f3060a))) (q (q (w 0x110a64ac66b1929 0x1a646a34d598ce2 0x16942af4d478bc6 0x13ac36a4d5b8a76) (w 0x357633a8c590e3a 0x357e33485e31ab5 0x10bc21680db0665 0x23bc37588f09ac3)) (q (w 0x2d263358b489ac7 0x359614082e3057d 0x359e3f680d71161 0x1ba26b4c4ad1691) (w 0x1a7c0164d6b96f6 0x1a642f18ac69adb 0x169430b8a3c958f 0x35be2f58ac0947b)))) (q (q (q (w 0x1aca6b8c80d0c61 0x199a359c6b70c7a 0x20fc35946b78b9e 0x20fe0ca84a70a3e) (w 0xd626b9c2d1113d 0x35d6218842f076a 0x12442ae88070d65 0x35de218842f0676)) (q (w 0x21ba6b6cd6d0d5d 0x278c5c34d79824a 0x60c2834b87937e 0x2c4a6bdc6e30dc2) (w 0x201465d4b138cda 0x32ee35a88430f96 0x20fe23583db107d 0x33d60ce83db19e9))) (q (q (w 0x145a6bec4010ccd 0xb846b645178fea 0x3746b34d6d858a 0x4940af4d7f9162) (w 0xcec2bd4d8185ca 0x16ac30b88149b07 0x2ee65dc840e902b 0x347a1b2c05106c9)) (q (w 0x165c5ef83910b92 0x17ac4cc4d1f8a8e 0x186c0cd87889b0b 0x1fe4317851f0c26) (w 0x211c27587ad0e96 0x1ab42c38843108a 0xf6c23586990bc6 0x17dc36145878b62)))))) (q (q (q (q (q (w 0x12ec26680148f13 0xd542be86c70a92 0x27e04f86349b0f 0xc926c4c4e70a81) (w 0x743f54d8b8f2a 0x23e26c6c977003e 0x26344ad8d8f8b5e 0x19fc4cf81f30d02)) (q (w 0x2d4a6c8c67d11aa 0x175c3594d938326 0x363e0f98d8e9b2b 0x7a414e4d9792b6) (w 0x366e57b810c9b33 0x2b2634f82f71591 0x36761ed85ab06e1 0xdb6079846106d9))) (q (q (w 0xb0a6cfc5ed0d89 0x1d8c1034da1844a 0x36963bf86589b47 0x15424d4da79686) (w 0x36a60878c530937 0x81a24dc0590935 0x19b466a4dab8b5a 0x25dc00a8d8c9b5b)) (q (w 0x2ea60ef8ba89b1b 0xd5a1b3c05106cd 0xa04433435780a2 0x94e471825290cf) (w 0x325a495c54d1255 0x1244fb4c9781c2 0x32c61428cb093ef 0x2c4a66bc28719ad)))) (q (q (q (w 0x19a42ef45a78b4e 0x2c4e2fc8ba88bbf 0x30d205bc27b016d 0x19ac63b4ba985da) (w 0x33163348cc498ef 0x322a5b5c2d116d5 0x25d46404c8b914e 0x292e1728a4a9903)) (q (w 0x1bd2538c66b14e1 0x1a9415746f58656 0x351e3348d46855f 0x31325c3c66b170d) (w 0x19e44d54c4d85d6 0x269e33d89a69357 0x287a197c32f1a01 0x19a45fb4a1f808e))) (q (q (w 0x276e1e189da97ef 0x331a680c3c91a65 0x19b46594cc78cd6 0x126e021849a9967) (w 0x14a52ac5b714a9 0x19ac65d40538cda 0x18561e486149977 0x12ca600c5b71801)) (q (w 0x19a46bb44b3878e 0x1efe62087be9a67 0x9ca2acc5590bb1 0x1832137c26f010e) (w 0x166a139c6070722 0x335a2ecc3cd07a2 0xfd452446078aa2 0x2de06780b68c1b))))) (q (q (q (q (w 0x33c2524c5b1194d 0x11ac6884ca785aa 0x29560eb8a5499af 0xdca678c67f1a3d) (w 0x30c4259437388d2 0x1efe02387be8967 0x1a5a688c4bb0d81 0x4a42474d1f9b22)) (q (w 0x36be0f58c369aef 0x202c20a893d0ac5 0x35d249ec66d0fa2 0x28144f981810f76) (w 0x2c94105418187ea 0x44452682ac8f77 0x25062da8940964b 0x287a6d8c2f50dc9))) (q (q (w 0x43c08880cf0316 0xdec0f883df169a 0x1cc43ac87a90416 0x31841a0846900ba) (w 0x1894386899903da 0x16dc3bd89d5196e 0x1746c78b43133a 0xd944ac89711286)) (q (w 0x262c079867b1302 0x36ce13b82f711a6 0x25042f38b151621 0x267465b899903ae) (w 0x262c469805d1b1e 0x2c56201836512b2 0xbd46daca1f0c49 0x280c525818b0332)))) (q (q (q (w 0x2d8c45a81cf03c6 0x32c06780d301aa 0x266433683410f92 0x363c4ce85b7196e) (w 0x25c44a188d300ba 0xd944ac845d07d6 0xb44c580f30cf6 0x23ba65bc4031b66)) (q (w 0x189258accb7162a 0x19e40f9844f01ce 0x1b8265bc99d06ce 0x32dc47b8db38b26) (w 0x168c469805d1b62 0x2c5465f84fd08e2 0x2484377867d12b2 0x273e3ae89ce962b))) (q (q (w 0x36443fe8a6908fd 0x183c17f89311342 0x6746048c0105ea 0x32de2db805d08d2) (w 0x2d343d183df1935 0x44406a83d701e6 0x7b439a87ad0226 0x1eec3ca81f303e2)) (q (w 0x16dc02e8469064a 0x35407e8db49937 0x184c2594db7819e 0x194432b8abb0da6) (w 0x28bc4df82a70c86 0x82c3ac875b13aa 0x2c644cc4db98cea 0x36ee0e7802303b2))))))) (q (q (q (q (q (q (w 0x43c526ca4d0551 0xd8a6decbc119a6 0x2be41bb810f01e6 0x1c7c3b187610f66) (w 0x16dc02e899d1b76 0x36f41a181f312b2 0x7c4392871d0f4e 0x6640c98db71b72)) (q (w 0xbfc33a8c9b0316 0x22444a18b151342 0x174234840312e2 0x256465b89930b6e) (w 0x32de38f8958962b 0x116c5a44db78eba 0x1e425a4c4ad07d6 0x266a698c9ef1a62))) (q (q (w 0x173415e4db985fe 0x36f609482be9b77 0x331e4df89e3198d 0x66c6dfc0590221) (w 0x370e0f0829c9b83 0x17a6e2c05d1281 0x53464c40318062 0x32661aa883a80bf)) (q (w 0x29526e3c3b10869 0xba52ac66d0682 0x354643402f819e 0x2e8e1408ba2990f) (w 0xb9409488711535 0x2a6e1788c3490e3 0x24d2516c3911459 0x28c0394935860a)))) (q (q (q (w 0x235261ac15b02be 0x9c37c4dc9902a 0x246a6e5c3c90e3a 0x22126e6c9230dde) (w 0x1aba6e7c8950dde 0x23c26e8c63b0c8a 0xeec3624dd38dde 0x375e3758dd58d86)) (q (w 0x25526ecc5e30acd 0x10c26edc5b30b6e 0xc626eec42d029e 0x23426efc2871a5a) (w 0x265a6f0c8cf0b4a 0x37866f085b30b5a 0x23426f1c25f0631 0x233446188cb1b92))) (q (q (w 0x3796300801e9b93 0xf726f3c1dd1979 0x2344273835d01e6 0x233446188cb11a6) (w 0x180c2fd801e87bb 0x9b412285d49bd3 0x21040bd83191a5a 0x1b400f8aa50aa2)) (q (w 0x21c4172828700e2 0x91611080190026 0x233a6f2c5f91bc9 0x9326f5cddb0b62) (w 0x23420efc1df1bca 0x2b1e46788d5158e 0x1c1a6f6c1631b95 0x379a122c2e5048a))))) (q (q (q (q (w 0x1f041f14def850e 0x37ce0ee824c9be3 0x1e5441185110649 0x263c60488ce8a23) (w 0x37ca6fac95512fa 0x37de1728221048a 0x37e632a8647054d 0x234c4908b151301)) (q (w 0x21c46f78df71bd2 0x37d258ac0130032 0x2dd40ed84011766 0xb0c0ee801b16c6) (w 0xa1c11082bd05ea 0x4c172801910e2 0x12640b28d009beb 0x214435683250da6))) (q (q (w 0x275450689e30f22 0x59634c866b0eee 0x2ac6fa8ddf0e0d 0x73412e808f04e2) (w 0x77c14381dd048e 0x4c4388221048a 0x153c6f782e50032 0x26fc4018cb29beb)) (q (w 0x11a41a0820b0eb6 0xc643834dfb80ba 0x37f61728087010a 0x91c0e6825d04e1) (w 0xa1c6fe81dd1bff 0x153c122822105ca 0x334c07582a49bfb 0x10c3e187c10dfa)))) (q (q (q (w 0xab432582a49c03 0x1dfc1928103054b 0x3ac39142ad938a 0x1bf4669877d07de) (w 0xf8c3e187c11c02 0x10c156882b0c72 0x7641a58dd8855b 0x1852325c5b30cd2)) (q (w 0x18c40228163016e 0x1d744ea8823054a 0xab43dd820b0eb2 0x12a42f185b30c96) (w 0xf8a156c4a10932 0x82c01386391c02 0x20144ea87631046 0x16cc15688011016))) (q (q (w 0xab625084a90bc6 0x82c20a87cf0ec1 0x2dd41f4805d08d2 0x329230ac3410196) (w 0x253c4a98a0b1382 0x16cc33486148f77 0x2bdc505461583d6 0x1eec30a897b1a72)) (q (w 0x100406581db1766 0x6c5ba8b6307d2 0x73416183111bde 0x153c0ee82470156) (w 0x37d40098871162a 0xb9415e8aa5048a 0x646fe82870442 0x119c66387928c2b)))))) (q (q (q (q (q (w 0xbd430a47bb9416 0x7f230ac2e50e0e 0x7743e0c1cd1a5a 0x1c1c2a882870c2a) (w 0x21c400f82e50442 0x1f023e7c0190026 0x1f060ee8221050e 0x37ac1ed8cc714d5)) (q (w 0x233446184a108ce 0x76c33384011766 0x1a0c464801b0196 0x29ae4ea82a49383) (w 0x377c4ff89c10539 0x1f3c3e081dd048e 0x77c6f78b15050e 0x210409187070aa2))) (q (q (w 0x175c17282450442 0x640098871003e 0x246c52489108f9f 0x2dd40ed84011766) (w 0x774143801b16c6 0x24746ef81fd122e 0x1f3c0ef8def162a 0x27fc69688410246)) (q (w 0xb943838245048e 0x7c2a881dd039a 0x88400c801310e2 0x1f3e3e788bd050e) (w 0x37ca420ca6515c1 0xb9411082450f9e 0x2b8612e81fc8f9f 0x2bc4152827b1bd9)))) (q (q (q (w 0xab437a4b7583e6 0x19a4328827b0d5a 0xab46664d2d8656 0xcac33486f50e0a) (w 0x1c9407487229bbf 0x10c3568ccd0c9e 0x12c41f9865881d3 0x3a428982ad0d56)) (q (w 0x1df43bf8d2d1bbe 0xdbc308861916ea 0x310431886390086 0x7cc3ac881f0416) (w 0x278c18f83250cf2 0x19a4401855d0656 0xf244e540e98a76 0x7d413d804502c6))) (q (q (w 0x277457882a51356 0x157419580e913aa 0x7cc29d86691006 0xcb46e540e9864a) (w 0x7d413d804502c6 0x2bc415289ab0b16 0x3a43bb880f0eb6 0x19e40f9853b064a)) (q (w 0x1141b78dde81d3 0x82c620863904f6 0x1d2c57882a50aba 0x275440189e30eba) (w 0x1e443c987950f2e 0x14ec33481f301d2 0x2ec2074c1d905ea 0x11644c484e10cf6))))) (q (q (q (q (w 0x1bbc4878bb30dc2 0x1e4c3ea8a0b1322 0xd044ab416385ea 0x25fc0b188030aba) (w 0x1eea074c66901d2 0x363c4aa41638942 0x58c4c78bb3130e 0x58e17a897d132e)) (q (w 0x282c38f818b0f7d 0x1d8c4118325040e 0x157c4058805138a 0x37840b1866901d2) (w 0x363c48840e985ea 0x2ecc156c91902c7 0x203c60282a487e7 0x12842338cc70eee))) (q (q (w 0x2d7c0ec83f31236 0x243448f866903e6 0x3a448e89171226 0x45431380970a72) (w 0xbd412f8de3154a 0xaf416180cb0292 0x2b840e6865b16c6 0x23c2eb83bb0766)) (q (w 0x37840ee8247049a 0x77c14381af0266 0x4c4388221048a 0x2c546f782e50032) (w 0x3a63e7839f0722 0x1f021f9c2e50e0d 0x1aae11082470386 0x1eee40185a71185)))) (q (q (q (w 0x2ecc1f18a6d1195 0x62c39288cd0f8a 0xc940fa8639033a 0x1eec3c9880f1042) (w 0x9341dd81610196 0x9c43e080970386 0x8846f0886d158e 0x1aac12f82f5073e)) (q (w 0x22f442e88c505ca 0x232446788d10a76 0x3a435589ff1bde 0x8840ef8b150f9e) (w 0xb94122801310e2 0xc92074c01907e6 0x61c0b043f3830e 0x19ac334897c8d57))) (q (q (w 0x77c6fa891c8f77 0x4c4388221048a 0x1f0607482e50032 0x244230ac61501d1) (w 0x245c3e2c5b31bf6 0x2d8c0f580cb0c2a 0xa1c2a781dd039a 0x37dc1108def0bae)) (q (w 0x270230ac0e90f82 0x150a3e0c54f050e 0x230c6f5834108d2 0x5946fc82a70cae) (w 0x1f0446a867505fe 0x23c04b80ab02ba 0xeec0f580cb1bfe 0x9340e68b630bae))))))))) (q (q (q (q (q (q (q (q (w 0x233c46481dd048e 0x185445e88bf10ba 0xe7c3dd80e90a9e 0x77c6f78b150f9e) (w 0xb944388221048a 0x59614380190026 0x91607086930869 0xb5469489e514e5)) (q (w 0x19ac2508cca8a87 0x11c41b2461585aa 0x1f062398d1e8caf 0x7a3e7c6f10835) (w 0xaaa438c4d3097e 0x2b02487c27b01d6 0x25da4e0cacd13ca 0xbd437449cb8dce))) (q (q (w 0xf4433f84de94db 0x36446aa4a73879a 0x17642a781fa958f 0x24c1e8867f0b2e) (w 0xbfc4e545d9879a 0x1a1447b49cb85ea 0x113c07382a491ef 0x24d613b893495c3)) (q (w 0x20d25bac1f30549 0x16825d8c24901ba 0x7945b14bf997f2 0x76c0e0829c999b) (w 0xe5415e82bf045e 0x34b614080930122 0x29b26aac2f7189d 0x34c2536c3cf07a2)))) (q (q (q (w 0xff407b4ddf85fe 0x2b1c4bb4de3889e 0x29ce2dc8a72958f 0x1a6f6ccf30c6d) (w 0xf3c6f14def830e 0x7ea6f1c3cd0122 0x2ae435641c5838a 0xd042f1840f1573)) (q (w 0x13bc24d4df38cd6 0x2d0c418811103e2 0x27543e98735054a 0x257c3c8879508ba) (w 0x14b40c384c5064a 0xf041e583cf0a6a 0xf2e07982ff1252 0x25342ec8d8f12dd))) (q (q (w 0x2b1c48a83cb0d2a 0x11c46f1844c8797 0xf3c1e589630d02 0x272c60443cb879a) (w 0xf44675895f129a 0xf4648a83cd079e 0x1e444ea87d3134d 0x139c17f84ef9416)) (q (w 0x258c48a8ac71397 0xf2e1e5896707a2 0x11cc4a68c9b12bd 0x2240d3819308aa) (w 0x24a443b83c10122 0xe4c1ca83cb1152 0x245456382ff0716 0xf2e27384ee8783))))) (q (q (q (q (w 0xf044b383d112c6 0xf0648a8ac705fe 0x203450a43d18d12 0x16b42f5833d0c62) (w 0x9144af44558c2e 0x129c250833b1152 0x278c3598bf70922 0xc7c4b387931006)) (q (w 0x27044bb8a6d0dde 0x178c1c983950716 0x32c45d842458cd2 0x25bc5af81cf16c6) (w 0xb5c45486910bb2 0x19a4576802d048a 0x25ac30285b30bc6 0xe4c04883950716))) (q (q (w 0x24c13883d110f6 0x24541e086a90112 0x1f6c41a87fe89df 0x32c41408ccd01ba) (w 0xb5c16588a9005a 0x24404483950716 0x2260f2887b0726 0x9ec0da800d0ea5)) (q (w 0x2bc4103802704f2 0x1e443ca89d50eba 0x1ae44bb8a6d063e 0x7f42d681f30112) (w 0x13bc2aa8a7312de 0xf4449488770126 0x1762006c231122a 0x3332044c3c10d22)))) (q (q (q (w 0x14420dacba903b6 0x25ac6a1881110a2 0x185c0168aad036a 0x25bc2d681f31946) (w 0xc6417f86750112 0x259c48a80930122 0x25cc37589770de2 0x282a006c3c1001a)) (q (w 0x18e441581b5938a 0x179c17f894d07b6 0x238c48a896b0b66 0x25dc3788967001a) (w 0x35220edc3c10dd6 0x6742eb81ef0c9a 0x328c0168d2d0d8e 0x24c048831905fe))) (q (q (w 0x1bc44b3800d122a 0x16b41e086eb12ee 0x2460ed8a7312de 0x190c3288513194d) (w 0x1d2c57886b30c72 0x1e4c3cb89d513c6 0x1bbc18f89670f22 0x16b422a897714da)) (q (w 0x25cc47182d50bd6 0xf041e8800d0122 0x168c1224093922a 0x25bc53985d912d6) (w 0x2444b982d50126 0xf441e0800d11c6 0x129c564400d922a 0xe541c582eb1152)))))) (q (q (q (q (q (w 0x25bc00689150726 0xf6c4a640918112 0xb1404888e3168e 0x2244b785ad001a) (w 0x2eac4bb40918d3e 0xf0404889670dde 0x25bc00682c5122a 0x364a048c8fd0112)) (q (w 0xf3c6758963058a 0x244335895f079a 0xbac454891511fa 0xe2c1c98395001a) (w 0x24e1fc83368123 0x1bbc4b3819d0ee9 0x2444718bab12ee 0xb1448a83c111fa))) (q (q (w 0x246044896f001a 0x185c4b386ef12ed 0x1d2c3598631094e 0x28843c9879713c6) (w 0xb7c45488e30bd6 0xe541c5809105c2 0xb1448a83c10726 0x2244b785ad001a)) (q (w 0x76e3bc8be28123 0x25dc47e819705f2 0x1bac17188a912ce 0x2444b982ef0de2) (w 0x34162808912de 0xe4c1ca838b122a 0x7cc221400d8782 0x24616b8a208113)))) (q (q (q (w 0xaaa0f7c5eb0d5d 0x12bc3594245943e 0x1bc0af438b8bd2 0x6c4155439381ba) (w 0xf062f486b2872b 0x231a1e6c35d0879 0x534126400d801a 0xf3e6f68324829b)) (q (w 0x26021e8c4e71a09 0x22a221ec98b177e 0x110e26884bb099a 0x22d426784bd18b9) (w 0x2efc4c344559302 0x264c238898a89df 0x144e3078c168a23 0x17662f385b31819))) (q (q (w 0x17623a9c5b30abd 0x2fa22ecc6470c76 0x16e446747798bae 0x1ffe23489528fb7) (w 0x2ae4652480d88ce 0x21de4e4855c906b 0x10b42178a7719b9 0x10b401d842e90f7)) (q (w 0x4345be847e918f 0x23f61748a5291c7 0x30ea48ac33b0869 0x2e4400e8015073a) (w 0x19ec4c54929801a 0x257e33d88ac929b 0x258e0bc86d908a1 0x4c24b3c601049d))))) (q (q (q (q (w 0x25ae0ac8161090e 0x12fc4b7c5fb1b19 0x25de33d891892e7 0x239a50ac679123d) (w 0x344d74a6d8cf6 0x2560068094935f 0x2a92539c00d1509 0x344ff4a77801a)) (q (w 0x7e006801e93ff 0x7246ec00d11b9 0x3400a401d801a 0x2a160068c4c802b) (w 0x361a22bc00d08ad 0x3456a4aa5801a 0x2b1e0068b149573 0x37920efc00d03bd))) (q (q (w 0x346f44ac9801a 0x2c560068df495ab 0x592074c00d01d1 0x344384165801a) (w 0x191431d8b68801b 0x10b4301835890e3 0xbc426886c7118e 0x2416482844c968f)) (q (w 0x2da621a856f0d81 0x2df633084210af9 0x114a529c2f114a5 0x26220c0c3f50302) (w 0x34941904bb18cf6 0x11ac5a54bf7833a 0x2a8c1054b4b8676 0x255c23189889547)))) (q (q (q (w 0x1eb40ca8516989b 0x145e1ed846b1786 0x326e48c8677123d 0xd3a5d8c6791761) (w 0x94451d4ca7899a 0x34160df81fa99bb 0x26024e3c503138d 0x264a692c9830dd6)) (q (w 0x2682696c6eb0dde 0x263a580cd2d1602 0x2c3a696c99b0dde 0x20e26a1c4bf0bf6) (w 0x352636285fb097e 0x361e4ca84cb116d 0x378e4bd84cb1155 0x2cea6f2c67b12f1))) (q (q (w 0x114a59dc6450c76 0x20d26f4c04d00a2 0x17f436048358942 0x544094ded899a) (w 0xcca6fac01d003e 0xd441ce801d003e 0x7c0104df786aa 0x206a6fcc01d002a)) (q (w 0x37f600a801d003e 0x199a6e3cdc70a6d 0x12ec6c64e0187fa 0x6aa702c4cd1c07) (w 0x56c0af81730146 0x133c25e801c9c0f 0x382e2668df89c13 0x10c2706c87f1bed))))))) (q (q (q (q (q (q (w 0x17dc2be4e0f93e6 0x5c00788129c23 0x18842a685a09c27 0x385e37686e09c2b) (w 0x23c25a3c3f5168d 0x375436188b712e6 0x19d45b749738d8a 0x386633a892296df)) (q (w 0xc9a5b8c67516e1 0x19ec4654e1b9452 0x387e2dc8cf69c3b 0x388647485fb1bf1) (w 0x350e44c8d431171 0x1b0a22bc01508ad 0x7c3f64e2385ce 0x262a712c015003a))) (q (q (w 0x2682713c9a10ce6 0xed426a4e298cea 0x38b62fc857c9c57 0x15ea717c03b0af9) (w 0x4940644e318076 0x36c0718c3a9c67 0x256c33989509c6b 0x260c33989789c6f)) (q (w 0x2a660708a989c73 0x33c20b4c1690b81 0x63c28c45c18b72 0x26fc2038b08831f) (w 0x2202203c3411006 0x2c2602280491706 0x24725abc3c516ad 0x78c4734cf18a8e)))) (q (q (q (w 0x38ee4c5881b05aa 0x38f60f081e7104d 0x5c0928b8d0129 0x193436685889c7f) (w 0x20de19b88368b13 0x22aa623c4e5188d 0x16a46624e418886 0x183c36b4e438a76)) (q (w 0x391e27389889c8b 0x732724c48d0801 0x12ec6534e4b841e 0x28961f48a24994f) (w 0x10c2585c66d1615 0x38ca726cd75007a 0x38f414e4e3387fa 0x79c0f087e29c7b))) (q (q (w 0x23ac1a088de9c9f 0xfc2438e2a9ca3 0x38ae037816102b2 0x2c62729c5ff1c45) (w 0x330c2ce8013037e 0x193443b40138a8e 0x543db48778f9a 0x199a72ac5fb003a)) (q (w 0xb1418f4e578502 0x165c0df8cc09cb3 0x5d418c4cc18b3a 0x1a6463b8d009cb7) (w 0x19fc2dc80129cbb 0x397e01b83588027 0x398602280470549 0x2e5a5cacb950b31))))) (q (q (q (q (w 0x19ac4f5c2d713d6 0x3996009891c9cc7 0x382a733c9f908fd 0x27428f4e0b8976) (w 0x13843078bf8813b 0x7ac3288abb0da6 0x2fe634382a50552 0xaa2734c1e30539)) (q (w 0x2dfe13a866516fe 0x7ec2cc4e6b8cbe 0x2a260ee8a889cdb 0x24d266cccd9054d) (w 0x7cc5db4e6f83e6 0x396e1328e5a976f 0x72738c9db0c6d 0x39ce14481251b42))) (q (q (w 0xbfc30b81ad0dad 0x39d61b28012835b 0x2b72393c0b50e4d 0x113c22883670cc2) (w 0x2adc49a80e703d6 0x16240d94add8d02 0x1dec39781f30b5a 0x26aa2c4ca0d10a2)) (q (w 0x16b40d985891456 0x1944578472f8c2e 0x4b22c4c5890e5e 0x1a8c680417b82f6) (w 0x1b4a397c6d70daa 0x356a515cd011a2e 0x17dc5f44d17839e 0x151c33f8cc117be)))) (q (q (q (w 0xb8c0164d5b8b72 0x23bc16588d69cef 0x34a462589089cf3 0x65c25389ea9cf7) (w 0xaa46838b7693d7 0xc8273ec9d5145e 0x199a73fc19705ae 0x3a0e2a78e81850e)) (q (w 0xb0a742c3b70c11 0x1b520bdc2bd02f6 0x117c6464d079a0e 0x18fc2b3445f89ce) (w 0x2acc57845618ac2 0x39c2258bf88c7f 0xcd2225ca2f13aa 0xa7422781e303ba))) (q (q (w 0x112e4ea8e6b0896 0x1c411e812b09a9 0x6b211ec15902b6 0x27020d6c2ff0b12) (w 0xc822c4c6690bc6 0x1b5a5fcc19705a6 0xc8a646c3c9078e 0x13ac0c74e879452)) (q (w 0x16c42f38b80831f 0x1f2c685840e9d13 0xfdc6894d0b900a 0x38462a48e109a27) (w 0x2bc2745c7a306c1 0x7cc6d548419082 0x193c35084b29b57 0x134c30186c68967)))))) (q (q (q (q (q (w 0x3a3e2a485789d1b 0x2fd2748c4eb1a01 0x1cbe680872f0a1e 0xf6624f83d90a3d) (w 0x1b146ea8b9109ad 0x3a563d0834c9d27 0x1ee274bc0550225 0x12b4731461d8c3a)) (q (w 0x3a664578c0b1cc7 0x3a463698e910da9 0x3a6e26984bf069d 0x1b1a74ec0eb0e09) (w 0x180c1a74e9f8bfa 0x3a8e04381aa9d43 0xe961d083a51a15 0x1a8c16d878d0f79))) (q (q (w 0x1f1a350c6a50d42 0x18f45a746a399da 0x960128d1c8f1b 0xa925a7ccd318d1) (w 0x3fe0f8820501fe 0x1e3461f832b1d21 0x33b62338c450822 0x11402180471649)) (q (w 0x26fc39a8cec9a17 0x1e443c98795145e 0x3a96233851f188e 0x85a753c9bf0f19) (w 0x3a440058c750c86 0xf1c30d83d90c26 0x1b4c07684eb09ca 0x3a9406980cf0d4a)))) (q (q (q (w 0x26fc39a87f9188a 0x1e543cc8781145e 0xc9423387910f26 0xf8439c83249d53) (w 0x1fe404e81128e73 0x2763ca87990e6a 0x1f8a755c92518d1 0x22e40b280d701ba)) (q (w 0x9dc10b4ead9132 0x28ac30980090016 0xc243698057188a 0x1e045178735191a) (w 0x119c50587910f2a 0xca2004c6a5033a 0x2e45080d701ba 0x1e1c757c05b1185))) (q (q (w 0x47415d4eb18226 0x1ee437e874304fa 0x10142068c4917a6 0x127c25180d5019e) (w 0x3ac413ec7810926 0x28bc39a86d30c26 0x119c19287910f2a 0x1e403d8077033a)) (q (w 0x1cd46c540798d4a 0x362e0ce87870577 0x275407f89251455 0x230c07fca2f191a) (w 0x1d7439c818f0fde 0x1e5439a8c450f22 0x1e643fc83d9188e 0x63e233819d064a))))) (q (q (q (q (w 0x3aac55d84eb01fd 0x1d744ea80d51812 0x31143c88a2f191a 0xf6462387950e6a) (w 0x67419287990ff2 0x3bc15440ff88ce 0x22fc748872f0ca2 0x1e4451789d501fe)) (q (w 0x311c3ca8735188a 0xc943cc87f907b2 0x3fe0c78467033a 0x7b449c85450e55) (w 0x37042d982050542 0x15163ae873500b2 0x1e8c461836306e5 0x1b342a288bf0f5e))) (q (q (w 0x1474309861709ce 0x3fc1f08ac517ea 0x101420686c70bae 0x311c1ec818f0922) (w 0x1d2c3fc8c8d188a 0x1e5c3cc8a2f0e6a 0x119c19287910f2a 0x3fe06780d5033a)) (q (w 0x31a45a786511ab9 0x190c7554373991a 0x1461888bf1786 0x1b1c2eb872f065a) (w 0x27546858ea50922 0x32343d68793137e 0xf646238791145e 0x43407787990ff2)))) (q (q (q (w 0x67423387950e6a 0x146c58eae800b 0xc943ca87350226 0x3fe07f8467033a) (w 0x1e643fc819d1d49 0x2fe42a2c09d07c3 0x3fe17f80fe8d9b 0x34c0ce84670d99)) (q (w 0x35404e46cd8946 0x1d0c37e872117a6 0x85408e873f0e82 0x2af415b8257036e) (w 0x9dc55b893501d6 0x1fe418486d3188e 0x1e644ea8781145e 0x67423383210f22))) (q (q (w 0xb417c86a5058a 0x22844538c3d05c6 0x2c7204ec2ef10b2 0xbe40ce84670a8a) (w 0x27408ec4a301a6 0x3fe07f82e3005a 0x1d7410ac71f12a5 0x1cae19285458f2a)) (q (w 0x287c1528a650409 0x354067810701fa 0x1c844ea8c668e5f 0xb6c3f0878b0f8e) (w 0x194432786a50d42 0x7c424d473f8c7a 0x24e6103820d18d2 0x85642b87630429)))))))) (q (q (q (q (q (q (w 0x1a44111821f1cd9 0x17ec2a686c30baa 0x1c25f84d31bf2 0x1c843c582db0562) (w 0x1cfc369860f0c36 0x221449b89650d52 0x19fc45788e9119a 0x87c2a2831e843f)) (q (w 0x6640c5872f042a 0x24dc4b2872b030e 0x22bc17781ad1322 0xc9210ac7ff119a) (w 0x300c087421f9b36 0x3a7a2a2c0f31706 0x34846fc454d89a6 0x2d3a39fc5b907f6))) (q (q (w 0x2e0c02a87dd0efe 0x1cfc4c280f30a8a 0x151c1ad8e570a9a 0x221449b89651ab6) (w 0x151633f88cd05de 0x1d6c4ea8c87169d 0x1f843df473f8eb2 0x1ddc3bd89bf0e96)) (q (w 0x81c6368b4f07de 0x179c39f871f18c2 0x15144c7866d0b66 0x24dc4b287030e3a) (w 0x12ca2a2c8cd110a 0x1b5c31e86510d46 0x40c10244b38da6 0x215c3bf8763054a)))) (q (q (q (w 0x15140f8861b0966 0x1cbc35481ad1322 0x22bc39581990316 0x12ce4b28937119a) (w 0x1c9423e83490f79 0x2f7415b86d50822 0x28bc4df85bd15f6 0x1e4c6fc89d50f02)) (q (w 0x124425f84d30f22 0x1a941638aff04ee 0x1cbc2598903000e 0x1cac0c381990316) (w 0x221449b89650d52 0x8543ff88cd115e 0x1caa10ac2ff01fe 0x254a1a4c8cd0326))) (q (q (w 0x12ce3ca8735160e 0xc742a2c19301a6 0x18f610782348b7b 0x7dc27887b10ead) (w 0xbfc1a441f78236 0x279a07fc0ff042a 0x2de210ac69905aa 0xd2633585ef074a)) (q (w 0x178c7488a8d0d59 0x1a6407684e50e72 0x13c606e882e874b 0x6742338d8b19d9) (w 0x1e4c4df8791145e 0x1872351c7950e6a 0x9ec13c86d30dfa 0x275463483730ca2))))) (q (q (q (q (w 0x35474b4373945e 0x1e541b987350c3b 0xc221b9c4670f22 0x112a36bc303141e) (w 0x6d43fe444b87fa 0x20c45038aba836b 0x234a395c4e71b12 0x1ec607f87579776)) (q (w 0x1394505818f0d45 0x67428f869901da 0x3b60da84670942 0x342c28f83490749) (w 0x3ab459788cf117e 0x19ac4f58281058a 0xb2c01682151172 0x1a640ce80ed13ce))) (q (q (w 0x6744fc84670942 0x23ac0b28d6681db 0xbfc076418f9162 0x3b417f87b081db) (w 0x282a076c6cb0806 0x119c1a4cd8b07c2 0x32c1a48eac874b 0xb2c0168281053a)) (q (w 0x27ac4f38215058a 0x1a6433581cf05fe 0x85607684670942 0x2f421a4c4f11169) (w 0xadc075820118da 0x9dc55b893511de 0x1a944a188b505d6 0x1e543ae878113aa)))) (q (q (q (w 0x27bc3c88a2f0612 0x2204ec09d058a 0x2603c8493093e 0x93203cc9c308fd) (w 0x12fc0068ad50446 0x17ec127400d82ae 0x127c1b98a0a8613 0x32c1b9cd8b074a)) (q (w 0x3b40e78281053a 0x22440da8c4712e2 0xbfc0ce84671286 0x311c1b943a5842a) (w 0xdce0ce8467036a 0x7ac34a8c371339 0x24d45bf8af10da6 0x282c3c889d5145e))) (q (q (w 0x1a040ce851909c2 0x198c01682770d4a 0x1da42e186d289e3 0x282c3c88a2f04fa) (w 0xa742788405081a 0x9dc36b83730196 0x262c1d2802d0d4a 0x250c4b881b50e56)) (q (w 0x85407681cf1122 0x282a0dac46705fe 0xa740658d8b000a 0xbfc07681cf0502) (w 0x44a0dac1b508ce 0x275439a893503fe 0x32c50587910f2a 0x119c0ce82ff01da)))))) (q (q (q (q (q (w 0x282a1b9c1b5005a 0x1d043cd43a585fe 0x80a278c6ff13b6 0xcb41958c4906ee) (w 0x1034655827c8b87 0x170c278851f080a 0x7b410081ff0226 0x1b4c30e8c4701d6)) (q (w 0x2adc57d8935134a 0x28bc39a87ad0ff2 0x1e543cc89d50f02 0x342c36b83a50f22) (w 0x4741b9829d04ea 0x73c0da802d0d4a 0x119c0ce82ff01da 0x23bc36688b4836b))) (q (q (w 0x7fe17182df05c2 0x7fc016811d0139 0x1cd43fc8c45188e 0xb144f787950f32) (w 0xbfc10a80ed036a 0xc9204ec467033a 0x674233873907c2 0x1cd47578112836b)) (q (w 0x32c1928795000a 0x3b40e78281053a 0x8544698467033a 0x22002c2ff013a) (w 0x32c3aa81b5058e 0xb408e819d05fe 0x3aa2004c09d000a 0x1d5416384670e72)))) (q (q (q (w 0x258a0dac19d023a 0x124436283930d26 0x1d5416388b9036a 0x199414282830fc6) (w 0x47444c8009053a 0x73c3658005005a 0x854469819d01da 0xbfc39588cb0d02)) (q (w 0x47444c4005813a 0x140ff82ef005a 0xbfc10a809d11a6 0x278c2f186ac800b) (w 0x1a6433583250f26 0x4cc63c8ccd131e 0x3fc4c98e9902ca 0x1b2c00282ff0806))) (q (q (w 0x8f40c3800511d2 0xa740f18021024a 0x4cc0b28c790502 0xbfc4c98e9911d2) (w 0x1444386cb01fe 0x38cc4c240098806 0x39ca04ec0e701e6 0x3604064807107fe)) (q (w 0x22064c1251c0e 0x78c01080c90922 0x23a40b28c79053a 0x3fc4c98e990266) (w 0x100c002828105fe 0x78455740098d96 0x1e4c4f181ee81db 0x19ac0048d2905aa))))) (q (q (q (q (w 0x100c07f89930d32 0x26365800505fe 0x2d42e2847d042d 0xadc5bb86d318fa) (w 0x2adc57d8303157a 0x27543c08a2f138a 0xb2c34c883d1092 0xb2c18f40b584ee)) (q (w 0x5a60b48ab6823b 0x4743c889d50f02 0x2e5c35784a90932 0x27540f68934823b) (w 0x47405ac83d016a 0x22144b2811d84ee 0x4cc34c866b126e 0xb416582ff1d32))) (q (q (w 0x100c07f89930012 0x5a20dac0050d96 0x12a424c816984ee 0x1e044f18b970d5e) (w 0x39ec3c8879313aa 0x2401682cb036a 0x19ac34c8e990266 0x24dc4b280ff1326)) (q (w 0x1b2c201800505fe 0xb4165811c8013 0x24dc442896502ca 0x4cc34c866b11d2) (w 0x3fe00282ff1d32 0x934127825b1571 0x12442eb839302c2 0xb2c05a8b970d5e)))) (q (w 0x845b1806f005a 0x4cc65880ff18f2 0x259433586991d32 0x73c17f8885110e) (w 0x2d600288e90012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8264713367052251471937),(3,990908478737612924),(4,554653961799376716937881264164),(5,89070441619484),(6,626464459966691111982079385749),(9,127008962674886),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1008895386771816544),(18,1582216129874555527191914881294342),(19,1333122667058085893),(22,1523770),(23,12544308438262711230483),(24,1220745),(28,1393944954803470532306562123364968728857985028),(32,89070240825351),(37,69218862224584632934957189),(41,7971868418978875625020946746196004),(43,1720444884563222575),(47,71333560125763488809443477),(48,116561924366468),(50,90673421238057828436123665),(51,1144037465084567750),(60,14130642861308324159520),(64,14942214005766452543494),(68,13208440778806814089257),(71,1450143),(72,175930249584669),(73,959382729979379844),(74,95668115996806),(78,554653661449665383824548954135),(79,1657385143259897873),(80,7046955049),(90,4543725255060752468201939679936553),(91,227054855602195),(96,591806370107132173578044407959),(100,4543804501661673148192130451275923),(116,1035930730243580061),(118,129757943210147),(120,103367511432038939215151135),(122,103374594995274042564943903),(123,10604437650),(124,14362534034),(125,14362591383),(139,85837127663796649277497364),(143,103367511405016790554009622),(149,66801232054392092378579076),(151,1013428677710069917),(166,584364524439560528934246506645),(168,1445712657742348296),(177,56630687825961),(178,102815948365981),(180,28685426421008457350112211866806527905657914875932),(183,436895897998401565),(188,1269911),(189,65893393987040003075834002),(192,9076825023741825818822),(199,68915671471426349287440412),(208,1947304459941199242945950717706246),(212,15033704604),(214,572022030774837289),(217,1720444884832018494),(222,124825206662251983023669283),(226,11678343335),(237,38387195094811725131112480),(239,69219046800125506727731340),(250,1612345848116297775),(251,1137468689340286303850910360659114189786423323),(253,11678310562),(254,15436464295),(257,958536),(265,4686022467964981600297),(267,15768827496442123310264593983873584913044992463107832351424518),(271,3246919725035668291604),(286,23021148760014644191595623666231735954231065100420),(290,421969742677092894486811320950697526165508),(293,527425932905113608858195280020),(297,1053962173263740972),(298,49183545452349638165994009288706891782),(311,1450156),(313,138554371768492),(319,1032478869355459468289701797907),(333,2393611563733162676467502080901140),(338,170428463366166),(342,117654656909353),(343,572010484828954662),(345,3023145),(349,154485746286624),(358,10920940888539839889413),(366,2695465),(384,14757827656764711682078),(385,170432221634591),(387,12819161250),(388,76473228907113437369499788),(394,17047216314),(395,1926992330709070757955680296026116),(404,89070240825411),(407,93694813530964855372251140),(409,887298196832829572),(410,109412279795844),(411,950348591616016516),(412,1022406185653944452),(414,38388006981260940847939644),(419,1932097569207492620),(420,9297888678212663214108),(422,11953868503918762827780),(423,128657491853376),(427,2023623),(428,125358017388676),(431,179226167279687),(432,179227241021511),(433,179227241136199),(434,1753287),(435,1884359),(436,1076457628526428294),(438,1261061227816394772),(452,2150158270771006118235230364327970),(453,1711436583045398557),(454,923326993851793540),(457,8117414164280441520261),(458,11437512777946225729558),(459,986377388634980484),(460,1058434982672908420),(462,128657491853447),(480,1711436584052170812),(485,572010484829003838),(486,846786653983331405525146026057),(487,4058752114562175582240),(488,770037092184147794407211909142),(490,2576168106353045921089012537409544),(491,14499523684190199652358),(492,12986944725439595782176),(494,5111736740246033898665972161036328),(497,12396644407632368042000),(498,15034097868),(499,14027423888),(504,77682892722613247452635286),(505,175932665503806),(512,981902380739747986),(515,69288362297324820596267217313528881188),(520,12544200349672429617172),(521,140203303641304),(524,1540284404713799750),(525,1153060607928795293),(542,9298149886439818182740),(545,1139539363417989148),(549,4605418341294067041751164881784537852169601086),(551,999917878962077846),(554,9298212976966775767068),(555,77077655090088882574966870),(559,12987079838376689066057),(575,12986944728738331959328),(576,129661795582611912733114394),(589,23576488682411871082627081),(597,115758927359171785233547332),(600,2150173130585465956269840052797468),(601,97024561597811309372768276),(620,1135030266232471708),(623,9076870068535266418886),(625,68311208692245968312369315),(631,8412706206637498335318),(633,12913288357932669026334),(634,12913288357932668993566),(635,12913288357382577635358),(643,1008928926708973726),(644,1144037465621479582),(645,1144036915530088606),(648,1135026411431264342),(649,176487656161384),(651,29319919527911917472784413),(670,2048768509300306193827614299308036),(672,423386199433396274),(673,4686036000205347209261),(674,97024561597811310983454749),(678,1139536613564973213),(681,1053968771944571042),(684,3791275063645512544783173149310853765163696132),(688,13134568226422339960868),(694,1657385142522028073),(696,38387896309803694959345724),(706,1657385142992019501),(707,172884213936282963070472437308353587724294),(708,572025878931316796),(717,1071984270166769830),(719,12987070831177568526368),(723,13134568225872584286281),(734,4543497461397588990773582121664541),(735,99135717634043377827258376),(736,1144041314314780870),(748,1603346895064113193),(751,1711436585059000380),(758,141304223744064),(771,1058448727910678691),(774,1139534415213011092),(778,37782916796572980434280480),(782,10330573044776553414661),(783,13503584176538450182190),(786,35667148880644611676225544),(787,131407344877742),(788,139654017663150),(798,11068816619139666124836),(799,940928126220059082455077322793),(805,13134644785965663854597),(811,15101272263),(812,130568490055422470280331314),(823,12987070831177568526401),(837,35666558530789407100928008),(839,17247936584),(848,2576173065970851905684681366274076),(851,8560320698774942154884),(853,8117414155483744403489),(857,1711436585126035516),(859,1108016915744964786),(860,572013781887451177),(876,139653010940059),(878,972894631594852445),(890,207996898847158477818741964804),(891,15952379017738503676527144149050269702),(892,14499438098204019703812),(893,71032730632416633300484259),(894,14647012050793696116740),(896,14794766178158820032578),(897,14610172612439680614406),(898,15089733908562725355524),(899,855787295844180131),(900,4685999976356130570300),(901,2892119),(902,3481897),(903,1265568672647528456),(904,14351918195407746891782),(905,3547417),(906,227054990114866),(908,3350797),(909,15827666720806311919624),(910,14462598659850004201478),(911,162732620193828),(912,14794640053176776130566),(913,129660319644891343849947155),(914,15089787958356128956422),(915,17613609697087759711067297850243203076),(916,126035018231867610875183154),(918,3481929),(919,14124629646590641028565402714695180304),(922,3449113),(924,29319845722916825541640209),(925,11843246584620313190420),(926,89467447428976374003843080),(927,35901445788232843925283958527102350056647018283014),(929,3350811),(931,3416349),(932,3547421),(933,3481969),(934,51676294206979771213604201679762456596),(935,3514697),(936,3514711),(937,107598678076771388835045412),(938,38385793119742474458497052),(939,9297717512835426689086),(942,3449129),(943,71334187369105191335133341),(945,3547433),(946,3186987),(950,3416365),(951,309516445619203629735683063820),(952,3481901),(953,3547437),(954,3800322045598559969312),(956,127008962281581),(959,3547447),(960,3383611),(961,3416379),(962,3547451),(963,10330613578822467092497),(964,1153060608600219836),(966,12544339963460102823956),(967,89070240825423),(974,14093884496543493054526),(976,3252549),(978,3252551),(982,3449161),(983,14499618272979467206722),(986,14352044320389790793794),(987,89070240825416),(988,14610298737421724516418),(989,125358553669749),(990,15053020595190753755202),(992,1153049063056908414),(994,32644723754739032496848916),(996,287228688618555570703380414472),(997,3449173),(999,139103321948317),(1001,3383639),(1003,3579091739247999885344),(1005,128108607602728),(1007,774708206148550700),(1009,89070240825384),(1011,47151686016162544082034716),(1013,1144003375592931454),(1014,1026909785281298532),(1015,12986944727638619004960),(1020,3514721),(1021,729668911339962396),(1025,3416421),(1026,3449189),(1027,3121509),(1030,15033114709),(1032,3449191),(1033,1035916984536039526),(1034,572013784035156041),(1036,38387896309803697845370942),(1037,963859390498111574),(1042,954852191243370580),(1043,89070240825408),(1046,2535603293493636200440489587474482),(1047,1134996176338190460),(1048,188022797295701),(1049,131407546204351),(1050,309521886338974382107000455188),(1051,66498779121444518171295876),(1052,1053962173800874068),(1053,990909029164671124),(1055,4612172460518357303325),(1056,3800484176834748293156),(1061,210562986811454),(1062,8032775075259130370905942308388893),(1069,8117414157133615825029),(1073,140754468700317),(1074,37783211994021603978772509),(1075,12013568058),(1078,125352715067432),(1079,7859155233203050152083),(1080,14020088511400132444189),(1083,103065464543666207076425796),(1085,77380587534779240031101138),(1087,1108014716319056050),(1105,8191327264458147020934),(1108,1053962173263609884),(1117,114856106887287382635020348),(1120,855787295844049043),(1123,990910679573217413),(1134,65893984296366659362726035),(1137,479164100594541446194776162775643109720084),(1146,9445881518899099525266),(1147,9445881507353825304774),(1148,468430991934431270),(1149,1044961022799544357),(1150,1153060607123480733),(1154,74356907868128918665093266),(1159,170432221462547),(1162,990910679572709445),(1171,71333523232275341860118673),(1172,4990052185237375143337307850293410),(1173,1148547113166889158),(1174,76771438561931424862552105),(1176,130870057292402344325283848),(1178,170432825614374),(1180,3457018419702903479643661558974836683833475076),(1182,71782125306129033434434345598039244868),(1184,10920927395333613625352),(1186,812119194395164532798566768648),(1188,1612345298226036777),(1190,138552827412599),(1199,117658214129692),(1203,69218567184781239748165772),(1205,465521675725584822268471689356),(1207,76776124665503221772820606),(1209,77380624540839779907239964),(1211,14362271808),(1233,106389051204313617468227613),(1234,1720444884832141391),(1235,12618969115634441052222),(1236,140752992379096),(1237,108210298332288151586324521),(1238,1589819049121071112),(1239,1013405584475791494),(1240,1004422576154566802),(1241,14020088509751603200059),(1242,1153060608667295957),(1243,2150158270771006118228631549427716),(1244,103366039732245),(1245,12819316881),(1246,1157541660923265108),(1247,3416405),(1248,4686036008454570123324),(1250,3547457),(1251,9408947483511157735574),(1252,3481957),(1253,69825498636353),(1254,12987512183940916641824),(1255,1337604827618181152),(1256,1053968771944571045),(1257,125355869642899),(1258,3383607),(1259,2629943),(1260,202864257892384),(1261,262472608100405034160608231430),(1262,3383655),(1263,954858789118541908),(1264,1108009767845666994),(1265,3416445),(1266,3121473),(1267,37783433305407044301865020),(1268,2924865),(1270,170978420703292),(1271,1441205211435089980),(1272,1062977070778040493),(1273,9076770979996205891733),(1274,106390084249006641569333277),(1275,3763523139640452431888),(1276,194068164886560),(1277,108210298332288151586127894),(1278,959370086669648029),(1279,105015240040582),(1280,114852565098911130903347229),(1281,31435318121604709502599176),(1282,9076798002144061595846),(1284,1153060608197230765),(1285,175928370536510),(1286,3449143),(1288,108203214782563847118798889),(1289,202864794607652),(1290,15436013632),(1291,1139540462392541341),(1292,2629933),(1293,228702781145120),(1294,9408839395470833500310),(1295,193138594917351635189179219972),(1296,175926223011869),(1297,106390158035981836896362528),(1298,124829375932686006701711382),(1299,990912329042010260),(1300,2892097),(1302,1135036313747824796),(1303,3383679),(1304,141304291885153),(1305,3137905),(1306,59489240992254495541658438211455041577),(1307,1873533183275270176),(1308,226503757905980),(1309,2150158270771006118235229424582662),(1310,38387896264763852811149399),(1311,140754468438109),(1312,8560320693827207323812),(1313,9076770979996407218326),(1314,11843246596168608317472),(1315,209461327659040),(1316,4612140935321771122729),(1317,76169337240737896247361660),(1318,1265576370638307350),(1319,1108014715043725475),(1320,1153061708848947263),(1321,1153060607123366045),(1322,3726679198787327860777),(1323,1139534415078768788),(1324,9445872497405053149372),(1325,309521886338974361763350609932),(1326,8302007727800892760212),(1327,2892057),(1328,1585335794821406737),(1329,135255299866787),(1331,1004422574141300882),(1332,1148553160883159135),(1333,227053312196630),(1334,117659287871532),(1335,12986944727638820388893),(1336,15385147560759206051860),(1337,56826413405900393277423750),(1338,1441187618913476640),(1339,1148522920890466438),(1340,3578997150460208988201),(1341,1139538264443338925),(1342,846774598091694228),(1343,139099832082580),(1344,1062977070912282820),(1345,14462814860124271362078),(1346,71335257415371104779002013),(1347,846779546229489727),(1348,8707709982337003790499),(1349,140204712984792),(1351,38388006981259840396427323),(1352,1022438076189417620),(1353,1153060607593242781),(1354,8620633218177509302064873290203209),(1355,76773726363571665916641434),(1356,1139529467410686109),(1357,1139536614571483293),(1358,139642272211003),(1359,1153061707440644286),(1360,1148557008301646014),(1361,6004152845382123041888656372867080),(1362,76473265985269511482540165),(1363,9298167914030587977789),(1364,9297996750854388424749),(1365,140204712886460),(1366,104466155413658),(1368,12544348970109400285204),(1369,1711436584052031539),(1370,32644834448723071877021704),(1371,170432825614358),(1372,797232802361991302),(1373,1720444882952634419),(1374,94905362591999278646181930),(1375,9372022480060139659442),(1376,14020097521899197530172),(1377,631423777755086811763161129138),(1378,1657384043480358929),(1379,842268249014116476),(1380,1067479020399337635),(1381,990912329042010308),(1382,175930383802428),(1383,9445881518900173873371),(1384,3984965138267874074660),(1385,1139531116543770772),(1386,1139541012483776675),(1387,140202900865202),(1388,1139534415078654100),(1389,37783433390988083753132092),(1390,767594763892811544511288172603),(1391,4685968426419526008883),(1392,93699942347398218380722214),(1393,14020088509751603519548),(1394,7708197100478817945883887129821220),(1395,170432221560839),(1396,209461327675452),(1397,37783433390988081605623868),(1398,563013732344012859),(1399,139652339056663),(1400,1396172513494843433),(1401,99135496273106796059893768),(1402,63145550647122476612680803369643114532),(1403,2629913),(1404,3514649),(1405,1396180759630700585),(1406,71334187369106840803901597),(1407,1441187619047694381),(1408,141295700901984),(1409,1333122667326545925),(1410,10330613570576129957908),(1411,10330559527380601536532),(1412,12618536781614682906631),(1413,102762421305910970848714772),(1414,7221379649562506678158901750562836),(1415,128657491853352),(1416,13134568224771998818340),(1417,8671001142324062691491),(1418,69822365944240758481256513),(1419,1144036915530088609),(1420,1040457422232387716),(1421,1441187619047702557),(1422,1441187619047694365),(1423,12986944727638820331552),(1424,2695489),(1425,812119194395110487953636663304),(1426,35666558584832603300478984),(1427,31434469665955660085592072),(1428,3837386673831293558792),(1429,10330613577175347306525),(1430,1031448573240443021),(1431,1031427680707649684),(1432,31434469656948460830851080),(1433,3800322046149255307296),(1434,1445712109395918889),(1435,175928370536508),(1436,3984965147613722910756),(1437,1711436585864306748),(1438,1711436586065633340),(1439,1585320401322975264),(1440,115154464449364470646194244),(1441,170430141284402),(1442,37783211994028202860871740),(1443,76472970778818638163320989),(1444,309521885268959629844599250964),(1445,12101951378661172650025),(1446,23576488659887274667933700),(1447,65304613132088550034312639076890624004),(1448,176477455237170),(1449,391848905736151072),(1450,102763306790159455309414420),(1451,30830265051100522454581254),(1452,8302007727799416422557),(1453,7969952814327913545876),(1454,16576921702),(1455,4280131070491999150116),(1456,3246919723936156663816),(1457,102815948374164),(1458,10330460429496497635336),(1459,972895731307806868),(1460,633901773269419509667746979988),(1461,14020088509750864994333),(1462,16576725078),(1463,17047404663),(1464,17047535735),(1465,19608222541185615862841066156418711620),(1466,1396172513494769686),(1467,14093884498194169839678),(1469,131403183644834),(1470,8707894648615906992292),(1472,1657384043480358985),(1473,103367511405016791560798230),(1474,102762974739760578751537172),(1475,126035128795223068785541180),(1476,9076793500193768792262),(1477,12544308438262644121620),(1478,56825896815999337094086801),(1479,14020088509751536091181),(1480,8154447273364238590130),(1481,9298226489421435977940),(1482,6288156115570992835295302050627634),(1483,14020097521899197399100),(1484,202326179381328),(1485,9445881518899972595902),(1486,10330604571624823054356),(1487,9076838540037124833391),(1488,12987512183940916641872),(1489,1058450378654703789),(1490,837764099160416317),(1491,9445881518899032973502),(1492,139103590645933),(1493,572013781887451195),(1494,202326179414120),(1495,12618104422856315822162),(1496,15436791927),(1497,1148541614803312800),(1498,7708157486397560741648699153154068),(1499,108203214782563847118823465),(1500,19275915537287626663686616996913905672),(1501,76166901865147815436992553),(1502,5973385256),(1503,120960709206164),(1504,23576488637372025310150660),(1505,1477234008990990377),(1506,170432557408318),(1507,4295303177),(1508,93998336303003415255498774),(1509,202326180470888),(1510,4685869343926504292360),(1511,76170591335559747286319145),(1514,128457814215573246764220520),(1515,1032473428561955796014757871636),(1516,436896996973314107),(1517,15952663001186538795149480332208685060),(1518,767561210629697880426195058692),(1519,76775866397583089350754502),(1520,3579051196404516487209),(1521,1720444883556614203),(1522,9445881518899301408958),(1523,116559172567189),(1524,129757876101284),(1525,3984960646212380631081),(1526,8412679162495584509989),(1527,3984951630217771032612),(1528,69825498636347),(1529,5192928282312582165847022609375264),(1531,29319919509901366918627388),(1533,12544308441011288948765),(1534,30528623901011674745012246),(1535,139103859081404),(1536,4058720592114099757088),(1538,59485062437019034739527683273016868868),(1539,15827743316089871466528),(1540,3579051196404516503593),(1541,123155771826209),(1542,881448370804924729788666847273),(1543,14093884482798926438459),(1544,84930765507130335947202580),(1545,14020088509751603200051),(1546,3726679198787327827997),(1547,176478999117928),(1548,31060032055518113646962482346217244499054543667216),(1549,13134568224771998744612),(1550,1153061708849078335),(1551,1441221704109482013),(1552,1139539913710731452),(1553,14020088509750462349341),(1554,3969935580539473968679928652049837540841431076),(1555,1657394489042206821),(1556,13134604256868827963428),(1557,1720444884832018526),(1558,1657384043010400297),(1559,1720444883556638779),(1561,534980375342558108005023515616144156803092),(1562,544755279439118144216222564484),(1564,1585320401054588960),(1565,9076599814069012185220),(1566,139100904849436),(1567,12544182333624384331796),(1568,24696913999),(1569,139100905013276),(1570,153937533730823),(1572,15237560108917600051259),(1573,1441221704109482029),(1574,126458199326809),(1575,11806353092076257107997),(1576,6004202381119869449360043687084073),(1577,10330573033781437038609),(1578,238049166696484),(1579,107598678076773038303813667),(1580,14462819353826145992710),(1581,1153061708850118719),(1582,1135035763589218428),(1583,1333122667058061320),(1584,1333122671084642309),(1585,1062975419295498403),(1586,119686534126683053747322886),(1588,6287839154557777913122190098825220),(1589,1333122667326545955),(1590,983013855540463450477589315590),(1591,1148542164492017842),(1592,564532698138107373520033136656),(1593,425883413369146834369548369936),(1594,12544308438262711230531),(1595,1711436586065502285),(1596,1008895386972848156),(1597,1261061227883520008),(1598,175926223011857),(1599,554629177676250378731163729936),(1600,628911625031406149845175746576),(1601,102762974726249779869425732),(1602,1396172513494917161),(1603,126034354072504369630486533),(1604,314473646569911892749279019088),(1605,386269332112014665571836854288),(1606,210015244378174),(1607,89070979162191),(1608,107598678076774687773073476),(1609,8376937259345317296042598409322533),(1610,1711436583582261277),(1611,89070979162196),(1612,8449599694786998206597),(1613,126458199466048),(1614,1035916984737120284),(1615,37783433354953238614933524),(1616,563005485268607035),(1617,69825901060137),(1618,12544348973407935283220),(1619,1139539363417989184),(1620,4612122914325386453021),(1622,26598766387507588478713864),(1623,468422745060352008),(1624,95118762942611),(1625,7221379650771543236786418746949652),(1626,2892105),(1627,1333204036488601636),(1628,10330559527382212223005),(1629,20771662155537440301522509057554415676),(1630,959364588775964829),(1631,140753059455191),(1632,9076843046387410583717),(1633,1044962122311188642),(1634,107599010100150317097525289),(1635,126035128867282862048190484),(1636,71335183677961896250146981),(1637,37783211994021603979001888),(1638,125906632155284),(1639,1022435876964696212),(1640,77078097811945552831226054),(1641,1769950940862922756),(1642,522474188402171945),(1643,4685909884022617874452),(1644,115463853326544817351016486),(1645,10330573020586693599237),(1646,17614096554156082120569493596040986630),(1647,9335079445721561866444),(1648,2941239),(1649,10805764242),(1650,1134975282328543261),(1651,1148557009711120574),(1652,15638233191),(1653,122060220833990),(1655,309521886338974364513270726688),(1656,127008827539520),(1657,3023169),(1658,32644834489251619695738940),(1659,9076843046387611910310),(1660,139103322153148),(1661,196267724840996),(1662,1153060607526346940),(1663,990910679572963476),(1664,314470320990737138909272211462),(1665,3800322047248162955296),(1666,11678310565),(1667,63475018331581812134511081957924257815),(1668,9372081023559512359128),(1670,292182262275129503884385632276),(1671,8377269068686351266738830792081449),(1672,1153060608667246805),(1673,1139531116745236628),(1674,1108014716453273778),(1675,13134824938198639894629),(1676,990910679707459780),(1677,103367511432038939215175750),(1678,1582216129874555527191914881269764),(1679,140753059381374),(1681,886400735498763035596462563366),(1682,1157541660923494484),(1683,77077212341178725563400278),(1684,1441220604597878829),(1685,107601666485343975495213154),(1686,1157550457016320096),(1687,10330613570576129982484),(1688,314474553264218049226805329980),(1689,35893476559417857741561012497716887612),(1690,1711436585663029308),(1691,1657381293090267177),(1692,10330613570577740668948),(1693,14020088509751603519580),(1694,7708197100478817945883887130083396),(1695,1657393389329227856),(1696,972894631594459229),(1697,76473302842723904415662108),(1698,12655029451596168527964),(1699,4686036001307275001894),(1700,5192923327831383181441316425015380),(1701,1261089811427672072),(1702,973114566983057889694809374724),(1703,1148541614467629206),(1704,8302007727798409789597),(1705,119988322720108006908936196),(1706,1441205211435065373),(1707,1144012722515509374),(1708,1612358492500041766),(1709,1144053409077043398),(1711,1603350193733672996),(1712,66498890031626627358703748),(1713,1157519670690938924),(1714,139100973129882),(1716,309521885305853122939820679188),(1717,77078097798420457411928226),(1718,14020376762668884590700),(1719,14020097521899197136941),(1720,197369720045672),(1721,702630265642000443),(1722,8412688192243149996164),(1723,8191345281055680061597),(1724,7859155234852317593747),(1725,77380661402830224303538390),(1726,74357276816523391701237906),(1727,1026909785482362908),(1728,66497819940297229112336524),(1729,1044961022799282245),(1730,1135032457738616877),(1731,9372085521654668328988),(1733,29319698045379793758879761),(1734,1144042962843959422),(1735,56630687899689),(1736,2023550),(1737,391848905736151069),(1738,1711498158918041660),(1739,1143983581497581609),(1740,68915708495540880294445188),(1742,99135717674576323759620164),(1743,1139531664621289536),(1744,8670816494189718904986),(1745,1950115816007843876),(1746,93998484012079937745469490),(1747,302093037177397444334397669426),(1748,3122224120148755169038531045677327068581494790),(1749,162734633459748),(1750,463926292660985897),(1751,9076843046387409870887),(1752,1153061708849987647),(1753,77380661402827475994263751),(1754,1315885537139257627205136380924981848332894212),(1755,1896153989909913636),(1756,1144039656389091391),(1757,8744815141316982169778),(1758,8080529691580627828893),(1759,10330573020586693541905),(1761,1031427680707567764),(1762,1333121019938185257),(1763,633893310309008310702890549396),(1764,1144040764223438888),(1765,3300661392034747819765687906686853233099538438),(1766,141295700672576),(1767,141295700672519),(1768,1711436585864364092),(1769,1157548810836099116),(1770,140754468577468),(1771,140204712763580),(1772,107599010154195162094927908),(1773,15301681193),(1774,7969952822025031753883),(1775,38388006990260992337256508),(1776,15436906601),(1777,9335047913369357680668),(1778,117661972226132),(1779,959364588775956637),(1780,1108004270019068039),(1781,15301681225),(1782,1153060608197435597),(1783,990908478737317921),(1784,14462679743887837822992),(1785,309521885785499997353873653833),(1786,1053968771273293926),(1787,1053968221517553861),(1788,1053965472738410592),(1789,267426484283577268729335300116),(1790,1053962173935091798),(1791,4584290089683631130798050187018380),(1792,1108009767576944787),(1793,76776124651994072762384510),(1794,9372085528807870210174),(1796,1053963823135039635),(1797,9335106466769972928608),(1798,74357387496987284068671666),(1799,74356907868130568738226372),(1800,1139539913710534820),(1801,126454709936230),(1802,9408947492308324499622),(1803,9408979023553500029150),(1804,17046626368),(1805,194068164870176),(1806,14362271784),(1807,1108012517295702182),(1808,76473302856242410617045036),(1809,1153060608666984621),(1810,1053967671761666148),(1811,1144052858179518583),(1812,139654889177207),(1813,343041848540524302536541294800240064397445),(1814,8671001163216125796516),(1815,8707894651361397219461),(1816,8560320698771720806533),(1818,9076757448853137039494),(1819,139652338999368),(1820,1144031967324332116),(1821,623986463419336248943912165437),(1822,8449455560355388473408),(1823,3813556047655863219273580453986451),(1824,9335106465116342353948),(1825,13134644787066249257001),(1826,1720506457818644542),(1827,8486466114052485292127),(1828,963886882651070610),(1829,8338730053320861573163),(1830,8412688192243150135444),(1831,125905155538984),(1832,1026915278745280556),(1833,1153060608197222573),(1834,76473302829213114191593544),(1835,135255098540219),(1836,175934544551998),(1837,139650795921569),(1838,63140905975321728558710826870551740422),(1839,125358017388685),(1840,20804255751),(1841,38388006841624610300231709),(1842,1040448075443503168),(1843,29319919509897518627930144),(1844,846774598091571333),(1845,93699942347398217106112574),(1847,1396185710385913897),(1848,61146719133637255816206068160781336582),(1849,65893984287358909412515987),(1850,127008962691284),(1851,16980090938),(1852,9297996777242667491372),(1853,96723363565922837632368685),(1854,68625776815248361142013335965778034738),(1855,11806479210458210877469),(1856,1108009767241474211),(1857,1108012516020543651),(1858,1067481769849692332),(1859,1589806406750928928),(1860,1657380194719703085),(1861,215511124738119),(1862,1139523418284466333),(1863,1062978720246833316),(1865,5192923323902374204643377763729564),(1866,14647093138680357363716),(1868,554644290392851331150531534910),(1869,1139539363417530432),(1870,15089733908563060899844),(1872,9335119983066211524672),(1873,123157047681182),(1875,15385138550811373772820),(1878,842255046887669788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22bc60585450649 0x31e207fc00505fe 0x23a407f8133158e 0x2c7207fc005016a) (w 0xc9208ec8af0a8a 0x3400381870966 0xb408e813318f2 0x100c00481cf05fe)) (q (w 0x1405a899311d2 0x37e207fc0ff0196 0x25ac25f808f0612 0x39aa0dac993000e) (w 0x138430785990d2a 0x1b5436981eb130a 0x275451789351686 0x6d40c383250f22))) (q (q (w 0x8403781ad1322 0xa14352811d1d1a 0xb433182750cbe 0x3fc53f8b63053a) (w 0x100c00481cf05fe 0x1405a899311d2 0x3fe74e87bc816b 0x2e5c4c8847716ea)) (q (w 0x28bc4f18be916ee 0x175c2f085f513aa 0x34a44e087910f26 0x22144b2866b05aa) (w 0x47617f8005126e 0x359416182690389 0x395c55f848d0b32 0x36bc36941b58502)))) (q (q (q (w 0x7be4ea8a2f126a 0xb43528aff0f22 0x17dc2fe8df9036a 0x19fc5f485b90a8e) (w 0x4744c981ad1322 0x75436581cf05fe 0x2d40eb898f03a2 0x264a004c0050012)) (q (w 0x2d617682eb1d32 0x4765f48e6f1321 0x4720dac1990e39 0x278c6b685d7052a) (w 0x1e4c4c7802d13aa 0x34a42a182e10f22 0x2d4474866b1d32 0x2d600282ff0012))) (q (q (w 0xbbc4578c0b0b79 0x2416280b51326 0xfa004c00505fe 0xd044c7403f876e) (w 0x1400488cc816b 0x78c0ee87e2800b 0xb8444c40099172 0x7fe24c86b0823b)) (q (w 0x8061f5845b0799 0x280210ac4a90f5d 0x35ba12dc66b05ae 0xb240ed426985aa) (w 0x13240b041db85f2 0x279412d427d802a 0xdce16b8a210613 0xe9665c8af71441))))) (q (q (q (q (w 0x2d821e6c1931cc5 0x333202dc19900b6 0xf8645980e9193a 0xf840b4c1690059) (w 0x278c47686b10932 0x17a42f589d50f02 0x27044cb87910f26 0x1a643358589159a)) (q (w 0x101617f893f12da 0x103625c84c91ce5 0x56c259c06d14e5 0x13c6092840d1b02) (w 0x32745b181e31026 0xa04074c0e91c26 0xb5416588ed005a 0xdcc4598405058a))) (q (q (w 0x101634c8005035a 0x150e4d28a331881 0x13c22a2c0590ded 0x345c46744f1802e) (w 0x3ab45978b6310da 0x2b34165802d0502 0x278c13488b905d6 0x213c44c89c51006)) (q (w 0xbfc0d983cd10ae 0x101446886990cd6 0x16f602e820a880b 0x101446981ad1339) (w 0x151c6288be8880b 0x56a2e1c67f0b72 0x1512351c125081a 0x10c0848107187e)))) (q (q (q (w 0x195e32b85c08d9b 0x7b402a80b10df9 0x78c103820d0fda 0x5946bf8b63039e) (w 0x5a4458893b1112 0x170c49d88eb0f72 0x18ac2eb85e30932 0x34d456086b10c1e)) (q (w 0x1d74369826918ee 0x27543c08a2f13c6 0xc7c3c887930f2a 0x5a634c83730cd6) (w 0x62c0cc8b4f0e39 0x27143b1832518c2 0x1b5e41e884913aa 0x1bf4075827b0551))) (q (q (w 0x2754401864b18ae 0x16cc33587910f26 0x62c0cc87248def 0x1ee43de86f7064a) (w 0x1b5c63b86ad0932 0x16cc33588db10c2 0xcac198855c8dff 0x82c02386d70e57)) (q (w 0xc9431c818b0d9a 0x1d8c3e588050e96 0x21244218845138a 0x1d062d980050a1a) (w 0x31dc30986f70f71 0x186c3a086ad0932 0x16cc33586991032 0x2754401872b1cc2)))))) (q (q (q (q (q (w 0x16cc33587910f26 0x78c09283288def 0x5940058b6302b6 0x10c02386248ed3) (w 0x322c3b48e5d008a 0xc940c3818b0332 0x1ab424884990dee 0x186c37f874118ee)) (q (w 0x19ac2d988190c26 0x1fb2022c69906e6 0x35fc5b181e309e2 0xa0445888eb02ca) (w 0x1bdc2f180448def 0x11634c8373000a 0x10c2a2816d0549 0x2ddc63b820b0c72))) (q (q (w 0x28bc4f1875d0e96 0x1e4c3ca879713aa 0x1a6440c861b0f22 0x82c36686388a8b) (w 0x21143b187cb0e96 0xcd2366c8491086 0x7946668cb101ba 0x12646398c8b162a)) (q (w 0x6643668c770d5a 0x7ac2a283250316 0x184c30d85970b32 0x1428688190c1e) (w 0x155434c83730cd6 0xec03045458a8e 0x2fa42bd86010d9b 0x237c37fc1e5199a)))) (q (q (q (w 0x1d062a385b90806 0x151437f85b711bd 0x100c2a385b90cfe 0x1d043ae871e8a8b) (w 0x21454b46ff8f2a 0x56c1de8073010e 0x1bfc192818702b2 0xa643ef889b024a)) (q (w 0x3b40e781e5007a 0x15142eb857717d2 0x1142dc85470502 0xb1416a82cb005a) (w 0x101436582ff02d2 0x27c2022c69906e6 0x18d42a388e10bae 0x278c3a5896904d2))) (q (q (w 0x213c42985a30b66 0xf0c1e489a50a86 0x1a643358405008a 0x22e47568b62808b) (w 0x19ac4368aea82d3 0x79445c43738d32 0x27042eb85eb17d2 0xdce17f866b06e6)) (q (w 0x3ab40b484f10011 0x22e401684f18502 0xdcc16282d50596 0x1417f83cd1132) (w 0x1662022c405008a 0x25621b9cbe91796 0xf363ca87351972 0x15742a1c65518d1))))) (q (q (q (q (w 0x1e444ea834107be 0x16cc33687931006 0x250c31c89590a8b 0x31843cb874b12e2) (w 0x1bfe3ca875d0b66 0x18b41ef8adf18d1 0x11a402e834106f6 0x31843d6879113aa)) (q (w 0xc7c3ca875d0b66 0x22d406b83488c5b 0x2aec27687b88693 0x2c46348a1f0dfa) (w 0x83441781ed00b2 0xa740e781e3040e 0x179c4778ac70692 0xa0417086ff0bca))) (q (q (w 0x27544b889431122 0x1d746308791145e 0x1d2c2d98c270f2a 0x13b61e688b50f2e) (w 0x1b540f680eb062d 0xc0c49a8ab7056e 0x13b401686a504ee 0x22442d98c61079a)) (q (w 0x28bc3c089d51286 0xc7c3ca875d0f22 0x73c6c18376862f 0x16dc02e871f06b6) (w 0x151c4ac85c108d2 0x1eb418b89990b72 0x100c18f87950eba 0x1b2c20288d305fe)))) (q (q (q (w 0x2b1c1a44317808a 0x73c0eb829d11de 0x1d6a1a4c281116a 0x11a41a0871f17ae) (w 0x318449c43cd8b66 0x19541a58c688dff 0x16cc33687530ace 0x1e2c30d87208acf)) (q (w 0x179c35082db0da6 0x28bc40185670bca 0xd2437f87590eb6 0x25c44a188910562) (w 0x318216dc5b3058a 0x2f7438e81050e7e 0xb6c0168afb156e 0x16cc4b889431122))) (q (q (w 0x1c8c23d8052820b 0x36a438e83ef005e 0x40c08481f1143e 0x19b4397820d040e) (w 0x318457c81990316 0x155c20b402f8b66 0xf5c37c83ef04fe 0x1a9402b84910e3a)) (q (w 0x74c1a4802d000e 0x1c344288c61005e 0x1df450689bf1006 0x66408287770ef6) (w 0x100c0c381930316 0xbfc4b889431122 0x16cc3368317058a 0x2c1a017c04511a6))))))) (q (q (q (q (q (q (w 0x114422589590196 0x23bc27085111316 0xb1c36a8b4301ce 0xb43528277156e) (w 0x13b44ea8a2f0e6a 0xbc19287910f2a 0x234c17f867f0a1a 0xb140228005080a)) (q (w 0xec58c402f862e 0x151c2dc857b053a 0x2302029c2811332 0x1cc04380850632) (w 0x4940ac815b077a 0xa640f381e1105e 0x22d44cc805303ca 0x31742fc8be8810f))) (q (q (w 0x23bc25c84c903ca 0x22d40438e7b000e 0x266419281870326 0x73c65b40878d96) (w 0x144456e410591a6 0x2d0c73a860f09c2 0x1a9413b86d30daa 0x1d740828053005a)) (q (w 0x1e443ca89d5145e 0xb140178999010e 0x143420182ff062e 0xbe0228405000a) (w 0x23b2022c18b18c9 0x14e14088b301d2 0x10346c080711ce5 0x3a60f18b62810f)))) (q (q (q (w 0x1d8c106410581ba 0x73c6608539127a 0xd043e480cb16c6 0xfac079805d0b6a) (w 0xd9445688a51136 0x22084c281058a 0xbac0b48ead010e 0x35da043c8991172)) (q (w 0x21c00484b907fe 0x36d213fc89902d2 0x2a4a16dc18b0332 0x11c44d443178996) (w 0xb4c12943199cea 0x37542fb84b71152 0x22a21a4c6c30d8a 0x26a21dec5fb096e))) (q (q (w 0x39dc36143ff8cae 0x2fac42085d704ee 0x18b42a2440583ae 0x1eb41bd8377065a) (w 0x32bc3c98795190e 0xbfc02e8469063e 0x2bdc60f444b8682 0x1cac5a6447b9972)) (q (w 0x1f3438989c9021e 0x37ec20881f10fa2 0x74c1ef829d0196 0x2fbc55a81cf03b2) (w 0x1b1436184910bae 0x32bc1a0866d0502 0x1b22276c46900ba 0x1b0a288c4c70c06))))) (q (q (q (q (w 0x14441dec6c5077a 0x2f722a2c2c5174a 0x7641ef89d51892 0xc945f78ab50f22) (w 0x1c36481870bae 0x1a9416485450996 0x100c65784ed005a 0x1401786f10d52)) (q (w 0x19b417f805d08d2 0x112e22582c50682 0x22c4276c2ef0f9d 0x23aa2abc005074a) (w 0x12dc1698e250bf6 0x1b143618dd51162 0x22c22b3c2c5062e 0x159c01682c90f9e))) (q (q (w 0x1bc42258557058a 0x112e6ed8005005e 0x26c1d38b4f1be1 0x64c0698639028e) (w 0x1b0c45284910bae 0x143417183170d8a 0x155e43989251296 0x7b4075847d17b5)) (q (w 0x2adc36a8b43056e 0x1a9413b8303126a 0x1d2c6308557005a 0x1e0451787470eba) (w 0x1e4c3ca879713aa 0x143417f8acd0f22 0x376c002802f0de2 0x155e4aa8873124a)))) (q (q (q (w 0x159e46f8ad51ca9 0x375445284b705a6 0xb1418b86c50d86 0xb243e788a48c5b) (w 0x155c162862d005a 0x1401786f10896 0x155e5d588b28897 0xbbc171802d08f6)) (q (w 0x12dc1d288a88caf 0x1b0c3628dd50bee 0x1f3c2ab46a1862e 0x195c350802d08f6) (w 0x100c36586f107fe 0xb1418b834888f7 0x155e2fe82528693 0x28241a487cf1749))) (q (q (w 0x255a32bc6f1058a 0x195c1ff847b0d72 0x11ee37886cb0806 0x112e002802f0896) (w 0x4400d80bb1b31 0x173414082c302f6 0x12dc58746a18c12 0x388c28885fb0d8a)) (q (w 0x12dc35042e785ce 0xb8c36186c51baa 0x37ba173c31705ce 0x1aa444c87550996) (w 0x1b540db81f68dff 0x2af415b8c2f00ae 0x28bc18189351686 0x2c743c889d50f02)))))) (q (q (q (q (q (w 0x143420182770dfe 0xb9c01682f90d4a 0x1401786f10896 0xb243e7889883ef) (w 0xb9c01681f7058a 0x112c002802f0de2 0x12dc2fb8b0e83ef 0xb8c36286c31baa)) (q (w 0xffc5d588d085cf 0xb9c01686cb0cae 0xbc00284030de2 0x2672002c1f70896) (w 0x116c585402f9382 0x6d60c581b483ef 0x232a173c5cb0aa5 0xb2c5d5444b835a))) (q (q (w 0x1c8e0f281688dff 0x9a2395c053120d 0x12aa134c2d515d2 0x3062255c1b30a76) (w 0x432397cb9d170a 0xaa239fc19301a6 0x98c0e2474199a6 0x98e1dc8e5e838b)) (q (w 0x38523aac2831bcd 0x1a0c5cd478b8d06 0x1ec633e8ce68f37 0x2a6a3dfc4c31c15) (w 0xbac1c947e1897e 0x1ffe16b88708727 0x2a22420c2e51ce5 0x1245ab484f85be)))) (q (q (q (w 0x80633b820090a7 0x103233bc2f11d19 0x19a46ec440d85ca 0x226338808890e3) (w 0x371a444c2c91b25 0xeec6a149398982 0x258e2d48bb6927b 0x1a8a006c2f10019)) (q (w 0xa5c02f46a385ca 0x25ae1728e3e80bf 0x9229ec3310a79 0x394c1a440258132) (w 0x84e18582128693 0x101a4d2c66915c9 0xa2404e44078cda 0x1da61758768813b))) (q (q (w 0xf524e1c67b1b4d 0x19a42c343d588c2 0xf7633a83dc8b0f 0x6b24b1c67912c5) (w 0x10c01241ad8ce2 0x101e2328406804b 0x1da20cfc19f0e71 0x8840bd47398266)) (q (w 0x12061f684808ed3 0x275430d81f119b1 0x194415449eb945e 0x280633a800493e3) (w 0x1a9e14e8e310d4d 0x281e00a801f1875 0x1562506c0c71c91 0x200c20a8cb307da))))) (q (q (q (q (w 0x1ccc0e981d9137e 0x11a41a08cb9079a 0x2fba1e6c0d30b66 0x86c0e6441583ae) (w 0x283e1eb81b48ab3 0x154a515ca4d0e7d 0x1572519c5d30396 0x11c2c54a4d8bde)) (q (w 0x70c71a40498092 0xaa40b68c7094cb 0x190c23b83a307be 0x17ac13486b30c72) (w 0x1d2c3c989e313aa 0x1b4c3098b770f2e 0x19d45668791145e 0xdbc31c42698d32))) (q (q (w 0x1d743a58561041a 0x1e4c3ca87971006 0x2e521d1c5e703ae 0x2102544c9d50c1e) (w 0x324546c4cf097a 0x2a5e56a86c69527 0x14b254dc4d110c5 0x1acc31c849107a6)) (q (w 0x14ec6d28af0955f 0x175413581fc9577 0x2e7a0fec22b0c0e 0x19841fa863106ca) (w 0x130c4da887b0bae 0x175c31585c28c0f 0x7ac15386431382 0x1d74369860f0b32)))) (q (q (q (w 0x1e443ca89d5145e 0x151c2dc867f159a 0xe222e1c69905fe 0x2622128c1b704a2) (w 0x17245f443898b86 0x18ae5ef85971982 0x38e24dac03d0665 0x2dda55fc6cb1402)) (q (w 0xb5c258847705fe 0x21c456086ad067e 0x28bc40189e31852 0x178c38f87590eb6) (w 0x23246f586990cd2 0x24bc4a7898112fa 0x143433a800512ba 0x2b1e0b28c968963))) (q (q (w 0xb5c47f88ab16c6 0x178c472858915da 0x25f4464866903ae 0x280456ec1cf1302) (w 0x178c56844b18962 0x2b744bd83db1bd6 0x253c4c0897d1192 0x17c456d4ad19402)) (q (w 0xf5256ec66905aa 0x2b421eac2ff01e6 0x118c4c244b18962 0x78c19b4ad188d6) (w 0x1a040c04adf87f2 0xf5449b4ae588de 0xfe40044ae99266 0x232c2738dde95d7)))))))) (q (q (q (q (q (q (q (w 0x2c2e3658b6f119a 0xcca58ace4d13f9 0x2d5e21688c701b2 0x32f409783f91c75) (w 0xa0447388ad02ca 0x32f456f812e96f3 0x21d446f88a502ca 0x36c3fd4adf8502)) (q (w 0x153c248842f118e 0x1b5c2d086ad0cc2 0x1894307861b03d6 0x228445385e31032) (w 0xbfc334869910b2 0x98c3558a0296ff 0x2d642628435039e 0x14c33f8b7f01c2))) (q (q (w 0x1742da8d8f08c6 0x11cc5bc80f315be 0xd9416b82d5058a 0x38ea355c6cb16de) (w 0x59465e80e11526 0xa0416288e7115a 0x22bc02e83d495bf 0x2a4c0104b79914a)) (q (w 0x384553816503c6 0x272c162828113fa 0x1a643558adf16f2 0x932355c2d705aa) (w 0x1fec1db81dd0442 0x231c06d826306b2 0x1ab42488bbf1a32 0x178c40c861b0dae)))) (q (q (q (w 0x2164450889b114e 0x4bc6ed82ff0cea 0xfd423786690d32 0x2f0c5908a0a8c37) (w 0x444150820a8daf 0x1e5473e87350eba 0x19d417f8a0b0f22 0x2b7e4638d609397)) (q (w 0x1742da846b1395 0x37a44528c0b115e 0x272e237868107ea 0x186c4e580e11629) (w 0x1aac1fa846f0502 0xb5c16a82c50962 0x186e2c482cb005a 0x21bc07d817f1181))) (q (q (w 0x3ab40b48009024a 0xb5c16a82c51132 0x3ab472681688d57 0x11bc1fa82d705aa) (w 0xb2c016861b0d56 0x32b22c4c4b10b12 0x186e0c98db901e6 0x23ac31281f104d1)) (q (w 0x61c0b08ddb05d6 0x98c6dc80f3195a 0x22c407084c5086a 0x19cc36584730c36) (w 0x255402e898708c6 0x1aae1ea898e8c37 0x1744c386990c36 0x1bdc355461b92aa))))) (q (q (q (q (w 0xb2c16a82d7005a 0x1a6402e861b058a 0x2d0a30dc98712aa 0x186c467411f823e) (w 0x352c5b1461b8962 0x82c475802d0542 0x1d740e7826904ee 0x2cc44f58e7d0e6a)) (q (w 0xb5c51087910f2a 0x4bc4588ddb0326 0x1741fa846f1116 0x263a134c67512aa) (w 0x2b941ad82690dae 0x186c4aa86cb1b72 0x9a62c488cf0962 0x27543ae8c61169d))) (q (q (w 0x16c3c88795036a 0x18940f8831f195a 0x44202dc05d0b6a 0x98c21a42a18576) (w 0x38426281610577 0xa840c38193116a 0x2664239805b058a 0x389c448894312e2)) (q (w 0xbfc02e84630d96 0x16264ac898b01e6 0x264c1ea83d11789 0x17417f80f30b12) (w 0x118c3658e270962 0x234c13489591316 0x341c55b43d584d2 0x162651789d50d4a)))) (q (q (q (w 0x36c417854f09c5 0xb41408b6301c6 0x82c0e781eb0b12 0xe8c3ae88ef0e3e) (w 0x64c19287910f2a 0xfd4449812f116a 0x16d402e82ff08de 0x190c15444e392b2)) (q (w 0x138c36b89928c37 0x1b2c71489591332 0x2b941b3835b05fe 0x234c25883d504d2) (w 0xcec68c426984d2 0x37e06f816087ab 0x25fa258cb57085d 0x138e33a86b90b86))) (q (q (w 0x1aae0b28c971999 0xb5416b88e51156 0x232235cca0109c6 0x1ae635c886f9402) (w 0xb2c50084e31191 0x138e13486b9005a 0x2c0c31c83df18d1 0x1e5c4ea875d0e96)) (q (w 0x2b3432187910f2a 0x24fc01785b705fe 0x17ac0d6895712da 0x2a8a017c6cb16e2) (w 0x204c3ae82210a96 0x2b3407180db0f2a 0x1742db81e5199a 0xbc0d6895711da)))))) (q (q (q (q (q (w 0x1c8c45c402f8502 0x185c17f85708d73 0x1b2c5b8802f11a2 0x1094333402f8d32) (w 0xa040f28ccd0af6 0x170e33a85c28ae3 0x1e443218a890e11 0xbfc33a8acd1382)) (q (w 0x15c42e188b90bd6 0xbc33f85b90a8e 0x1c266c788e6805f 0x47e4ea87d3023d) (w 0x2d641fa83651981 0x151c2b8889b025e 0x15c6239867f0b72 0x15c402981ad0d71))) (q (q (w 0xbc16a82d7058a 0xdca017c4e304d2 0xdce10581cf03d6 0x39c1c48b6d1485) (w 0x1e444ea8ab71686 0x2dc437f8277159a 0xbe423986cb06ce 0xdcc38f43898596)) (q (w 0x16e433f805d0b6e 0x19d40f743738a8e 0xb2c2e1838883df 0x15c63c88b1c8713) (w 0x151c0f787911599 0x2eac468867f0b72 0xb2c17c86990712 0x138c134802f005a)))) (q (q (q (w 0x47e079811e805f 0x230a1c4c6811485 0x255a2e1c5ab0b5a 0x1ae62e188d10b6e) (w 0x264237fc3f50ccd 0x1c8e4a989851b1e 0x1b2c5b7844b1311 0x269a4e0c46f0897)) (q (w 0x215c42a877f0ea2 0x27043cec4e70f3a 0xbfc23786990e46 0x330c5208e8090ab) (w 0x19fc2dc85471982 0xbfc42a83dc9383 0x11bc1b289c108b2 0x2754642898890ab))) (q (q (w 0x27bc698879109ce 0x2dbc16582f90e46 0x396414e49cb8d96 0x1b4c2148857138a) (w 0x330c307857b038e 0x151c2cb859d1982 0x2c2c4e5867f0b72 0xb417c82cb16de)) (q (w 0x1b2c237836510aa 0xbc271869904d2 0x2b4423089508853 0x112a42acad112a6) (w 0xf7439186990f3a 0x1b2c684885505fe 0xd9c2a38e5687bb 0x112e1fa868100ce))))) (q (q (q (q (w 0x272a1eec6cb07ba 0xb2c3658b0b1a12 0x7bc3c88c4a8f3b 0x1e4217cc2f911d2) (w 0xd9a4e5c9ef03de 0xb43ce80671a12 0x9a4365842907ba 0x82017c02f09c6)) (q (w 0x18aa1eec0e301b6 0x267433f85b90a8e 0x25641b2898b1b1e 0xa0437f442991a6) (w 0x22d42c4857089c7 0x151c271812f005a 0xfd434081ad133a 0x234c71482ff0852))) (q (q (w 0x11cc44982690d96 0x10a60178a011302 0x138e4c58d8f12b1 0x7ac17f80f31649) (w 0x19fc2dc85470b3a 0x11ac0ce84e3133a 0x262c1b2895900ba 0x9a43658e271326)) (q (w 0x1b5a134c02f0852 0x2604315c06706b6 0x1b2c714800505fe 0x9a4469899312b2) (w 0xbe017842911a6 0x2cc2134c2e113f9 0x17843de442983ae 0x33c38246ff8bea)))) (q (q (q (w 0x1e762348b070c3a 0x3a12134c28104d1 0x1b1c68c8e810aa2 0x13445a382e90962) (w 0xa82174c3f51bd2 0x2a2627688ab0326 0x25ec0ce84e71ccd 0x3cc02e8a891547)) (q (w 0x23244bc894f08c6 0x2a263658b6f000a 0x6b40ce8e471ccd 0x21543658dc90e46) (w 0x73c5b18bec95a3 0x335c59384e70196 0x2c2e0ce805d1cce 0xf444d3870b08fd))) (q (q (w 0x2c2c46580f309ce 0xaea1e8c19d1bd6 0x134407081610d26 0x3cc15081871816) (w 0xf44466898500ba 0x33e43658b6f10aa 0x1efa15dc2e31512 0x12ec35085fb07a2)) (q (w 0x23f46ea86c30d8a 0x1b2c5b788550576 0xaee1718a8919f2 0xf2e4a883cb12a5) (w 0xb8c5448cf90576 0x82c0f586068577 0x1e543cb875d0e96 0x22aa1e8c05d063e))))))) (q (q (q (q (q (q (w 0x25e4444860789da 0x2502385cabf000a 0x144a748fd939e 0x25e24d3c6cb1c6e) (w 0x215455f80051546 0xf9a385c9a70e16 0x14b456c83b1015a 0x44c27080cb0a62)) (q (w 0x1e5451787350daa 0x11cc37883250f22 0x3cc02d43b18986 0x22c442c88a10a8a) (w 0x32bc1d88193115a 0x1743658b6f0de2 0xf4202dc6a51bb6 0x6b41648c4d16da))) (q (q (w 0x1bc402d8463115a 0x2ada02dcddb08e6 0x3cc3c883d193aa 0x15164658899183e) (w 0x269e4568d8f1165 0x13b415d805b0a89 0x4f428f405b8e16 0xf7c38d8985115a)) (q (w 0xac5748bc101e6 0x1fe464681130416 0x1e6451787350eba 0xc9415087910f2a) (w 0x1743528c0b164e 0x4f6349842e8057 0x134414e86650d8a 0x2d0a38dc0e105de)))) (q (q (q (w 0x1d644c289d504ee 0x73c593820d033a 0x1746ed802b0e36 0xae02d88550e16) (w 0x139c607819d00f1 0x215401588cb119a 0x2224452402b80b6 0x212c607405b89da)) (q (w 0x16e4a8805b12a6 0xbc15d802d0056 0x17dc41c402b85fe 0x1b146ea86c3096e) (w 0x1e63788cf908f6 0xd943658d5b15a1 0x1e41e580790577 0x28bc722407985c6))) (q (q (w 0x33e46ad8dc88797 0x1fc2385c36505c6 0x16e42a385970796 0xd943658dc908fe) (w 0x232c46684e71186 0x1438588c88797 0x1b2c03c88cb0ce6 0x195c5d5897e800b)) (q (w 0x1e61b286cb0b82 0x64c0ed8c4d0761 0x2dbc352805d134e 0x6b44ab41db8d96) (w 0x1e42768d5b03b6 0xaec23d83650d96 0x13b42a2405b80b6 0x67433f83ca80f3))))) (q (q (q (q (w 0x118c36588cd1b92 0x16c03c88cb1186 0xbc0158005005a 0x17ec350400585fe) (w 0x1b0c50084b71072 0xb8c67c86c51baa 0x253a015c6f1062e 0x309c393405b9402)) (q (w 0x2af415b8c6118be 0x1e043ae874b156e 0x1e543cb83a313aa 0x84c02e8acd0f22) (w 0x181a03cc2770d4a 0x21f449780790592 0x28046ed805b12fa 0x10b414b8a5883b7))) (q (q (w 0xfd43068cdf0986 0x11c437881db0427 0xbfc017802b005a 0x2b14680402b800a) (w 0x156c3a584eb09ca 0x2c9c73383cf067e 0x11ac1ed8a790f2e 0x24bc4bd8a0b033a)) (q (w 0x174500897d10fa 0xd9a0edcddb00b6 0xa740338e351d06 0xfd46f4828105c6) (w 0x393215dc46f0d02 0x37a415d831794ca 0x76c23783f51cae 0xcfe34086cb0502)))) (q (q (q (w 0x24dc45782c900f1 0x1d741058047131e 0x17460583250f2a 0x11bc54c86cb0c56) (w 0x1e4433a8588808f 0x254c4528c4f00f3 0xfd454c8de9008e 0x376c34081db08de)) (q (w 0xbc015833f005a 0x23f2015c00505fe 0x84c4374047858e 0x395a0edc4710de2) (w 0x1a0414082bb062e 0xdc2109c3f508de 0x2c7c1ad849107aa 0x13843d687f9140a))) (q (q (w 0x2c745fb87950f32 0x6743408deb07b6 0xb2446188cd08d6 0xb42378a991132) (w 0x1b2c50088c90426 0xbfc00281db10be 0x25fa015c02b005e 0x1bc41ff847b035a)) (q (w 0x17044bf41ad8d96 0x6741e7835b0c2e 0x25ec2db83db0dae 0xbfc365805b1402) (w 0x16e017802b035a 0x183426182970d89 0x76e22581ad8de2 0x29ec17c8ba51395)))))) (q (q (q (q (q (w 0x19c1b385b90a8e 0x6b40ed802d0d4a 0x11bc17f86cb1532 0x1a04015802f00b6) (w 0x1e458e405b800a 0x2a640ed8899005a 0xfd442f82ff0d96 0x16c50088c908de)) (q (w 0x16002802b005e 0x11a015c5cd0585 0xb7c44d402f80ba 0x278c59e404785c2) (w 0x1e62d284aa80b7 0x6b6330854f15bd 0x76e59b8a190469 0x1b1a109c54b1c69))) (q (q (w 0x118451142bb85c6 0x240417088ac85f3 0xc5e24c8c8285ff 0x2c1a19fccc90af1) (w 0xb545544371830e 0x21021e5ce790763 0x1a8a1e7cd8100e2 0x5c06b8d810966)) (q (w 0xe42ae43d58502 0xe618b853d0ac6 0x7fa1ffc53d0ac5 0x12a41e041ff8d3a) (w 0x7fe33581fe8783 0x2304225c00902d1 0x1cf223dc0471132 0xeac38044ab8546)))) (q (q (q (w 0x1acc5c38c750d36 0x7fc4df866b0d62 0x12ac5b043ab93c6 0x1d7402c80470502) (w 0x32c23d8c7d0f2a 0x24944db44b385ea 0x1a6c1e082ab03da 0x10243588ab30c8a)) (q (w 0x7fc25984690202 0x1e443c989d513c6 0xbd403b847b18fa 0x1de06a80cf0cd6) (w 0x24cc080c6ef153d 0x28ec6408c7f0967 0x1f4c4188d3509d7 0x1fa427983270f22))) (q (q (w 0x19ac17a80050e42 0x2c222a2c4a103fe 0x373c3988a9f0fa6 0x15146228895110a) (w 0x151625082f5000a 0x28ec6398b2f1275 0x17061408d351676 0x22146e78a9f1101)) (q (w 0x19ec2e08607912a 0xbd400284a10a8a 0x15160ff80cb0cd6 0x31cc59785e318e1) (w 0x1ac4359869b0b83 0x11c140866b0a8a 0xf040ff80770196 0xf042e04545948e))))) (q (q (q (q (w 0x7fc35886b30d36 0x291c02382810cd6 0x32c03b85450812 0x2bdc63e407785fa) (w 0xf0460c440998a6 0x278c39a81ff1a6a 0xc9c3c98795137e 0xbd423d84090cd6)) (q (w 0x12ac085454580ee 0x1643ca87350eba 0x126424045c198fa 0xf0427544818d3a) (w 0x1e4c4f181ff1a6a 0xa0433585c1064e 0x181c23d8077008e 0xbd42a2846708ba))) (q (q (w 0x151c35344eb800a 0x23a21f0c28107c2 0x16b469683e11ba6 0x168c0e786970b66) (w 0x42c151820b040a 0x1643ca87350eba 0x11ec023840318fa 0x3644233845905ea)) (q (w 0x17bc3594205800a 0x7fc2ef8a3b0952 0x11c37b898e87c3 0x322c0b2800a8b83) (w 0x34d41e08c731476 0xc9c3c989e303fe 0x1dc33584eb040a 0x1514233845d0c0e)))) (q (q (q (w 0x167a005c00505ea 0x2a03bca710fe6 0x96a005c2fb05fa 0x1e4c4df89e30f1a) (w 0x81625680d3064e 0x23a44738dd3153d 0x45455688f104b7 0x286c25687470282)) (q (w 0x14102846708ba 0x2e00580d305ea 0x6e632381b90555 0x10245b080cb0955) (w 0x16419387950eba 0x12a42fa8cca840b 0x26e408944098cd6 0x8dc11a8025039e))) (q (q (w 0x9614082bd041e 0xbfc45b8101115d 0x2332255c2b105c2 0x168c275c8d50826) (w 0x116468e809b0c72 0x1cd417d82fd004a 0x181c3cb874b0f2a 0x83c11b82350052)) (q (w 0xa0417a84ab057a 0x9619387930eda 0x12ce49b84b3128d 0x74425980b7136d) (w 0x8dc11a8029004a 0xafc15e8115041e 0xbd400286070956 0x1e4c3b687910502))))))))) (q (q (q (q (q (q (q (q (w 0xcb43d74025864e 0x3cc2798b830fca 0x117400282fd1062 0x18546e880250a8b) (w 0x7fc5c784090bd6 0x1e443c987d313c6 0x96005866b064e 0x2c33585eb1995)) (q (w 0x8d2005c025095a 0x1dcc37e82370052 0x9641e8849016e 0x7fc5c782150d65) (w 0x211a10ac66b004a 0x102637f81ff0902 0xaac22c80fd0821 0x168c30f858309d6))) (q (q (w 0xe9c1d68b450c6a 0x34740d883810952 0x1f2c3a58237046a 0x210c42289d50ee6) (w 0x2074335883d1092 0x9e400185eb0102 0x2e3c1e087ae8007 0x83c10a800303fe)) (q (w 0x12cc15f82bd022a 0x17ac140866b0956 0x181c02281b50c0e 0x64c0ce81990316) (w 0x334c1ca4003800a 0x1140da8029004a 0x1dcc5848237046a 0x20f442489d50fa6)))) (q (q (q (w 0x11642e8a3a804b 0x7fc5c786b30952 0x6640c5866b004a 0x6e44164025917e) (w 0x126406a83d719a6 0x151439781b50d3a 0x1c4c3e588311612 0x212442189d50fa6)) (q (w 0x6740cc866b107a 0x11741f5843705f6 0x11207ec67b01e6 0x17d42f080fd03fe) (w 0xaf408a820f004a 0xa0408e88bf057e 0x10dc0c981990316 0xc33d80f308ba))) (q (q (w 0xe17a800b05f6 0x13cc1bf838701f9 0x2e0c390832d0fd2 0x20f43e988311612) (w 0x6740cc818b000a 0x3cc22e843705f6 0xa403440258cf6 0x2b8a014c237046a)) (q (w 0x1dac3b881bd108a 0x9e40e881ed046a 0x83c204866b042a 0x12cc15f82bd022a) (w 0x13d430382810956 0x1c0c392871d0fd2 0x862022c6070e42 0x12a4155802903da))))) (q (q (q (q (w 0x2e3c35786b30ca2 0x1dfc3b985eb0cd6 0x1c5c27988310fba 0x20438887e90ece) (w 0x7fc33d80f30e42 0x2060e5866680d3 0x1b8c15e840116f6 0xb8407ecdbd1182)) (q (w 0x216444a8dcf1b22 0x11421b802500d2 0xbd4002840305f6 0x62c0c982810562) (w 0x8c4005819d0332 0x39a461d40038006 0x22bc4438c791182 0x1c1c14086850202))) (q (q (w 0x1324038885a808b 0x48c22b881b00d3 0x22b44c28dbd1182 0x96c3838225008a) (w 0xa0402382bd057e 0x363403487ea823b 0x1c1c1128dbd1182 0x4744ca88f1116e)) (q (w 0x4760238281057a 0x23a46e98d9101f9 0x6c602382811136 0x12a457387391475) (w 0x1acc328869b0922 0x6e60ff866b0d5e 0x189c2f185470b81 0x874112867b0372)))) (q (q (q (w 0x6e61408047057a 0xf8405d8b2f0b81 0x6e44508859025a 0x5f441887dd0efe) (w 0x2f946d886e309c2 0xbec0cc818b0dde 0xafc5068667004a 0x47421b81b11b22)) (q (w 0xbd414080470806 0x61c0c9819d0006 0xce20dcc0050016 0x221c63c88c11cd2) (w 0x364433381b9115e 0x10dc50681b10e0e 0x61c0ce82bf023a 0x64c0018047000a))) (q (q (w 0x100c14082f50016 0x1fac06e8b2e8373 0xf8438388c10b82 0x22544a388f1116e) (w 0xa0417d80250372 0x47402381990316 0x61c0c9819d0006 0xe00282f50016)) (q (w 0x2e06e81e70539 0x2e4c71580a9124d 0x472012c16103c6 0x2a616a82d7000a) (w 0x1408ec4030361 0x6c621b82d505ae 0x78c02e88750671 0x32c389829d0222)))))) (q (q (q (q (q (w 0x13844188d0d0fba 0x364437786671b62 0x11741f5800508f6 0x10dc506867b01e6) (w 0xbd43838403057e 0xb5416b81b98502 0xc6c05481b11182 0x6f617a8003058a)) (q (w 0x8404a806f0049 0x8740de888718f2 0x100c05481b10e0e 0x36f415e82d70d52) (w 0xb1415f81231182 0x9614082f50006 0x99c5bd8019135d 0x239c34284fd0dd2))) (q (q (w 0x14ac22740a9954e 0x14440d84fd153e 0x249a0d8c9af001e 0x2ae40f180a7007e) (w 0x221c0108df90356 0x89410e81b1007f 0x36f415e80a90e0e 0x52c0a481231182)) (q (w 0x29e14082c5057e 0x29c21b82d70239 0xa0416282bf02f2 0x6e2054c6a905aa) (w 0x230416b811d8636 0xb540bc80a70152 0xafc01280050d52 0xc162828105ea)))) (q (q (q (w 0x1c1c112821d007e 0x940a4814b0152 0x146de88c10246 0xc16282bf057a) (w 0x22b2012c28105ea 0x226c4578101023a 0x9417a82c505aa 0x42201fc00305ae)) (q (w 0x199c37189d10b1e 0x11ec6c886ef053a 0xaf411288af000a 0x117420182bf141a) (w 0xa0459788b1115a 0xfc05d82c51136 0x19ac01288af0202 0xb1415f82d505ae))) (q (q (w 0x9614082f50006 0x1fac6c689af00d1 0x89410e8dbd1182 0x265447888b70e0e) (w 0x1415e8025112e 0xb5c162828105ea 0x237a012c00305aa 0xb5416b847b1492)) (q (w 0xfe3ef800b11d6 0x230415e82d5044e 0x1be2034c281058a 0x1f4405b87130c3a) (w 0x199c1f48b550f8e 0xf5c233828108f6 0x1c746c888db10c2 0x6bc0e58095012e))))) (q (q (q (q (w 0x1a401f88610032 0xc6c00282fb05fa 0xaf401282d505ae 0xafc09188c1022a) (w 0xa0417a8003058a 0x1804138805e807f 0x1edc6088d3880bf 0x374065805f031e)) (q (w 0x364461d8083073a 0x11ec250828101ba 0x29243db405f800a 0x2cbc5b181e30fda) (w 0xb5416b847b00be 0x1c1c4608dbd004a 0xaf401f821d044a 0xbd400182c5057e))) (q (q (w 0x3004452403f8502 0x5f4374805f8c1e 0x17c561406985ea 0xc6c23d8069025a) (w 0xa0417a82c5057e 0x229202fc2d705aa 0x2cbc458847b1492 0xbd415f805f0176)) (q (w 0xb1416a889b0502 0xc01f802505ae 0x4143f540258cfa 0x23c445b87071182) (w 0xb1417a8005004a 0xe00182d505ae 0x299a012c0dd1cd1 0x9f43c7403f8916)))) (q (q (q (w 0x26bc383806d191e 0x48c13385d1012a 0x36f446082bf057a 0x3f443c828105c2) (w 0x17e371828105c2 0x12b46b486450535 0x17c45382d701a6 0x1bbc4b083eb08ba)) (q (w 0xf1433584030202 0x146c88975078e 0x7040f38c3a80bf 0x32c2f8829d12d2) (w 0xf1c16a80770d66 0x12840028d9110f2 0x119c61c87f313c6 0x9461d4069833a))) (q (q (w 0xaf40348c730e0e 0x1ec14082e11182 0xe0c1be807f00fa 0x146c88879070a) (w 0x1da034c05f12ca 0x1a445382d701a6 0xf1c02f8965033a 0xb2001c2f50006)) (q (w 0xe001805f85ee 0x1a61e28d1b12c1 0x390c0eb8da31015 0x11c447b40778b52) (w 0x2a63878110814f 0x37f2034c3c700d1 0x7c4944105896e 0x375436285030ba2))))))) (q (q (q (q (q (q (w 0x42615e86e50dc6 0x41208ec4a30281 0x1b0c36282bd0b9a 0x262c37682e31baa) (w 0xc17a81010502 0x234c5f08958820b 0x41608280031326 0x41417186eb0211)) (q (w 0x41614082f50d0a 0x1b142e88b911bf9 0xaf437587b11bae 0xbd4082898b05c6) (w 0x41601682810006 0x4064c581011325 0x4262d981d7040d 0x412096c01d140d))) (q (q (w 0x94525410585ee 0x22d417080fd0297 0x20c43ee87130e7e 0xbd420186e509c2) (w 0xa04079845d086e 0x63e00182f71212 0x126c4ea80b70489 0x2d84102879100aa)) (q (w 0x234c15f8115166e 0x250c4b882f505c2 0x242414082fd05f6 0x2de0ce800305ee) (w 0x6c639a8795166d 0x2c0405b88b50e7e 0x10dc4a680f3031e 0x146c8800308ba)))) (q (q (q (w 0x6c6be40b7820a 0xbbc20d41058392 0x6f61768a088373 0x1744096c39d0259) (w 0xb8c15e848b1baa 0x1b8c02f82811aca 0x1bac33e82f50dca 0x174413386268393)) (q (w 0x81e1718e92840b 0x375436185c90259 0x1b8c3628ba7042b 0x2de0e480b6844f) (w 0xc6c4698c0112b1 0x1a1437180b70c1e 0x5820e4c00305ea 0x1a4407642379d46))) (q (q (w 0x256212dc00b105e 0xa040a5427d94aa 0xedc348857a8297 0x36ec0e0801f0396) (w 0x36f4005825b105e 0x9f44cc425b8502 0x234c0a588ef04b6 0x242414082bd1182)) (q (w 0x22d212dc2f505ee 0x4040e4825b19ca 0x262c05b82c505ea 0x1bbc0c741018006) (w 0x35aa0c7c0051b22 0x48c33385070396 0xafc6de814b0802 0x52e14082bd1182))))) (q (q (q (q (w 0x189c04d858110a5 0x5bc20c813f0a3e 0x1f4c3a387f50dd2 0x1ccc39a84e111a6) (w 0xbec17e821d0e62 0x174c477836d0fae 0x199c16980d30946 0x52c08a8a0d116a)) (q (w 0x242414082bd057e 0x36440c7899305ee 0xb1417a80050806 0x10dc00180b70636) (w 0x406080845d07d6 0x89a09fc237045d 0x183c534414b8dd6 0x52a0c7c6370a3a))) (q (q (w 0x2dc16282f51b22 0x240a05bc101000a 0xa0402f410185ee 0x36ec6c6405f816e) (w 0x375436184b7016f 0xbd414082e30d8a 0xbdc48580031342 0x1b0a0e4c00500be)) (q (w 0x81c0948dd5016e 0x2de1408d6505c6 0x268417a84030392 0x17c17b890b0006) (w 0xb244b941c9800a 0x502103c2c5058e 0x1b1a0a0c19301a6 0x8de45b8d8705de)))) (q (q (q (w 0x2c0ed85e71335 0x70411287eb11e2 0x134c14e8d8d039e 0x359458088c1029e) (w 0xb8c15e820f1722 0x288212dc2811342 0x5060a087470f26 0x454248825b116e)) (q (w 0xbdc0168d650576 0x72402f89a105ea 0x23c212dc0050006 0xb4c6c6890b1746) (w 0x8dc25b84c70592 0x8de16286c7132a 0x2c4cf8dad1335 0x7ec1cc88d50b32))) (q (q (w 0x8a42e9869111e2 0x363411285d10456 0x364444b84d31182 0x2e1408b91057a) (w 0x22dc46a816f12b5 0x1b1c17b890b0016 0xbd412d8237058a 0x724002805f1342)) (q (w 0x75c46a41fb8006 0x180c4cd88f103b6 0x36ec6c6820f0a9a 0xb41408dbd057a) (w 0x1aec2eb82f505ee 0x724580805f1342 0x7ec45b80050006 0x5020edc00500be)))))) (q (q (q (q (q (w 0xbdc0168d65022a 0xc02f89a105ea 0x2c040ed84a3000a 0x45600280030392) (w 0x23c446a841512b5 0x36342a686031336 0x242c1408dbd1b76 0x17c4d082f505ee)) (q (w 0x22dc2eb80050006 0x11420a0c00500be 0x5e46c683fb0d26 0xa046dd86030db2) (w 0xb4c48588f11aca 0x364437881410592 0x1aec4c682f5022a 0xc02f89a103f6))) (q (q (w 0x4fa0a0c1c9000a 0x363406e8025077e 0x174c0e583390d8e 0x48c15e8e570016) (w 0x2dc1408a0d0252 0xbdc48588c11aca 0x364444b82f50806 0x17c45b89a10f9e)) (q (w 0x50421b80050006 0x166a005c115058a 0x180c173892917fe 0x2e0c1ad81fb0bfe) (w 0x18a439f87310fa6 0x395c10e822501e6 0x283415e8b6f038a 0x23c46b282810e0e)))) (q (q (q (w 0x2c16482d31216 0x268417a84031b22 0x10dc002800300be 0x454162814108ba) (w 0x19bc07784f68007 0xeac3fc82a90fd2 0x1e443c9879913aa 0xc8432886450d3a)) (q (w 0x2e0ce84a113ce 0x2a02fc0ef19b9 0x28e2005c003000a 0x19445a840b78006) (w 0xc0ce89e70642 0x1f941eb8c32822b 0x5ac2e381bb09e6 0x164c1b3413f88fa))) (q (q (w 0x32fc27e80a70dc2 0x30e400541418dde 0x67419087990ff2 0x146c881408377) (w 0x7140dd88cc838b 0x7265de88cb0006 0x27544f18c131685 0x17ac18f87910f26)) (q (w 0x21c27d827e83b7 0x21e335800303b6 0xb413b8715016d 0x2332043c003010e) (w 0x4fa043c087022a 0x1d4415a82b71612 0xf1c1988783137e 0x15044e187770efa))))) (q (q (q (q (w 0x10dc07982770552 0x72205bc45d07d6 0x1a7c05b4087810e 0x230418789ae816f) (w 0x9440d80d70d46 0x4fe140888302ca 0x726377831906cd 0x7ee5788ce11291)) (q (w 0x1944153805f0551 0x25c3578dd10052 0x3f44738a770bd6 0xb417f8281027e) (w 0x1c5c44188810dde 0x24cc4b08d350f6a 0x261c18c89888053 0x1a7c13b8b3d15e2))) (q (q (w 0x278c1e081ff0052 0x1e443c989d50eda 0x100c37781c5063e 0x19ac0028d910006) (w 0xc0dd4029810e 0x9ec13c89b680bf 0x34d41e081ff004e 0x27544f1875d15e2)) (q (w 0x7cc3c887930f2a 0x22144c8831f0b5a 0x6ee335893712ca 0xdda02fc46700bd) (w 0x1742db8373016a 0x1e941b1895308d2 0x34d41e081ff0f72 0x278c3ae87ad0e96)))) (q (q (q (w 0x16043c987950f2e 0x24dc4b281bb063e 0xa4335800300be 0x119c0054029810e) (w 0x229c4568141115e 0x2e0028d910052 0x14a014c0d5143d 0x27b45ba405383b6)) (q (w 0x14e07982e100a6 0x17e33d866b016d 0xcb4087827b0051 0x1cd45a182a500d2) (w 0x1e544ea87d3023e 0x62c0cc831f0f22 0x117421b8003195a 0x174014c0f30cf6))) (q (q (w 0x47c5a78e8a80d3 0x1e4402a805913aa 0x252c439831f0052 0x19ec22e8069124a) (w 0xb402985810006 0x19ac001800500be 0xa600580870a1a 0x2d0c06484911565)) (q (w 0x27544f18c791876 0x1e443c98165004a 0xc7c14082e111d2 0x17c443802d03b6) (w 0x146c88003022a 0xa600580290cd6 0x1ebc37e81b50c39 0x9ec13c81f10f72)))))))) (q (q (q (q (w 0xa9469a83c103fe 0x27544f187351686 0xc7c3c887930f2a 0x228442c88a701e6) (w 0xc005845d0052 0x2ff2005c0870cd6 0xa7416d8029839e 0x1f2406580cf01aa)) (q (w 0xc644cc866d0682 0x363c02e85b7133a 0x25c4001840312b2 0x11741f588d31286) (w 0x10341ea405381e6 0x2534029405f824a 0xb84029c1411316 0x1bbc0028d910502))) (q (q (w 0x7ec6d9899c80d3 0x29c1ad81c91332 0x1bbc2018cbf09fa 0x7c4507408791a6) (w 0x16dc3128c5f021e 0x256405ac00300ba 0x1dec3be870d15f2 0x11740798b531686)) (q (w 0x9dc043898b129a 0xc46980691212 0x25c444880051b22 0x2c46940699286) (w 0x4560a8831c816f 0x3bc30c80591b95 0x26ac08a827b04f2 0x7cc2d68af116ea)))) (q (q (q (w 0x2eec05b41158006 0x22d400180691326 0x179c20a400b8016 0x229405389a680d3) (w 0x2de44c81c90632 0x30f444d8dd70779 0x1a445241518dda 0x100c44c80b71162)) (q (w 0x6ee37681b902a2 0x2f843db41c58016 0x7c00a801d161e 0x375436185f71bf2) (w 0x72643184bf05de 0x1b843cc84e1180d 0x119c2e4832103b7 0x7244c78e25033a))) (q (q (w 0xbbc6ea86c30006 0x364443184bf0922 0x33d446641c9800a 0x1a471041fb8bae) (w 0xc6f581fb17c2 0x76c59b40698aaa 0x2c3c0ce84670b92 0x2cda0edc491119a)) (q (w 0x20344a9819d148a 0x876202899083f7 0x172437084e103f5 0x146c882310c12) (w 0x1fb8aaa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5704785983),(2,1040449),(3,990908478737612924),(4,90719507546152),(5,9408974431431575437340),(6,76472712330718781350584469),(9,127008962674886),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1008895386771816544),(18,846774598091645061),(19,1333122667058085893),(20,49871916697763244920799254),(21,8744815140217403359386),(22,1523770),(23,250085953230210767709813415968),(24,1220745),(28,17879270029863546260076370463505778473528311694397320049246212),(31,122606016749714),(32,89070240825351),(34,631414406808957754072216895516),(35,103916398542876),(36,13208400238713586335751),(37,69218862224584632934957189),(41,42540468503562376148499498485552947265),(43,1720444884563222575),(45,1878069772278341692),(47,8301881612715192197267),(48,116561924366468),(50,90673421238057828436123665),(51,1144037465084567750),(52,42041642852437061510219226594754961468),(59,4612149944717364502566),(60,314473646496115906506205462590),(64,1108000969000837283),(67,5172638445068215699240057089540146),(68,1612358492500041769),(71,1450143),(72,175930249584669),(73,959382729979379844),(74,95668115996806),(78,67706745687849316379262999),(79,1657385143259897873),(80,7046955049),(83,1153061707440644294),(84,31435318121605809014226952),(90,27040902555577398692842530256976139519333973016582),(91,77380661326261883006844956),(96,591806370107132173578044407959),(100,4543804501661673148192130451275923),(111,66498779238544706290942085),(116,102815948243077),(118,129757943210147),(120,103367511432038939215151135),(122,103374594995274042564943903),(123,10604437650),(124,14362534034),(125,14362591383),(126,348491517859409295695148523011759844720797),(127,2150158270771006118228631884972036),(128,1008908577555357759),(130,74356981650602712045510819),(132,1333121018059104294),(138,487335863019468829190723623986457045368838),(139,85837127663796649277497364),(142,703179261901438377002587602964),(143,15237542078024470020158),(149,66801232054392092378579076),(150,1108014165824995506),(151,1013428677710069917),(158,1157546064809181332),(159,631417430008950506183212638294),(160,140204243165399),(165,9408979023550278500530),(166,584364524439560528934246506645),(168,9408979012003123527708),(177,56630687825961),(178,102815948365981),(180,842263293224878108),(183,436895897998401565),(188,1269911),(189,65893393987040003075834002),(192,9076825023741825818822),(199,61151627845710391525245769801242640416),(207,3579082729848245305361),(208,1947304459941199242945950717706246),(212,15033704604),(214,8523418200130002264198),(216,154487893794876),(217,1720444884832018494),(218,14462598670296438546438),(220,140754468741277),(221,1148557008300580892),(222,140754468774061),(226,9408852834241636433948),(228,5192928284427686111561134845206588),(237,2854842514304747475475471913764381890181562408),(239,69219046800125506727731340),(247,8377244302933689243479354057932859),(250,1612345848116297775),(251,12544240881519320178708),(253,2854842512809102259338720089912995684603625517),(254,71335294362929936456777891),(255,1711436583985127484),(256,12618036868861838139465),(257,958536),(258,16040902827),(259,77380624540805690953277499),(265,74357387537519678567129222),(266,77380587615854478818246834),(267,15768827496442123310264593983873584913044992463107832351424518),(270,5192923325716205255052137794478121),(271,3246919725035668291604),(275,77380661434359817459695794),(286,23021148760014644191595623666231735954231065100420),(290,421969742677092894486811320950697526165508),(293,527425932905113608858195280020),(296,262470492037476332792252293159),(297,1053962173263740972),(298,49183545452349638165994009288706891782),(305,15302434957),(308,117110539059357),(311,1450156),(313,138554371768492),(336,3246919725035668291592),(338,170428463366166),(342,117654656909353),(343,572010484828954662),(345,3023145),(358,10920940888539839889413),(366,2695465),(371,1067479570826682530),(372,626472017228996912136064557213),(380,12987079838376689066016),(384,14757827656764711682078),(385,170432221634591),(387,12819161250),(388,11843372712350867529757),(394,17047216314),(395,102763306875729497698246724),(396,1153048513569628372),(404,89070240825411),(407,93694813530964855372251140),(409,887298196832829572),(410,109412279795844),(411,950348591616016516),(412,1022406185653944452),(414,38388006981260940847939644),(415,8707908163813708038348),(419,1932097569207492620),(420,77380587539285586490171453),(422,11953868503918762827780),(423,128657491853376),(427,2023623),(428,125358017388676),(431,179226167279687),(432,179227241021511),(433,179227241136199),(434,1753287),(435,1884359),(436,1076457628526428294),(438,1261061227816394772),(440,10330901807551499018260),(452,972895731307823254),(453,1711436583045398557),(454,923326993851793540),(457,990887036314665093),(459,986377388634980484),(460,1058434982672908420),(462,128657491853447),(465,11843278125213015187497),(466,3136275291041576591389),(472,1135009365041324077),(480,1711436583582408764),(485,1135009372222005309),(486,19275854672724632401337061122083364870),(487,66498963701488990584733843),(488,227057674444822),(491,14499523684190199652358),(492,12986944725439595782176),(494,1008923425392205920),(497,12396644407632368042000),(498,15034097868),(499,14027423888),(504,77682892722613247452635286),(505,175932665503806),(511,3969690553638714926067063953873865666218475524),(515,1032473428561996332260836057124),(520,12544200349672429617172),(521,140203303641304),(532,257522055946651336867326459912),(542,9298149886439818182740),(545,1139539363417989148),(549,842253397620228124),(551,999917878962077846),(554,9298212976966775767068),(559,12987079838376689066057),(575,12986944728738331959328),(589,23576488682411871082627081),(600,66498890031626627358892166),(620,1135030266232471708),(623,9076870068535266418886),(625,1135024762163879977),(630,16980385949),(631,8412706206637498335318),(632,557129844091804503893340389404),(635,12913288357382577635358),(643,1008928926708973726),(644,1144037465621479582),(645,1144036915530088606),(648,9445872500153832145069),(649,176487656161384),(651,29319919527911917472784413),(670,250093812170447533423001124868),(673,6287839160905081205977757874520068),(678,1139536613564973213),(681,1053968771944571042),(683,76473302901284455144849452),(684,68310876637341842658328739),(688,13134568226422339960868),(691,9335119974269178150956),(694,1657385142522028073),(696,1855518784765779997),(706,1657385142992019501),(707,21104029986856292911396500305667964934),(708,8377170021392622209718424330289211),(723,13134568225872584286281),(734,1333122669205594150),(735,99135717634043377827258376),(737,860263),(748,1603346895064113193),(751,1711436585059000380),(758,141304223744064),(781,1396180763523137558),(782,10330573044776553414661),(786,35667148880644611676225544),(787,131407344877742),(788,139654017663150),(790,77380587521250289542242365),(798,11068816619139666124836),(799,940928126220059082455077322793),(805,13134644785965663854597),(812,130568490055422470280331314),(827,139101979648157),(837,35666558530789407100928008),(839,17247936584),(848,586852495436687537993134997660),(851,70126147164364327743799460),(853,1031427130616160340),(857,1711436585126035516),(859,1108016915744964786),(860,1884265),(870,116561924366485),(878,972894631594852445),(890,207996898847158477818741964804),(891,68917073599646573250576412),(892,14499438098204019703812),(893,71032730632416633300484259),(896,14794766178158820032578),(897,14610172612439680614406),(898,15089733908562725355524),(899,855787295844180131),(900,7895981139313343954985),(902,3481897),(904,14351918195407746891782),(905,3547417),(906,227054990114866),(908,3350797),(910,14462598659850004201478),(911,162732620193828),(913,1035951073959608361),(916,126035018231867610875183154),(917,69521536509407155775176732),(918,3481929),(922,3449113),(925,11843246584620313190420),(927,10330573044778164002838),(928,973114566983057902888948908036),(929,3350811),(931,3416349),(932,3547421),(933,3481969),(934,51676294206979771213604201679762456596),(935,3514697),(937,107598678076771388835045412),(938,117109599527069),(939,9297717512835426689086),(942,3449129),(943,71334187369105191335133341),(945,3547433),(946,3186987),(948,539798683541831706846969430162),(950,3416365),(951,309516445619203629735683063820),(954,3800322045598559969312),(956,127008962281581),(959,3547447),(960,3383611),(961,3416379),(962,3547451),(963,10330613578822467092497),(964,1153060608600219836),(965,1148547113099509926),(967,89070240825423),(973,1153061708111863998),(974,8296198800007900205054118519373830),(976,3252549),(982,3449161),(983,14499618272979467206722),(984,140204713033918),(987,89070240825416),(988,14610298737421724516418),(989,125358553669749),(990,15053020595190753755202),(991,1139539363417989216),(992,1153049063056908414),(994,32644723754739032496848916),(996,287228688618555570703380414472),(997,3449173),(999,139103321948317),(1001,3383639),(1003,3579091739247999885344),(1005,128108607602728),(1008,1139536614504374429),(1009,89070240825384),(1011,47151686016162544082034716),(1013,1144003375592931454),(1014,1026909785281298532),(1015,12986944727638619004960),(1020,3514721),(1021,729668911339962396),(1023,14020088511400132485149),(1025,3416421),(1026,3449189),(1027,3121509),(1030,15033114709),(1032,3449191),(1033,1035916984536039526),(1034,572013784035156041),(1036,38387896309803697845370942),(1037,963859390498111574),(1042,954852191243370580),(1043,89070240825408),(1046,2535603293493636200440489587474482),(1047,1134996176338190460),(1048,188022797295701),(1049,131407546204351),(1050,309521886338974382107000455188),(1051,66498779121444518171295876),(1052,1053962173800874068),(1053,990909029164671124),(1055,4612172460518357303325),(1062,8032775075259130370905942308388893),(1063,1062952328209211555),(1065,3763460089245669244944),(1073,140754468700317),(1074,37783211994021603978772509),(1075,12013568058),(1078,125352715067432),(1080,13134644787616005259300),(1083,103065464543666207076425796),(1085,77380587534779240031101138),(1087,1108014716319056050),(1092,47833118367773),(1105,8191327264458147020934),(1108,1053962173263609884),(1117,114856106887287382635020348),(1120,855787295844049043),(1123,990910679573217413),(1134,65893984296366659362726035),(1137,479164100594541446194776162775643109720084),(1146,9445881518899099525266),(1147,9445881507353825304774),(1148,468430991934431270),(1149,1044961022799544357),(1154,74356907868128918665093266),(1159,170432221462547),(1162,990910679572709445),(1173,1148547113166889158),(1174,76771438561931424862552105),(1176,130870057292402344325283848),(1178,170432825614374),(1180,77379554463064067738435732),(1182,9335119975907707912220),(1184,10920927395333613625352),(1186,812119194395164532798566768648),(1190,138552827412599),(1199,117658214129692),(1201,1612349146651205673),(1203,69218567184781239748165772),(1205,463042169349179571497212215443),(1207,76776124665503221772820606),(1211,14362271808),(1233,106389051204313617468227613),(1234,940942028867007175288410308644),(1235,8486466129993457279004),(1236,140752992379096),(1237,108210298332288151586324521),(1238,1589819049121071112),(1240,1004422576154566802),(1241,14020088509751603200059),(1242,887299847174111366),(1243,2150158270771006118228631549427716),(1245,12819316881),(1246,1157541660923265108),(1247,3416405),(1248,8523427205679788114107),(1250,3547457),(1251,9408947483511157735574),(1252,3481957),(1254,12987512183940916641824),(1256,1053968771944571045),(1257,125355869642899),(1258,3383607),(1259,2629943),(1260,202864257892384),(1261,262472608100405034160608231430),(1262,3383655),(1263,954858789118541908),(1264,1108009767845666994),(1265,3416445),(1266,3121473),(1268,2924865),(1269,15237582626912112861225),(1270,170978420703292),(1271,1441205211435089980),(1272,1396183512369315862),(1273,9076770979996205891733),(1274,106390084249006641569333277),(1275,3763523139640452431888),(1276,194068164886560),(1277,108210298332288151586127894),(1278,959370086669648029),(1279,105015240040582),(1281,31435318121604709502599176),(1282,9076798002144061595846),(1283,74357571964423071213961350),(1284,1153060608197230765),(1285,175928370536510),(1288,108203214782563847118798889),(1289,202864794607652),(1290,15436013632),(1291,1139540462392541341),(1294,9408839395470833500310),(1295,193138594917351635189179219972),(1296,175926223011869),(1298,124829375932686006701711382),(1299,990912329042010260),(1300,2892097),(1301,292180448775620527312655851542),(1302,1135036313747824796),(1303,3383679),(1304,141304291885153),(1305,126459139874987),(1306,59489240992254495541658438211455041577),(1307,1873533183275270176),(1310,38387896264763852811149399),(1311,140754468438109),(1312,8560320693827207323812),(1313,9076770979996407218326),(1316,4612140935321771122729),(1318,881451091183166767883663024196),(1319,1108014715043725475),(1320,1153061708848947263),(1321,1153060607123366045),(1323,1139534415078768788),(1325,309521886338974361763350609932),(1326,8302007727800892760212),(1327,2892057),(1328,1585335794821406737),(1329,135255299866787),(1333,227053312196630),(1334,117659287871532),(1335,12986944727638820388893),(1337,56826413405900393277423750),(1338,1441187618913476640),(1339,1148522920890466438),(1340,3578997150460208988201),(1341,1139538264443338925),(1342,846774598091694228),(1343,139099832082580),(1344,1062977070912282820),(1345,14462814860124271362078),(1346,71335257415371104779002013),(1347,846779546229489727),(1349,140204712984792),(1350,8154420250116200046739),(1351,38388006981259840396427323),(1352,1022438076189417620),(1353,4543787170501123152868281863536787),(1354,8620633218177509302064873290203209),(1355,9335043413074439938211),(1356,1139529467410686109),(1357,140754468642973),(1358,139642272211003),(1359,1153061707440644286),(1360,1148557008301646014),(1362,76473265985269511482540165),(1363,9298167914030587977789),(1365,140204712886460),(1366,104466155413658),(1367,63145794360410958160442086564496736316),(1368,12544348970109400285204),(1369,1711436584052031539),(1370,32644834448723071877021704),(1371,170432825614358),(1373,2474746160557424394478517586640937),(1376,14020097521899197530172),(1377,631423777755086811763161129138),(1379,842268248611397716),(1380,1067479020399337635),(1381,990912329042010308),(1383,9445881518900173873371),(1385,1139531116543770772),(1386,1139541012483776675),(1387,140202900865202),(1389,37783433390988083753132092),(1390,4612235513113774399533),(1391,8117540287063797284998),(1392,93699942347398218380722214),(1394,125358755717318),(1397,959382730179969064),(1398,563013732344012859),(1399,139652339056663),(1400,1396172513494843433),(1401,99135496273106796059893768),(1402,63145550647122476612680803369643114532),(1403,2629913),(1404,3514649),(1405,1396180759630700585),(1406,71334187369106840803901597),(1407,1441187619047694381),(1408,141295700901984),(1409,1333122667326545925),(1410,10330613570576129957908),(1411,10330559527380601536532),(1414,7221379649562506678158901750562836),(1415,128657491853352),(1416,13134568224771998818340),(1417,8671001142324062691491),(1419,1144036915530088609),(1420,1040457422232387716),(1421,1441187619047702557),(1422,1441187619047694365),(1423,12986944727638820331552),(1425,812119194395110487953636663304),(1428,3837386673831293558792),(1429,10330613577175347306525),(1430,1031448573240443021),(1431,1031427680707649684),(1432,31434469656948460830851080),(1433,3800322046149255307296),(1434,1445712109395918889),(1435,175928370536508),(1436,3984965147613722910756),(1437,1711436585864306748),(1438,1711436586065633340),(1439,1585320401322975264),(1440,115154464449364470646194244),(1441,170430141284402),(1444,309521885268959629844599250964),(1445,12101951378661172650025),(1446,23576488659887274667933700),(1449,391848905736151072),(1453,7969952814327913545876),(1454,16576921702),(1455,4280131070491999150116),(1456,3246919723936156663816),(1457,102815948374164),(1458,10330460429496497635336),(1459,972895731307806868),(1460,633901773269419509667746979988),(1461,14020088509750864994333),(1463,17047404663),(1465,19608222541185615862841066156418711620),(1466,1396172513494769686),(1467,14093884498194169839678),(1469,131403183644834),(1470,8707894648615906992292),(1472,1657384043480358985),(1476,9076793500193768792262),(1477,12544308438262644121620),(1478,56825896815999337094086801),(1480,8154447273364238590130),(1484,202326179381328),(1488,12987512183940916641872),(1490,837764099160416317),(1492,139103590645933),(1494,202326179414120),(1495,12618104422856315822162),(1496,15436791927),(1497,1148541614803312800),(1498,7708157486397560741648699153154068),(1500,19275915537287626663686616996913905672),(1503,120960709206164),(1504,23576488637372025310150660),(1505,1477234008990990377),(1507,4295303177),(1508,93998336303003415255498774),(1510,4685869343926504292360),(1511,76170591335559747286319145),(1514,128457814215573246764220520),(1516,436896996973314107),(1519,76775866397583089350754502),(1520,3579051196404516487209),(1521,1720444883556614203),(1523,116559172567189),(1524,129757876101284),(1525,3984960646212380631081),(1527,3984951630217771032612),(1528,69825498636347),(1529,5192928282312582165847022609375264),(1533,12544308441011288948765),(1534,30528623901011674745012246),(1538,59485062437019034739527683273016868868),(1540,3579051196404516503593),(1541,123155771826209),(1542,881448370804924729788666847273),(1546,3726679198787327827997),(1547,176478999117928),(1549,13134568224771998744612),(1550,1153061708849078335),(1552,1139539913710731452),(1553,14020088509750462349341),(1554,3969935580539473968679928652049837540841431076),(1556,13134604256868827963428),(1557,1720444884832018526),(1558,1657384043010400297),(1562,544755279439118144216222564484),(1564,1585320401054588960),(1565,9076599814069012185220),(1566,139100904849436),(1568,24696913999),(1569,139100905013276),(1570,153937533730823),(1574,126458199326809),(1578,238049166696484),(1579,107598678076773038303813667),(1580,14462819353826145992710),(1581,1153061708850118719),(1583,1333122667058061320),(1584,1333122671084642309),(1585,1062975419295498403),(1588,6287839154557777913122190098825220),(1589,1333122667326545955),(1590,983013855540463450477589315590),(1591,1148542164492017842),(1595,1711436586065502285),(1596,1008895386972848156),(1597,1261061227883520008),(1598,175926223011857),(1602,1396172513494917161),(1603,126034354072504369630486533),(1604,314473646569911892749279019088),(1605,386269332112014665571836854288),(1608,107598678076774687773073476),(1609,8376937259345317296042598409322533),(1610,1711436583582261277),(1611,89070979162196),(1612,8449599694786998206597),(1613,126458199466048),(1615,37783433354953238614933524),(1616,563005485268607035),(1617,69825901060137),(1618,12544348973407935283220),(1619,1139539363417989184),(1620,4612122914325386453021),(1623,468422745060352008),(1624,95118762942611),(1626,2892105),(1627,1333204036488601636),(1628,10330559527382212223005),(1629,20771662155537440301522509057554415676),(1630,959364588775964829),(1631,140753059455191),(1632,9076843046387410583717),(1633,1044962122311188642),(1634,107599010100150317097525289),(1635,126035128867282862048190484),(1637,37783211994021603979001888),(1638,125906632155284),(1639,1022435876964696212),(1640,77078097811945552831226054),(1641,1769950940862922756),(1642,522474188402171945),(1645,10330573020586693599237),(1649,10805764242),(1652,15638233191),(1653,122060220833990),(1655,309521886338974364513270726688),(1656,127008827539520),(1657,3023169),(1658,32644834489251619695738940),(1659,9076843046387611910310),(1660,139103322153148),(1661,196267724840996),(1662,1153060607526346940),(1663,990910679572963476),(1664,314470320990737138909272211462),(1665,3800322047248162955296),(1666,11678310565),(1670,292182262275129503884385632276),(1671,8377269068686351266738830792081449),(1672,1153060608667246805),(1673,1139531116745236628),(1674,1108014716453273778),(1676,990910679707459780),(1678,1582216129874555527191914881269764),(1679,140753059381374),(1681,886400735498763035596462563366),(1682,1157541660923494484),(1683,77077212341178725563400278),(1684,1441220604597878829),(1685,107601666485343975495213154),(1687,10330613570576129982484),(1689,35893476559417857741561012497716887612),(1690,1711436585663029308),(1691,1657381293090267177),(1692,10330613570577740668948),(1693,14020088509751603519580),(1694,7708197100478817945883887130083396),(1695,1657393389329227856),(1696,972894631594459229),(1698,12655029451596168527964),(1699,4686036001307275001894),(1700,5192923327831383181441316425015380),(1702,973114566983057889694809374724),(1703,1148541614467629206),(1704,8302007727798409789597),(1705,119988322720108006908936196),(1706,1441205211435065373),(1707,1144012722515509374),(1708,1612358492500041766),(1709,1144053409077043398),(1711,1603350193733672996),(1713,1157519670690938924),(1720,197369720045672),(1721,702630265642000443),(1722,8412688192243149996164),(1724,7859155234852317593747),(1725,77380661402830224303538390),(1728,66497819940297229112336524),(1729,1044961022799282245),(1730,1135032457738616877),(1733,29319698045379793758879761),(1734,1144042962843959422),(1735,56630687899689),(1736,2023550),(1738,1711498158918041660),(1739,1143983581497581609),(1742,99135717674576323759620164),(1743,1139531664621289536),(1744,8670816494189718904986),(1749,162734633459748),(1752,1153061708849987647),(1753,77380661402827475994263751),(1755,1896153989909913636),(1757,8744815141316982169778),(1758,8080529691580627828893),(1759,10330573020586693541905),(1761,1031427680707567764),(1762,1333121019938185257),(1766,141295700672576),(1768,1711436585864364092),(1770,140754468577468),(1771,140204712763580),(1773,15301681193),(1774,7969952822025031753883),(1776,15436906601),(1777,9335047913369357680668),(1778,117661972226132),(1780,1108004270019068039),(1781,15301681225),(1782,1153060608197435597),(1785,309521885785499997353873653833),(1786,1053968771273293926),(1787,1053968221517553861),(1788,1053965472738410592),(1791,4584290089683631130798050187018380),(1792,1108009767576944787),(1793,76776124651994072762384510),(1794,9372085528807870210174),(1796,1053963823135039635),(1798,74357387496987284068671666),(1799,74356907868130568738226372),(1800,1139539913710534820),(1803,9408979023553500029150),(1804,17046626368),(1805,194068164870176),(1806,14362271784),(1807,1108012517295702182),(1808,76473302856242410617045036),(1809,1153060608666984621),(1810,1053967671761666148),(1814,8671001163216125796516),(1815,8707894651361397219461),(1816,8560320698771720806533),(1818,9076757448853137039494),(1822,8449455560355388473408),(1824,9335106465116342353948),(1829,8338730053320861573163),(1830,8412688192243150135444),(1831,125905155538984),(1832,1026915278745280556),(1835,135255098540219),(1837,139650795921569),(1838,63140905975321728558710826870551740422),(1842,1040448075443503168),(1847,1396185710385913897),(1848,61146719133637255816206068160781336582),(1850,127008962691284),(1855,11806479210458210877469),(1859,1589806406750928928),(1860,1657380194719703085),(1863,1062978720246833316),(1866,14647093138680357363716),(1869,1139539363417530432),(1872,9335119983066211524672),(1875,15385138550811373772820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c37084671399 0x1e643a587f90c62 0x38840ce8b370f2e 0x1a40ed85b303f6) (w 0x12fc2eb8d910392 0x218c3618dd50922 0x1a6005800505de 0x47a0e4c1750625)) (q (w 0x150c606411f8cf6 0x1a20edc5b30bb2 0x2e00581c50dd6 0x22bc44c8be11149) (w 0xf9a005c1c50016 0x13f44dd85330766 0x9b418940699542 0x13f403481751c2e))) (q (q (w 0xe72034c6851542 0x5c00780191a4e 0x716184832082eb 0x7ee18e8af71971) (w 0x2e2a034c0690d81 0x8964df82e3147e 0xc840e28ea70f25 0x8a646981c5895a)) (q (w 0x2c0c980d30389 0x7ec4ac41c58006 0x64c0018229038a 0x28aa0e2c00b01a6) (w 0x7ee001827701e6 0x8a63778367014d 0x385c37288330d85 0x343401684e105c6)))) (q (q (q (w 0x34c0c980f303f6 0xfac00286ef1b22 0x27743ae81148457 0xc743c8879513aa) (w 0x220449989891196 0x2ec411581158006 0x71400581930452 0x32fc2c98e168457)) (q (w 0x8de37784fd014e 0x232c4c3866d0799 0x22044b0893312a2 0x1ccc112802c84b7) (w 0x28ac39f81fb0c86 0x34c00180f30cf6 0x8dc112c25b03f7 0x2c201822b0632))) (q (q (w 0x71437780051b22 0x64c1148114838b 0x4560e2845d0016 0x254427e8db3014d) (w 0x11a422e8413022a 0x364437781c508b2 0x37547104115800a 0x71647482ed0d86)) (q (w 0x8ae4a983a51199 0x23340e2821d131d 0x87674387ee838b 0x45608a822b0015) (w 0x128c0c980030439 0x2fec30e832e843b 0x1e544ea89bf0e6a 0x67c19087910f26))))) (q (q (q (q (w 0x87410188c31296 0x128c23381930006 0x332a005c00b022a 0x194459e41158bc6) (w 0x1e4c4ea89e30552 0x1224285421d8f22 0x7c40da879c8457 0x317c3d787bd04b7)) (q (w 0xf0469a81ff0416 0x1e544f187350eba 0x6e44d0831f0f26 0xc02e83a5116e) (w 0x144a38975112a 0x12dc6c6427d8016 0x9fe36285110bf6 0x14005827d12b5))) (q (q (w 0x22dc1d2895a84fb 0x9f433589a10372 0x1465f85a311aa 0x96c105427d8016) (w 0x22542db805d18be 0x96e002894712ea 0x7fc3d787bd12b6 0x1cd43ae83c11a6a)) (q (w 0xc7c3c9879513c6 0x9f4580866b11aa 0x144a389750006 0xd8213ec50d0016) (w 0x3cc08f825b16ea 0x1e8c4ea845d0006 0xf0469a87af0f7a 0x278c39a875d03fe)))) (q (q (q (w 0xc7c3c887930f2a 0x251c4ba80030cd6 0x1446a827d131a 0x7ec45b411f8016) (w 0x47c4d08b010372 0x9f44c6845d0a1a 0x256a08fc00b000a 0x47c4ca88d517c2)) (q (w 0xcba005c0050016 0x32942088c390686 0x1cd44ea89bf0fea 0x362c58387310e66) (w 0x47e250819d0006 0x239c46f8d8f1171 0x2a9c60488de8373 0x1eda0fdc00b0006))) (q (q (w 0x47e06580d7023e 0x37ac46784070fe5 0x7940ce84a10fde 0x5a446688c3039e) (w 0x2c16a82d71172 0x61c0e78a0282d3 0x844b58b63013a 0x174187831118f2)) (q (w 0x1140b280250b6e 0x11614088af12a6 0x1d4a04ec0031811 0x199c3c985391006) (w 0x1edc2f183fd1416 0x33340e7809d12aa 0x594012811f16c6 0x19ac00582c50006)))))) (q (q (q (q (q (w 0xc3f3409d8502 0x7ec022809d023f 0xb140a0880d02d2 0x146c882d505ae) (w 0x13c445c40458016 0xf5c3e4409d9132 0x7b47288141836a 0x18941508e7503e2)) (q (w 0x3cc2db805d0e56 0x23840dc83eb08ba 0x29b443088db11be 0xb14001840311ce) (w 0xd043e441b98016 0x39d40da86f707ae 0x1cac15081f103da 0x363c2db805d0c4a))) (q (q (w 0xfac22e80f30cf6 0x104194878f0f6e 0x594012805f027e 0x6e414080030806) (w 0x10600582c5013a 0xd040f881ed0281 0x17437b86250542 0xfac22e80f30b6e)) (q (w 0x22b445280b712be 0x1044508859114e 0xb140018403013a 0xb2c16a82d70cd6) (w 0x61c11e40418016 0x3cc5b181250542 0x221c4c28c790042 0x59416b80030806)))) (q (q (q (w 0xa0400582c5004a 0x2034001805d1812 0x2de00582d503f6 0x3543c88a1f14d5) (w 0x87c0cf8a0b09d2 0x128407987d70162 0x24944a587b7033a 0x9405b895312a2)) (q (w 0xa04162800302ca 0x2c16a81fb101a 0x2dc08f88ae816f 0x2de00582d702d2) (w 0x11405b86ef0081 0x10600582cb005a 0x1ab4022c64d0ea5 0xb143778052816f))) (q (q (w 0xa040028d910016 0x14c3ab899280a7 0x21c5e740538006 0x234c0028d910006) (w 0x17405a8110810f 0x1df43868af912b2 0x11740798b430ef6 0x234c043898b129a)) (q (w 0xc029802d04ee 0x104448894312e2 0x1bac14082268083 0x119c4fc851880a7) (w 0x34142d081c5033a 0x395c0a78449053a 0x172c01585f709c2 0xa0410a812d0dc2))))) (q (q (q (q (w 0x1b0c6eb8d910006 0x1b1425f87cf0922 0x1bac002800b058a 0x3644029830f0082) (w 0x2c1628041000a 0x1b8414082148057 0x14c188802b0a0e 0x1b1425f87cf1b22)) (q (w 0x1400582c50dd6 0x30242b3402b8082 0xb4163893d1c42 0x1b0c6eb80030056) (w 0x1b1425f87cf0266 0x10400582c50dd6 0x14e11b82288057 0xf945b18031015d))) (q (q (w 0x8bc120823f0476 0xb0c0ba81cb14ee 0xe6c241848718de 0x10dc02981a909ae) (w 0x1bac36186c51bae 0x892018c30f0502 0xd2431681bb08d2 0xa040a580310dd6)) (q (w 0x1040028d910056 0x21e201800b058a 0x395c2b4858f0b75 0x120c2428a8b0dc2) (w 0xc404384d708ea 0x1b0c3628dd70806 0xa040a5802b0dd6 0xb1400280411b22)))) (q (q (q (w 0x144c37040318016 0x302c2d98483064a 0x54444c88b11152 0xb1c1648a090bf6) (w 0x3644001802d174a 0x1b0c2eb86c51bae 0x10400582c50dd6 0xae018802b000a)) (q (w 0xc3c15e82670dd1 0x57c051815a8063 0x132425c839c8083 0x2d6564857c810f) (w 0x127c249840b07fd 0xb5c165889c823f 0x230472d82c2827f 0x49402f823d024a))) (q (q (w 0x943f580d71962 0x268416a88f102ca 0x225c00582c50806 0x17e01580050502) (w 0x2354001c0031259 0x140158141932a 0x388a02fc05f09da 0x23c416286f104fe)) (q (w 0x22dc16b89a105a6 0x14015800b00be 0x17e01580050282 0x235410380031601) (w 0x17c48582cb1342 0xe002802b0016 0x2e2c28d850c61 0x200c4f189a5119d))))))) (q (q (q (q (q (q (w 0xfe43c981cf1c9e 0x168c097832704d2 0x1bbc3e0847305aa 0x234c46688b90bd6) (w 0xae36580031192 0x2efc3c887151195 0xbdc13b84c50642 0xc46488cd01c2)) (q (w 0xae015802d0796 0x18e202fc46d19a1 0x23443a589a910da 0x2dcc21f835d0fb2) (w 0xfa419d88c308c6 0x38409780f3086a 0x232c27083d30b46 0x14c429b86971c3a))) (q (q (w 0x131423986ef1766 0x364446488d3119a 0x1b2c001802b030e 0x1a4c5b385068057) (w 0x2dec01e86e30dd2 0x7040918e4f03d2 0x23046de89fd01c2 0xa0446482bd057e)) (q (w 0xbd417b802d05c2 0xb0a01ec6cb1b22 0x49443f830f045e 0x393c0f083f91182) (w 0x48e134828105c2 0x19445df8b431195 0x19a435986af0922 0x364409188cf0be2)))) (q (q (q (w 0xcca091c0e10d96 0x37dc43f8283050a 0x2efc21884bd06aa 0x217c465846f07ea) (w 0x50607086cb1b22 0x1abc248866909dd 0x17c4467414f8d66 0x1a7c5a18141029e)) (q (w 0x384091802d04ee 0x1e4c4ea89e31192 0x67416a83210f22 0x234c001850d007a) (w 0x2322015c02b1172 0xac375886309a2 0x367449f402b8006 0xf6196832b124a))) (q (q (w 0x278c6e889f10d5d 0xc843c8879313aa 0x26120a8c61b0247 0x1aca0b4c97b08de) (w 0x5d62f58b3713ca 0x182a0cfc46b11c5 0x3446a941b98776 0xb45d28b528377)) (q (w 0x3cc62d8150838b 0x2abc30784fd1196 0x1f0423985a30c62 0x1acc25388cd0dde) (w 0x27544f1874b1ba2 0x28843c887930f2e 0x364400188c90bd6 0x22e416981930d96))))) (q (q (q (q (w 0x14a0a8c02b1132 0x2fca029c6cb1b22 0x7a61ed846b1732 0x2cdc3cb874b1186) (w 0x2a2c2d18053119a 0x364400188c908de 0x1bac16981930d96 0x141c10a86e080a7)) (q (w 0x1b140a584bb0622 0x3644171828119f2 0x7140a5c6eb0d96 0x54446980531196) (w 0x232444c88b90326 0x5d2015c02b0006 0x20fa029c2d3094e 0x279473f41518bc6))) (q (q (w 0x2bb20e2c2f716d6 0x1c1c71a41fb8cd2 0xb416f828116c6 0x25f2103c2f505ee) (w 0x5cc0ac42258bc6 0x23220acc17901ee 0x17e474742298006 0xb941448a92846f)) (q (w 0xa041098ccc8477 0x4bc11d844a8427 0x8f6118813301c2 0xc42c985cf0c4d) (w 0x29c27e8cbf0dc2 0xa043658d910dde 0x230c436883e84b7 0x96c466827d85ae)))) (q (q (q (w 0x199c109823d1132 0x1b2c6c8846f07ea 0xa0416f88d310be 0x38d44f08768847b) (w 0x3334109826901b6 0x84e14082df03ca 0x384225809d0475 0x27616f82310266)) (q (w 0xa6400480c71c99 0x48c17a8207155a 0x19a4079823110da 0x364442f8213119e) (w 0x226416b81930d96 0x11cc469802b013a 0x9f446940098452 0x27444c8009119a))) (q (q (w 0xac11e88cb0426 0x217c11486cb1b22 0x17a42ed82508013 0x129c3ff86b3054e) (w 0x29c4d48366813b 0x46c04e40a78dde 0x226415a82b7013b 0x5044ea878113c6)) (q (w 0x67419087910f26 0xac11880a7119a 0x1a7c16588bf118a 0x8a4237843711a6) (w 0x2401682f704ee 0x67409788cc814f 0x271458e83211132 0x29c4678b3d1092)))))) (q (q (q (q (q (w 0xb434f82cb05ee 0xfd423788d30012 0x2bac52e40a78452 0x38411884731aa2) (w 0x2d0c4ea85708237 0xbdc05388cb04ee 0x22620a0c009005a 0x27bc46681410236)) (q (w 0xbdc5a189d50f22 0xb2c114802b04ee 0x232c4698009005a 0x35243614009814e) (w 0x2c3a053c2f10cee 0x1b0c36285fb0976 0xbb408dc6eb1bae 0xc01580091192))) (q (q (w 0x173c2ca86268057 0x2a7c3708667061e 0x50627e86850502 0x26ec0bf826d0129) (w 0x17c0a08a9f0dc2 0xfd450e86851bd2 0x141a02fc46d09fa 0x4b20a0c6e90dde)) (q (w 0xb3c4794229949e 0x8f61e5892111b2 0x1592128c1e1066d 0x2cdc32687931006) (w 0x19a40eb85f115ba 0x9460f3825084b7 0x3302136c2f71909 0x75c45e427d8d06)))) (q (q (q (w 0x269213fc91d11b2 0x1446c429b8be2 0xb6e06d8b628577 0x165a06cc0d90475) (w 0xbc62d185b119e2 0x17448e87db09bd 0xebc178837b0aba 0x1b443078d010752)) (q (w 0x1904327865308f2 0x202c3d98869121a 0x66c5d7867f10ae 0x205423f891f031a) (w 0x24441b2845f07b6 0x19cc21b87fd0fba 0x27ea0c6c46109ce 0x275430b85ad03e6))) (q (q (w 0x11bc68c42f193ba 0x246407982f085ff 0x364433f8681123e 0xc6623783648613) (w 0x375425d85f7069d 0x246218dc6c50d86 0xbb436143299b1e 0xa5614a86c2865f)) (q (w 0x79c0f0809310fd 0xc4c140938522 0x1ea45e14291800a 0x244418283498b12) (w 0x11bc72b835b005a 0x21ac33f83f500ce 0xdce491891b1c32 0xdfe0cb82d3064d))))) (q (q (q (q (w 0xe061ed86170c6d 0xa9c15a81eb1c95 0xe1e13b87850efe 0x7a21cacd8f12f1) (w 0x81437141e9833a 0x1bbc56743a5857a 0x2ed21d4c6cb1b22 0xeae33589bf13c6)) (q (w 0x147c488836f0225 0x12b439980d308ce 0x1f0a1b7c1950fe6 0xeac1b743af8f42) (w 0x34c23384ad0822 0x42f5806a86df 0x1ef438c87430242 0x5ac04d83a70d36))) (q (q (w 0x32540ff86b30d62 0x1d24421811d028e 0x27d41b787d10f96 0x24341d587f30a3e) (w 0x12b4069866b1226 0x1aca000c19508ce 0x1ab2035c5eb05b2 0xc1c3cd409b9682)) (q (w 0x2d8c13f411d8f16 0x2da434b4121839e 0x1bc452b84c30cba 0x5ae4f08df6828f) (w 0x29f20ffc0bb057d 0x96424d43078506 0x7cc5ba89630556 0xdbe1e888f284b3)))) (q (q (q (w 0xeae48b8c15113d 0xef632c877f0555 0x9121e0c5af0b79 0xd92122c2770606) (w 0x107433343cb888e 0x3a821e6c5471352 0x73c38f43d18bf6 0x65444f82e1053a)) (q (w 0x43c08882810196 0x2fc4389876311e6 0x11ac02e80f3031a 0x2924490418d9246) (w 0x7946d08e9b123a 0x32c406b81250192 0x227c0b28025104e 0xb7c140850d02de))) (q (q (w 0x1a5c2c886668193 0x19c23783f506ce 0x143414080c9122e 0xd6c1a440c98d02) (w 0x1434033846f07ea 0x31543d94349860a 0xd6c1a08e6487ab 0x245c1ea8bc306f6)) (q (w 0x23cc651891f0692 0x1742db886b0192 0x248c70c846b07b6 0x247a1eac18d1232) (w 0x185c2f380671cca 0x2f0c2b6863906b6 0x1d843ae874f1046 0x16dc1ea88d90e3e)))))))) (q (q (q (q (q (q (q (w 0x246449183db0a1a 0xacc1e043d5831a 0xf862db81f30702 0xf5c47980eb1799) (w 0x7640e980c90df2 0x4c3d1891d04fe 0x245c1f0891f06c6 0x21a4486835b00ce)) (q (w 0x248c235850d00ba 0xd8e1ea818d1232 0x66c30e83d9136d 0x184c272816f042e) (w 0x1b5448b80eb03da 0x2adc57d89350da6 0x9dc18286a50692 0x243411880c911e6))) (q (q (w 0x386443588691226 0x27540c689191246 0x1fd43d48a2f0f02 0x1ecc3898c7b0f5a) (w 0x11ac02e83631786 0x18e43bc891e8193 0x208c064827f0702 0x73c1b18bc30f5a)) (q (w 0xf6c2db892307aa 0x15ec19d8ab48193 0x151c5f485b90bae 0x1c7417a874081d7) (w 0x24841a387b1169a 0x34dc30785eb0466 0x208c63d856d0c72 0x1d843ae89d515f2)))) (q (q (q (w 0x28540f983c10eb2 0x7540e880eb123e 0x244c48681cf04fe 0xf6c02e85b710d2) (w 0x1b82075c8d908d6 0x248436084911742 0x18e430785d70bd6 0x1d743fc88230ada)) (q (w 0x16dc075871f0ec2 0x32433e846b07b6 0x12fc1d540c991b2 0xf442fd8ca7123a) (w 0xbb436186c51412 0x16dc69f891c81d7 0x324075892107b6 0x7cc1de40c99052))) (q (q (w 0x17e41a740eb8a76 0x151c1b9418d8c02 0x32c6a08b3e8337 0x32210bcb05032a) (w 0x85c44f82e90de6 0x1d3c38987f50336 0xd6c57987b30f5a 0x19d41a4806711e6)) (q (w 0xfd4340886b00ba 0x2444235892308de 0xc142c440c99236 0x205403389188337) (w 0x248c48d891f06ce 0x3241b240679222 0x19e03388bd1ab6 0x19c0a3829719f1))))) (q (q (q (q (w 0x2b2c1a740c99516 0x51e2fb856f0d7e 0xd3c5be828b10fd 0x51c14a8d110d82) (w 0x19f43758ded0636 0x51a033c0c900ce 0x1bc4360831b0bfa 0x19e06480670986)) (q (w 0x1582064c02b11a9 0x51e2f98239075a 0x236210bcd910ccd 0x2e4671423387a2) (w 0xba635b86e2852b 0x26c218dc4a700d5 0x7544db43478916 0x1a0c68a41d183a2))) (q (q (w 0x200c4f18af483ab 0x178c2d8855c8693 0x75c14d43638cd2 0xcda14dc9e31006) (w 0x2d633083f9016a 0x36421b9cac918c5 0x2b4c00a4381800a 0x37a1d5cc2106aa)) (q (w 0x77440940df80de 0xc4bf43ad83c6 0xa721eac0e1077b 0xd8a1ebc2eb075a) (w 0x178c65d43d9900a 0xfdc21280b487c3 0x10c425a8df6816b 0x37d21f2c87f085e)))) (q (q (q (w 0x2c0c0ed43ff8bf6 0x100623688f683b7 0x214c3d181f11a99 0x6446df436186c2) (w 0x101e18589ea880b 0x204a204c5eb0c71 0xef448f440b86aa 0x255c35c8cf4881b)) (q (w 0x247c48382c905ee 0x2df41458e0c8823 0x1b0c6fa80931c22 0x10442eb86c11a22) (w 0x10341c0888f1bda 0x247c002899f0dd6 0x1d2c74489568127 0xbdc47683230f2e))) (q (q (w 0x265c48382c9032e 0xffa049c91f0126 0x1b143618dd70976 0x267c375840d05da) (w 0x22ca191c91f000a 0x26242378a990126 0x241c163819d16a6 0xc8c476891f081a)) (q (w 0x22cc44489888127 0x264426184ed00d2 0x267c48386eb0126 0x1a6206891f000a) (w 0x2c0c08780b30df1 0x7b40f8871d056e 0x6643c1870d15f2 0x1dec3be86250316)))))) (q (q (q (q (q (w 0x2d0c0798b530eee 0x1744c48bb1189a 0x168c1b389570802 0x24fc44686ef0f82) (w 0x103417b827712da 0x1a44ce869f0596 0x144cf88d1120e 0xf545df4093923e)) (q (w 0x14c0ba88b30922 0x26440ce8b531312 0x2674165840d0126 0x24e48f890700d2) (w 0x1d54658840b0861 0x794206891f07aa 0x2cc04e88b28167 0xfd42378b3d132e))) (q (q (w 0x2d0c15a82b71312 0x1e4c4ea878113c6 0x25b449f89ef0f22 0xb2c20682f704ee) (w 0x241c034899d0d3e 0x24e04988ed123e 0x2d0a02fc6ef00bd 0x17c4c4809d93da)) (q (w 0xbdc13b80931322 0xb2c2068005133e 0x241c034899d123e 0x23b409283ac80d3) (w 0xb5414e82c31166 0x11bc69982c505ae 0x199c5198de10a72 0x265c2f1828107ea)))) (q (q (q (w 0x24e48f80690702 0xf5445984a710c9 0x67433485e30126 0x144cf805f1322) (w 0x37d2049c997123e 0x375c36184bb0b96 0x267c17186eb0d8a 0x2ce034891f000a)) (q (w 0x2b7c16a849102e9 0x24c109854b11da 0x17c4c880b3133a 0x223c1fa846f0cce) (w 0x144cf83810502 0x5d202fc069123e 0x2ce48f809385aa 0x2d820bac47307c9))) (q (q (w 0x2cc4c841f180ba 0x152c4768e3502ea 0xe04333888f0426 0x2ce0348281123e) (w 0x1a4c09289b51bb9 0xb841348d7b0586 0x154c1cd8a2d0b9e 0x5d614086671466)) (q (w 0x2d8c47685f11995 0xad6334891f00d2 0xad406581b106d9 0x9a4459819705ae) (w 0x223c28681750386 0x267c333805f1312 0xa0448f8381000a 0x1244059899700d2))))) (q (q (q (q (w 0xd2451b4175933a 0x6c633481d70be2 0x158c40589c51441 0x6c44768b63039e) (w 0x38d417a84310676 0x64c16b855105d2 0x23442d188b31bea 0x1f0409784c1096a)) (q (w 0x5d44c886ef08e6 0x124405989970cd2 0x199c29c899d111e 0x247c1c08005133e) (w 0xc7a059c0690502 0x199c51982bd05ea 0xb7c48f82810702 0x2acc5a1417580d2))) (q (q (w 0x1e443c989d513c6 0xaf417a805f1312 0xe043338a3305be 0x5d448f80690502) (w 0x8ec1eb417591da 0xb5c459872b07aa 0x247c47682df02ea 0x5d603482810562)) (q (w 0x22ca0d8c9ef123d 0xbd415e82e106fe 0x1acc42489c50362 0xa041c086671466) (w 0x17c448f82d500d2 0x5ea0bac99702ea 0x36c14b8359071e 0x4bc21788c7085a)))) (q (q (q (w 0x28cc0ba899108e6 0xa0448f83810cce 0x4944da412f80d2 0x9a421982c30386) (w 0x199c44783d505c2 0x1a4140891f0702 0xea4187862682eb 0xa5c2a8817b057a)) (q (w 0x11cc2178adf01b6 0x5d445984a71322 0x199c4478a33025e 0x247c1c08005133e) (w 0x7c2097c0690502 0x23444c880f3033a 0x255c16a845908e6 0x84c2a588ed15be))) (q (q (w 0x223c33380b3025e 0x1a448f83810502 0x2ce4ce805f1312 0x3cc0c98c4d03e1) (w 0x262448f88d112ae 0x84c476899d05aa 0x22cc48f805f0702 0x2cc1fc825104d2)) (q (w 0xf5a097c069111e 0xb5445988ed07aa 0x1a4140891f05ae 0x3d41b0844082eb) (w 0x16402a89d50fa6 0x2cdc5b0879100ba 0x156079819d08c2 0x2d8c0bd82211c69))))))) (q (q (q (q (q (q (w 0x223c16f83ad04d2 0x1a448f83810502 0x371207ac3f907ee 0x168c14d89570eb6) (w 0x1544c886ef0f82 0x2ec44c4893f111a 0x5d44cb83e900be 0x3d4476899d07f2)) (q (w 0x267c09780090166 0x17c0a5891f000a 0x247c002899f00d2 0x2c7a02ac91f077a) (w 0x202405b405f9c36 0xfc15f4069908e 0xfa059c01b050e 0x2dec15e82c10512))) (q (q (w 0x2ce37186e50166 0x2cda05bc8071679 0x3d62db81e919e6 0x38b2097cc970ff5) (w 0x1d4a0bac1e50a92 0x131c1ce41b18a72 0x1346a741c3896e 0xc43541f180a2)) (q (w 0x11cc143c8250477 0xade0018824856b 0x223c445867f19ed 0x14402785af0b6a) (w 0x1fd40c742c18b46 0x1cdc39a82f50e96 0xf6c0ce81110542 0x6400780170fd6)))) (q (q (q (w 0x118c07980051b22 0x199c512881e831f 0x1384307858f0c62 0x1fac17a8db10dc6) (w 0x364400c800f002e 0x24e2191c67b000a 0xa840c38193025e 0x178c57688670646)) (q (w 0x1b0444588930cd2 0x1bbc26087c11352 0x118c447818f110e 0x290c4418d8f01e6) (w 0x36443f58051009a 0x21d402e85b7000a 0x3c413800313be 0x2340458019002e))) (q (q (w 0x63c441412f8106 0x5c239846f0042 0xc4ef8019001e 0x4bc041808d0116) (w 0x209c43a85b700ba 0x4be00c8017001e 0x5c002802b0fd5 0x217a150c019001e)) (q (w 0x21dc207412f825e 0x19b423284a11be6 0x19fc70f43238682 0x63a1a4c051009e) (w 0x209c150805d0582 0x63e00c800f002e 0x8ec4ef82ff1106 0xeec046808b0106))))) (q (q (q (q (w 0x5c010812f076e 0x8ee43a8019001e 0xfa407984631a19 0xeec21a842d0196) (w 0x61c43a812f076e 0x220c27082b70cf6 0x1bbc0f885370a5a 0x5c41380050fd6)) (q (w 0xecc1dd8019001e 0x5c15a823b025e 0x4be11d8019001e 0x15211dc58106cd) (w 0x16044e842a18a8e 0xb062c88054856f 0x1521b0c59700a9 0x166402a43678b3a))) (q (q (w 0xea62d080548703 0x1521d6c5810c4d 0x1a1c02a43bd8cfe 0xf5e2dc805487ab) (w 0x1521f2c59300a9 0x188402a43ff8a9e 0x7e60fc80548803 0x152205c9a900a9)) (q (w 0x24ac02a440d952a 0x104e61280548823 0x15220acbe900a9 0x2f7c02a44199986) (w 0x107658c80548837 0x152220c5811429 0x2a0402a44478f16 0x112e3cd80548893)))) (q (q (q (w 0x15222bc5811935 0x4c02a445f9a2a 0x119673a80548027 0xb9a23cccc100a9) (w 0x16040fe42e78b02 0x6b60d6805483fb 0x1520f7c1ef00a9 0x16044d3447b9382)) (q (w 0x11fe2c0872288fb 0xe9201ec5810079 0x75402a43a58b02 0xf361e6805483ab) (w 0x15213ec27d00a9 0x1604102411d823a 0x12062c08a32840b 0x156445834900a9))) (q (q (w 0x20bc33682d70229 0x70c0c389df0ff6 0x14d424884b5010e 0x111c1ce84fb0a5a) (w 0x22c028804f1b1e 0x7c440d86ef011a 0x20c1f380050fd6 0x5c0078827025e)) (q (w 0x363c02a404f8032 0x1fac0f8881b009e 0x5c0078827000a 0x5c3f187b70032) (w 0x5c15a800f0032 0xa1a027c019001e 0x15600c800f002e 0x144026846f0711)))))) (q (q (q (q (q (w 0x13c0c78020809b 0x3c02a804d1036 0x340a026c019002e 0x1eda027c27705ee) (w 0x5c00c800f009a 0x193c329809a801f 0x16c41a085e30646 0x114a00bc4a10cd6)) (q (w 0xa4c5554019920a 0xc412883715ae 0x3c19b8339104e 0x3c6c88a06809b) (w 0x15617186c480a3 0xe341cb839900a1 0x62028c00f051e 0x144218408388de))) (q (q (w 0xc41280050666 0x34fa028c00f066e 0x16dc1ed87ed0e96 0x44420c83d70e6e) (w 0x1edc0ce805d1b1e 0xce402884730042 0x3cc35487eb0012 0x146c880831036)) (q (w 0xcd419b8003104a 0x118c3db4051801e 0xcd4041881b00a2 0x36440018825066e) (w 0x206a028c00f000a 0x13404184431112 0x20941cc833510ce 0x20bc56b8d910006)))) (q (q (q (w 0x1fac19c833700a2 0x15ea026c00f000a 0x1062028c2a107ae 0x3c04a40878d2a) (w 0x2360078a728117 0x29da04ac00f06d1 0x3c4ff409b801e 0x4be00788a2822b)) (q (w 0xcda095c00f0255 0x3c19c418f801e 0x7c600783328387 0x38d2143c00f1875) (w 0x3c41b4293801e 0xc8e0078ade856b 0x16220d6c00f0359 0x3c2584333801e))) (q (q (w 0x81e0078206866b 0x26d2109c00f0425 0x3c0cd4337801e 0x94600782508337) (w 0x199a007c00f0169 0x9ca05ac3f507aa 0x5940bd42738462 0x2f0a19cc01b0442)) (q (w 0x27da1a4cb3f196a 0xbd41d2436987be 0x43c0c88b4c8713 0xbec192438d8226) (w 0xe5e24082bc85f7 0x12ec1ccc00312f5 0x2aac6eb86c31c42 0x264c4ca823105da))))) (q (q (q (q (w 0xe7648d80051602 0x254a1ccc3991235 0xb417a83d5805e 0x12ec2e486a10dc6) (w 0x2aac6eb86c30f7e 0x23341ce88e9131e 0x264c54d8c0b132a 0x145808d910732)) (q (w 0x4041ea44439236 0x264c54d8c0b119a 0xb448d80051602 0x23a41cc844305c6) (w 0x4064c78993073a 0x5a40a58b530059 0x23a41698c0b08de 0x2a6c4578995073a))) (q (q (w 0x14580800312f6 0x18920a5c91b1326 0x5e414082e3150e 0x7cc521802d01ce) (w 0x8ec33c847f0eea 0x1742db814b0816 0x302c1ce895311d2 0xc4bd88cd1536)) (q (w 0x146c88b010202 0x10c2080c9931236 0x27cc28182851c1a 0x19f40a5cceb0106) (w 0x233423f823b07ea 0x15ec0e3816a82d3 0x9f420883670832 0x5ae15083d70cfa)))) (q (q (q (w 0x15ec63781d51bed 0xfd41508299051e 0x31bc0ea8df884fb 0xa0c1428020873b) (w 0x10c41a88355073a 0x5ac1b283f504fa 0x5a60b483d70542 0x9f64ca80051235)) (q (w 0x11fc466416982d2 0x199a1cec16908de 0x11e420c8a410506 0xd941eac2a107ae) (w 0x2902208c3bd08de 0x1042221c3f904a2 0x21a0b4c169073a 0x11bc1b286630506))) (q (q (w 0x1d6c553829a873b 0x40435489411236 0x254c46685b500ba 0x10464748169131e) (w 0xef41ff89e10671 0x73c67d855e888f 0xf7420c8b630a72 0x2bb401682df088e)) (q (w 0x404334891b0bc6 0x1a541ce846f06ca 0x263c4a988cd0b6a 0x3fa1cec41102d2) (w 0x2cec1c5821d18c2 0x278c3ae8c230bbe 0xb5c19087930f2a 0x7744578c0b040e))))))))) (q (q (q (q (q (q (q (q (w 0x24dc4b281af0eaa 0x16cc0808669110a 0x302c248886481ff 0xfe406c8323115e) (w 0xf745b181e30042 0x19a4576802d01fe 0x8608085e31236 0x9541d383a10edd)) (q (w 0x20841938d290c72 0x75c14d87930eb6 0x178c01088e9154e 0xe74466891b0b66) (w 0x4043548885077a 0x23a206cc169131e 0x4043348cd50042 0x21346308e948043))) (q (q (w 0x200c4f1875d0aba 0x332c3c98795095e 0xb5c2f186691442 0x233433e802081ff) (w 0x9f40b4898f01b2 0x364237847e8043 0x861cc88cd0042 0x16b42f586171031)) (q (w 0xa8433340d98d32 0x5a66378df68203 0xe841a683af07c5 0x82c02c8702840f) (w 0x2340ad427d98da 0x194c1b143998082 0xd8a1cec341082e 0xe863e6864d1392)))) (q (q (q (w 0x16fa1d7c8050825 0x38c07443dd88c6 0x116401804481d3 0xe1a1f1c3f513e5) (w 0x2fc448c4387860a 0xc140f744118d02 0x1b142fd8e0283df 0xc6434b44139baa)) (q (w 0x30e0618e0c8633 0x25d420bc0051225 0x11fe4ec8c4088a7 0x118c19d8b6712c1) (w 0xf0c1bc837508b2 0x1bbc0104375878a 0x124e3788020890f 0x82239c4730041))) (q (q (w 0x1bb4010447188e2 0x128e2618020893f 0x82255c5210041 0x69401044b18996) (w 0x12ce2628020834b 0x82261c4c90041 0x149401044c18982 0x131e27e8020898b)) (q (w 0x82264c4fb0041 0x14a401044cb8a02 0x135e27f802089a7 0x8226fc5230041) (w 0x11b401044e58a4e 0x12d625a802088db 0x8225bc4b70041 0x13e401044b98972))))) (q (q (q (q (w 0x68e0d1802089cf 0x82274c5370041 0x14c401044eb8a5a 0x13be299802089db) (w 0x82278c52f0041 0x143426c40218a6a 0x13ce286850689b3 0x6a227ac50d0a11)) (q (w 0x143423a41a98a1a 0x135628684d488eb 0x6aa26dc50d09b5 0x128c6f141ab8a1a) (w 0x13ee16a8b3689f3 0x96a06cc67101b1 0x19d4203425b85aa 0xe8e2d883a2880f))) (q (q (w 0x2aea034c5e300d1 0x19e407544fd8cf2 0xcce33a833281d7 0x96207ec0fd0165) (w 0x19a401c42598cf2 0x13fe25186c48073 0x322a280c4c70dc1 0xf1425184d10a2e)) (q (w 0x1fc03e807b078e 0x12441c2838306fa 0x25740018912878f 0x2aac46283c70a0f) (w 0xf1e20b89751296 0xb1446285b708fd 0xe0c1778c8b0326 0x1ec03f807d06fa)))) (q (q (q (w 0x252c1e38913070a 0x1f65148d5480f7 0x1fe27680ad09d5 0x2b64a585b71189) (w 0x16344ee881f1881 0x102c33c88c503e6 0x2b41e483c508e6 0x3840b881a6815b)) (q (w 0x13b4217807f091e 0x347a0b8c3f7096a 0x1741ba41a7882e 0x244453894b01c2) (w 0x27143d68913118a 0x178c317882b1046 0x25a423981a70b46 0x25c41e483c3015a))) (q (q (w 0x121c229407b80f6 0x7541508168815b 0x2b403d416987ea 0x1742db8cae80f7) (w 0x252c03d846b118a 0xc46c407b8a0e 0x2ac10d808a815b 0x3436341a7811e)) (q (w 0x37441381dd05d6 0x1b413841d581ae 0x1bec111825d049a 0x1d7c0d3815c84bb) (w 0x2a12138c01f165a 0x9c21bac2eb1626 0xdd4047825d0262 0x59414181dd05d6)))))) (q (q (q (q (q (w 0xe3c03042718a96 0x9c60ee8c6304e2 0x318c13883b500c1 0x75449085e3123a) (w 0x35c06e882703ba 0x1d7c00f41d58bae 0x152c1ff84810aa2 0x1f1c184866684e3)) (q (w 0x24841268ca50396 0x12fc0ab84b9090a 0x18463143098196 0x752030c8270806) (w 0x2fc46cf41d58806 0xbac00686c50926 0x209c0b288f303ba 0x9321bac0d701ba))) (q (q (w 0x69e0a9824f034e 0x3292127c48d0ccd 0x1b2c3bb874d137e 0xfac17a83151686) (w 0x199a18ac8f304ee 0x7e42ac437d8912 0xc541be81850116 0x69c127815d00da)) (q (w 0x3ac18483bd07fe 0x3e413b80f30c0a 0x77417581330196 0xe6c1c788bd0506) (w 0x1a7c33683eb086e 0x23cc48e83751242 0x35c06e882702ca 0x22c10d8dfe81d7)))) (q (q (q (w 0x20d2184c1a3034a 0x54c18443758cd6 0x364465183bc8613 0x328c0fc438391e6) (w 0x614155808b0e9a 0x3e418a827701e6 0x9040e681eb12ee 0x93c1be815d00da)) (q (w 0xdd425c83090706 0x184490866b0d3e 0xfac075854b0fc2 0xbac09980cb086e) (w 0x594479828303ba 0x22f406b80dd104e 0xf9a030c38f03aa 0x11c40ae84f100da))) (q (q (w 0x5941758383049e 0xa0c27384b9071e 0x246406b80dd104e 0x3e6354800681d7) (w 0x120424786050299 0xbac075854b07fe 0x35c06e882703ba 0x12e41fd839b071e)) (q (w 0x12e407c891909ce 0x35c06e882702ca 0x3407c40eb917a 0xd0c488400d82ca) (w 0x2bec3c3871d0df2 0x331c3bb87330606 0xdd432483ef193e 0x34490869f0942))))) (q (q (q (q (w 0x32c20180eb08ce 0x7740d7890d10d2 0x374413816511e6 0x1840ea88bd01ae) (w 0x20412340eb80f6 0x5dc0d580ab0d02 0x54c0aa83fb091e 0x139c24740818292)) (q (w 0x3ac0aa81490102 0xbac030891907f6 0x374413828303ba 0x328c491406181ae) (w 0x1ba426986e28103 0xc2432d83ff0102 0x86c1238115012a 0xbac0d181a50116))) (q (q (w 0x594479828303ba 0x22f406b80dd104e 0x5c488408182a6 0x634490891d002f) (w 0xbac04081a707a2 0x35c06e882703ba 0x7ac3e2408180c2 0x15440ef81cd123a)) (q (w 0x55c261834f0446 0x57204ac8bd0196 0x90c047c08f0262 0x248c6e68a348157) (w 0x1ca4182877f101e 0x14ec22084fd0cb2 0x135c27840eb84ee 0x3ac0fc808b07ce)))) (q (q (q (w 0xfa4238824700da 0x15440e68667020a 0x59447983910446 0x1b60c6891d0b66) (w 0xd1c277869309e1 0x7c1df83b302ba 0x22f40b280ab00da 0x2a14038808e80db)) (q (w 0x1c60b282eb003e 0x1c4111825d0491 0x2541c1806d04e2 0x23cc34f866b0506) (w 0x100c006892100c2 0x59445e81d50102 0x35c06e882703ba 0x192c37c406d85d6))) (q (q (w 0xdcc402871d123a 0x210c1818afb0f0e 0xfbc3bb87330676 0x331c64f86ad0c92) (w 0x1b423384a106ea 0x34490866b0d3e 0x100c0ea80610102 0x6bc48688690196)) (q (w 0x209c0b288f303ba 0x1ec45e80d701ba 0x132006c0ad0006 0xd3c00e801f002a) (w 0x1b603d8b4c80c3 0x1ee2038c07b0e05 0x1ec5e0408180f6 0x25603d8710811f))))))) (q (q (q (q (q (q (w 0x1c02055c07b0f5d 0x1ec62c40f980f6 0x4c603d8c68820b 0x30120a4c07b0341) (w 0x1ec68e414d80f6 0x55603d8a1e82a7 0x126a0abc07b0b0d 0x1ec29e415d80f6)) (q (w 0x61603d81b482ef 0xe20d0c07b136d 0x1ec08f403980f6 0x69e03d81d0823f) (w 0x9620d5c07b0489 0x1ec0ed41b580f6 0x75603d838c83a3 0x9f207fc07b01fd))) (q (q (w 0x1e84040407b80f6 0x1445e4081869a 0x30842a6801c83b7 0x1c7c16e8bc283bf) (w 0x86e24584f483f3 0xe62111c1c1066d 0x13e436241298252 0x90e01288248483)) (q (w 0xa0464b8129079e 0xd920b2c16505ca 0x3494711424588e2 0x131c37242499302) (w 0xe544a7424f8d0a 0x97615081ee84b3 0xf0212cc47104b1 0x1d741d7427183e6)))) (q (q (q (w 0x90624f824084fb 0x1a43fc8b3f129d 0x1054300883885bb 0x29e44a742e58896) (w 0x1444bc833b08e2 0xbdc0278b530816 0x6f44c081e50596 0x1b92184c8c90332)) (q (w 0xb9218acaad0916 0xa0404d8315074a 0x25c18488ff05be 0x79400289831b22) (w 0x333405d803e85cb 0x27a404843098d56 0x73c29c82250ea6 0x2ec063829d0cce))) (q (q (w 0x25f437288ab007e 0xc5611389810f76 0xc5401288c11049 0xa0437282bf0612) (w 0xc5616f89171192 0xa0416f81250485 0x37542fd88388487 0x1d4a1a1c9810d86)) (q (w 0x14e4112831f13d2 0x31c14e8667039e 0x22ac01f82d70176 0xc5417a89170486) (w 0xa0419c867d1192 0x122c1a187bb12fa 0x245a05dc30905be 0xd0a063c983000a))))) (q (q (q (q (w 0x2ec063424385be 0xc2600289828177 0x253a18acc971719 0x1e643fc851b07b6) (w 0x22ac73f8197094e 0x88417a809b062a 0xb7c06382c3155a 0x2ec48b84e10502)) (q (w 0x90c24186c48687 0x3221bac2df1302 0x25f43dd81cf05ba 0x13641dd86ab15fa) (w 0x245c248848309aa 0x4540c386cb0d52 0x31c1a182df155a 0x6a216ec0bb06ea))) (q (q (w 0xdd41a182dd02ca 0x25f40f2896685bb 0x28c0798321043a 0x20e44bc8de5022a) (w 0x13242638aad011a 0xa0416f80bb1b42 0x59445582d7030e 0xdd448b82dd09ca)) (q (w 0xb7c54389170612 0x2a1a051c0bb0502 0x25f208ac28105be 0x8745ba84590816) (w 0x32c0798193021a 0x1cd43c889d5053a 0x43616b831f0f2a 0x25f411285b31349)))) (q (q (q (w 0x278c08681cf03ca 0x232418f87931006 0x26c18a88ab05ae 0x2ab419c89791bca) (w 0x45406384c9098e 0x245c1ba82dd0146 0x28e14082df0176 0xc7c2f185b3182d)) (q (w 0x4941f983148177 0xb5c41588ab138a 0xb7c11280bb0c62 0x4aa086c97d0b66) (w 0x90c1248aab047e 0x774412810d1302 0x183c36581e303ca 0x1b9404d82f50dc2))) (q (q (w 0xb7c48b88c90146 0x305c505410d8cfa 0x92455585d7096e 0x183c36589810486) (w 0x28c37282f50dc2 0x45633e82df122e 0x16cc08a82d70175 0x1b9417a86e10c1e)) (q (w 0x19f448b88c90146 0x43414e8ac71156 0x1a9a05dc2df0502 0xb7c11b83ad0542) (w 0x26ac1eb41158502 0x27544ee81150b46 0x260416b83210f22 0x64c05d897d037a)))))) (q (q (q (q (q (w 0x43414e8ac71156 0x1b9448b860f05ea 0x19f446486e10062 0xc6051828105be) (w 0xc22051c2d71635 0x2d9410540318062 0x2ac082819100b2 0xc601889168177)) (q (w 0x4161c7839b0c09 0x23fa086c3ad0dc1 0x245c3dd803115da 0x2bc4011841c822b) (w 0x1e4431d89d50262 0xb9417b831f15da 0x79449789170596 0x8e01888ff04ee))) (q (q (w 0x245a08ac1151192 0x6544a78b3f00fa 0x12dc248803111fe 0x29c45582ed0d8a) (w 0x260430185fb1072 0x1eec576407d822a 0x232401888ff0046 0x245c03e832f1302)) (q (w 0x1f618986e28047 0x2324053cb35063d 0x79420a827705ee 0x23fc11289170596) (w 0x175c19789810062 0xbdc05340238046 0x1372018c2cb04ee 0x190c0984115876a)))) (q (q (q (w 0x1d742ec8b0303a2 0x1e4c3ca89d51006 0x26c18e80970f22 0xb4c0c980b305ea) (w 0x23942f3892f0266 0x9ec09840b38b66 0x83438f86f50132 0x17642b08c6b1606)) (q (w 0x200c3ae8239028e 0x1e4c3ca89d50eda 0x16cc0eb85e70f22 0x26643e892f063e) (w 0x2cdc098c3a3129d 0x26417a80fd049e 0x266011828111ca 0x67417a81310649))) (q (q (w 0xb544c08241044e 0x239446480b30132 0x260c1408d910046 0xa6c3c94099800a) (w 0x22ac46485b31442 0xb1417182e11302 0x26601188e50132 0x25f404c82f711fd)) (q (w 0x64c0c581528167 0xd14059802f0332 0x8e40a385610422 0x1d6c3b68803046a) (w 0x179c43e894f0e3e 0x75c04c88ff058e 0x25f42d9802311ca 0x26ca04cc9171192))))) (q (q (q (q (w 0xb8c36140b3859e 0x9b44eb8afe81fb 0x9c0a6413185ee 0x27544ee875d054a) (w 0x195413c87910f2a 0x26c6818a0b012e 0x6742d681f305ea 0x260402988aa804f)) (q (w 0x9c1d282e305c2 0x24bc09888ff0502 0x23244c1802311ca 0x8e48b80051b22) (w 0x131c4ea8db115c1 0x23e41e089790eb2 0x8c12c894f0476 0x23244c181f30b5a))) (q (q (w 0x8e48b80051b22 0x282a013c2450025 0xf2c2068db10f2e 0x253c00985b707b6) (w 0x11641eb88c91306 0x3644011840b004e 0x8e48b8099000a 0x53627083d309d5)) (q (w 0x54e30b8c2b0c5e 0x11320b2c4c7089d 0x646263818b88e2 0xa9415582fd02b9) (w 0x1994142801882bb 0x16602c820a8333 0x3bc15282fd1245 0xf5c150838081df)))) (q (q (q (w 0x2cbc1838d5683a3 0x1b1c70281750856 0x7942ff82ed154a 0xcd41fc87ea8423) (w 0xbac239875501be 0xa440c988b70966 0xb3210ec187033a 0x104c361422783b2)) (q (w 0x6240aa8208847f 0x5140a180d1020e 0x50e0658b62820f 0x334088818902a9) (w 0x5160f681d5011e 0x2c5a0c4c2851c01 0x13a427583f707ea 0x75623984a310f6))) (q (q (w 0x2c4440587631b89 0x7b62f381d71306 0xf9c042822b00fd 0x1b0443d83b307ea) (w 0x7b423984a303aa 0x2164d085551602 0x3a240f6c1d71425 0x27144988a0a8413)) (q (w 0x1742d8882b0457 0x174115424188d6 0x10ec4c6422b88d6 0x156c24882ff17fa) (w 0xdec59f851d0676 0x8ac3d987fd1786 0x17423582410c72 0x23c410e83db0b62)))))))) (q (q (q (q (q (q (w 0x23542f682910412 0x23c41fb896e8457 0x21443d86c10766 0x128c2aa849303aa) (w 0x2c02042c4731342 0x1fa20eac9a10456 0x3e4180422b81f2 0x1b4c154861302da)) (q (w 0x15e207cc69916ee 0x2f40ff416d8542 0x7fe07183aa817b 0x63a121c34702b5) (w 0x120c279424987f2 0x26346ac898684b3 0x1a7c05b855c84f7 0x169429d86690bc6))) (q (q (w 0x2ae0558a82816f 0xea2154c3e50dc1 0x30f445a42c786ca 0xb3e251887a859b) (w 0x21ea15dc2bb1ac5 0x54a16ec4bb07ee 0x2044248881f10a2 0x1a640448d4713ba)) (q (w 0x54e0f985e30b66 0xb96370818304b1 0x1c2417ec3f50321 0x23ac20588df0476) (w 0x23942398d911172 0x144788487015a 0x2224473430191b2 0xa5c61e88d7177e)))) (q (q (q (w 0x121c25184ff05c6 0x1405688e511e2 0xbd45ea430991b2 0xb5c51081230f2e) (w 0x33ec46f43158326 0x73c21a833b10e2 0x226c13484b301c2 0x2bb4079802d062a)) (q (w 0x11cc68f85a31b22 0x23c424380ad11ca 0x236445c8669000a 0xc2447783010bc6) (w 0x12cc07080408643 0x93c44d80470136 0x11440738179062a 0x2bb426383f5005a))) (q (q (w 0x36442f1832111ce 0x23942398d1f0b46 0x144788487015a 0xc24477866911b2) (w 0x11cc23240418602 0x11e21b8d8f0816 0x237a127c5f70aad 0x1ec45d282f519ea)) (q (w 0x23ac2e485b30d42 0x12ec2eb824f04a6 0x1045558dd70d86 0x239454d88b911e2) (w 0xaec46c8005015a 0x3d446f424f8d52 0x23c4020824f058a 0x1aa415d80051b22))))) (q (q (q (q (w 0x2e0207ac8d91172 0x23bc127c5e30482 0x16dc020819d01ea 0xf5c22442539172) (w 0xc0634c8a3c8577 0x106c23c85c90829 0x237a184c2a106c2 0x2443cc87f9167e)) (q (w 0x67407a88ef094e 0x8f218ac8d90082 0x2cc402680e71af2 0x73c0f081e71406) (w 0x175c67a432181c2 0x8f401882f7082a 0x174190826911ae 0x23bc46f846b0b6e))) (q (q (w 0x22e4020819d01ea 0x239418a889b11b2 0x9f43ca4041815a 0x2b617a86db064a) (w 0x104475825311bd 0x88c15e404191b2 0x3d6217843507f2 0x194c1f78a4d0071)) (q (w 0x88e0c184f28073 0x86a128c2510539 0x11b4217421b82fa 0x5f4279425387ea) (w 0xc562538a6e84fb 0x63a190c6a503dd 0x2b4c21981df003e 0x7e26883ab1842)))) (q (q (q (w 0x49c4fe82830569 0x7c61a8df70aea 0x30842a680e103fe 0xe1a00fca1709a2) (w 0x11b40cd41278d4a 0xfbc1f681a083bf 0x11dc28e41ff881e 0xb8c27f43258a3e)) (q (w 0x77e1fa81de866b 0x33543ac86431a1d 0x243c03d43438212 0x207c41589d50ec6) (w 0x364318830b061a 0x16b40f986790bd6 0x35c44b1407b8c2e 0x194402d879281b3))) (q (q (w 0x18fa02dc0a7063e 0x1e443c989d513c6 0x103c1d08df2814f 0xdd622d83eb0682) (w 0x1c60a481bb00e1 0x1c7c40f84391925 0xde4644837b053e 0x1c41ef8059013e)) (q (w 0x16c433a830b061a 0x44440c846300ba 0x19d423180f3021e 0x1c62d88c5700ba) (w 0xa8c02c822700d9 0x25141b4837a813f 0x52602e85b108d2 0xfa42488d45087d)))))) (q (q (w 0x43c0658431086a 0x31820ddc46301e6 0xd14438880b0ec6 0x7a214fc5b103b2) (w 0xf4c27741e98482 0x33c25481768483 0x103c18b836301aa 0xfac4df880303ee)) (q (w 0x26b418a41f78682 0x8ac27b42a3832a 0x31dc35685150bb6 0x128433588450fee) (w 0x457 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4612122914324782481437),(1,696385),(2,1040449),(3,990908478737612924),(4,140204644507688),(5,13577938670708035747885),(6,86321662697516),(7,69218862436267560658968708),(9,125908310081638),(10,128657491853445),(11,563005485268770880),(12,9076770979996205891730),(14,128657491853459),(15,9335083942722307195037),(16,9445732883617782431840),(17,17181605972),(18,846774598091645061),(19,1031443625907372128),(20,49871916697763244920799254),(21,17113292840),(22,1523770),(23,250085953230210767709813415968),(24,563006582632701993),(28,266421884743326101602261818401601774253111764928479236),(30,1477237309136633923),(31,122606016749714),(32,1409068),(34,126035055116344161194024996),(35,9445764342836355473449),(36,13208400238713586335751),(37,69218862224584632934957189),(38,89070240825409),(39,463906499706822688),(40,125907236061286),(41,563003284097703965),(42,140754468700347),(43,1720444884563222575),(44,1333122667058085905),(45,37782732347135646530764841),(47,29319845722921223789707296),(48,15705260236),(50,90673421238057828436123665),(51,1139536614303375424),(52,129359674907256837367996452),(53,1711436584051908637),(54,2435177402005761163268),(56,146466378531225245264086478578136860524925402864518711428862255110),(59,4612149944717364502566),(60,314473646496115906506205462590),(61,38388006922689952207937542),(62,77380661402830221753041054),(63,9445732885817342435424),(64,262470492258837264976979705860),(65,9076766475297066893458),(66,628937919906005667112689410089),(67,1017932826086228070),(68,1612358492500041769),(69,11678236816),(70,6936818042712450351248),(71,2435154886756403380228),(72,175930249584669),(73,563003285909807149),(74,1751925545827958790),(76,140752790913108),(77,140200551866512),(78,391848905870377010),(79,6003850764736878003824749764165655),(80,7046955049),(81,1441220604597878813),(83,97020909174013761973354537),(84,31435318121605809014226952),(85,311992929976338370547667189790),(86,192333526872201964047613239863522539680858658383888416),(89,14020088509751603191853),(90,1017931727581364326),(91,4612149944718908162107),(93,27040902567830555050382324939390601838130970656774),(94,855787295843983507),(96,591806370107132173578044407959),(97,609135718375319831090558066835),(99,17047388244),(100,8456249384),(108,4058770142157375053865),(111,66498779238551853317988485),(116,117110539133061),(117,334858122130156204700354054815828440211497),(118,129757943210147),(119,1396255530917609503),(120,103367511432038939215151135),(122,4462664967282649281553711116886164),(123,10604437650),(124,4259864304158361010196879527561763526516654130),(125,14362591383),(126,140754468831419),(127,170158465473180467244652540887359488786461),(128,1108011416508842086),(130,138554371768539),(131,27040947138012647435103793849090623259224062427148),(132,1333121018059104294),(134,77380661402828025145704551),(138,9298154428528259014812),(139,85837127663796649277497364),(141,9408979005408202301480),(142,9445881512850175049830),(143,3969690553638714943402758307590014266570227716),(144,1026923529310306341),(145,309520072654903380956777021462),(147,8782842961082180524517155387441211),(148,66499000599488435621961876),(149,8154447272264659714180),(150,1108014165824995506),(151,999917878962176150),(152,463906499706855465),(158,1157546064809181332),(159,837755300987019325),(160,636378258290555954745581224094),(161,102815948374037),(162,46524764867939166244034989363761840132),(163,881503981245039526145455136804),(164,54500416883051006236483154837909086238),(165,631423777423031921383080345798),(166,9445723876411010965585),(167,7707880214426309588247161948782652),(168,4612140935320965709853),(169,633890586794409892031060770857),(170,19948788832312304915841028),(171,2576175535504918568285705268117510),(172,6936682919879349780620),(174,6287839150930963488727613114073097),(177,56630687825961),(178,9408812373322172121184),(180,77077470577609399957078118),(181,1148543813356666982),(182,1062977070777532518),(183,436895897998401565),(184,9445732885267587178592),(186,129207985799341),(187,30529029805961730265759748),(188,1269911),(189,65893393987040003075834002),(192,9076825023741825818822),(194,1765446791144415238),(196,135255098581139),(197,9076798001593970114656),(198,1067479020399337536),(199,116009349562500),(200,9408947481311798935648),(204,1108004270018969779),(205,124829560837039681944076347),(207,58491711498357110131198262056566652948),(208,262470491963644302907209203716),(209,88521357631584),(210,88521223315552),(211,2150158270166174178968100162125830),(212,10805805153),(213,6287839150930742105270283759910916),(214,1022438076189417574),(216,107602773289988397866491940),(217,1720444884832018494),(218,7261870192065221342183261403791369),(220,1135037413930541228),(221,25578687423725387614003365233425953149450558447624),(222,140754468774061),(225,124805442584708),(226,4612208489314839388189),(228,105015844126881),(232,1108016365586137190),(234,9482770437469616513097),(237,1040424),(239,124829523934498704933519419),(244,42540468488664174235276200276681629728),(246,1661883792736231465),(247,1022612829947937540305115201595),(248,108312768168068),(250,1612345848116297775),(251,8458074324795143319346465632493574),(252,436889300727308324),(253,563009333827739707),(254,71335294344894095927042151),(255,3791284592382594393244929773927636009186541572),(256,12618036868861838139465),(257,958536),(258,16040419431),(259,29017319088586640263872516),(260,454916893577682985),(264,9372085526058553942142),(265,1108011416710242477),(266,77380587615854478818246834),(267,124258908258430),(269,139652943274081),(270,1144009421564157985),(271,3246919725035668291604),(273,1004422578033909857),(274,1026937271662518356),(275,10920940921525390065669),(276,9076779984446278746275),(277,4727929505173082387289685531836720894293065758),(281,1139541012482883628),(283,1058473471150235812),(285,1630311),(286,138550948757565),(287,77380624540853527964393598),(288,9445732885813583937617),(289,552187755378171936426568089746),(290,14564253792),(292,117112149655684),(293,527425932905113608858195280020),(295,309516445619334241273044607008),(296,8449559148646389416082),(297,990910129816895584),(298,49183545452349638165994009288706891782),(300,1004424227301081185),(301,37782658542146602651721769),(302,1022612829947951051103997313083),(305,15302434957),(308,117110539059357),(310,1396172513696243753),(311,1450156),(312,162734633721897),(313,138554371768365),(317,108208232828437125285986342),(318,1004422578033614945),(319,125355868815397),(323,1107983375740846212),(328,17047388225),(329,1108002618268205205),(330,10805764245),(333,126035128849273409461657641),(335,563005483657797637),(336,15369789542),(337,37782510927668210982633480),(338,170428463366166),(340,77380661402827475390095462),(342,117654656909353),(343,572010484828954662),(345,3023145),(346,8117526748223207784580),(347,1053967672365326439),(349,129757741613158),(352,128108339978342),(355,9076870065235590168678),(358,851266099801849884),(359,77380587534777040806494304),(365,959369536578289811),(366,9445872501804039340245),(370,633902378211985195845050425441),(371,1067478471247413351),(372,77380661402828574096343218),(376,1860056472004927510),(380,12987079838376689066016),(381,175926222905376),(382,9408947481312000262240),(383,120960709206212),(384,38388006945228295068459095),(385,170432221634591),(387,103365704179860),(388,9372054002511503736934),(394,12987070831177165832221),(396,1153056760108064967),(397,1711436584387452957),(400,124830667718254094275362875),(401,990910679573217442),(402,12986944727089064575008),(404,963826950005588009),(407,140754468831405),(409,124829560837039681943617595),(410,1153060607123480672),(411,108312969625746),(412,8043627195683594150051),(414,38388006981260940847939644),(415,8707908163813708038348),(417,42540468488664174309081204712582488102),(419,122608030015634),(420,3579082721602243469344),(422,11953868503918762827780),(423,128657491853376),(427,2023623),(428,125358017388676),(431,179226167279687),(432,9076870068534930620518),(434,1753287),(435,9076843043636752203878),(438,1261061227816394772),(439,1860088909208748054),(440,10330901807551499018260),(441,8449590678241492107427),(442,37783211962496408064008265),(447,1441205211434950685),(452,633902378211759997169567588415),(453,1711436583045398557),(457,990887036314665093),(459,68917147395630622938906727),(462,7221379655909920692008560791986196),(466,633902378211769004919182737511),(468,9076870065234516426854),(470,131407344418919),(472,1135009365041324077),(478,2023526),(480,1333122119449780262),(486,77380329284861958158696550),(487,66498963701488990584733843),(488,1139541012483776576),(490,9076829527891074662502),(491,15638241382),(492,15532721515548778242116),(494,12101528030949210136584),(496,2535603289261842402443279603367996),(497,9076770979996407218325),(498,131407277514854),(504,77682892722613247452635286),(511,15235047526),(512,140203773485158),(514,10330573020586492215313),(515,227057674346537),(516,1657393389329055789),(517,140752858054758),(520,1112458933458960443),(522,129757741351014),(524,1044959371652776038),(525,76775866397583089014980710),(532,257522055946651336867326459912),(542,9298149886439818182740),(544,7986798656),(545,1044961022195704019),(547,64382236712521716808835174),(551,999917878962077846),(554,9298212976966775767068),(555,117655730970688),(559,1108014715043725414),(566,119311441764448),(568,14564384864),(569,14564368480),(570,119311374647393),(572,9076843043636752195686),(573,8449586183989391482982),(574,7895909081719306002460),(576,125359560679527),(579,17249067104),(585,17249050720),(591,141304359002208),(593,139103053717600),(597,122610379333728),(600,139103053258848),(601,121510330343520),(602,121510733455456),(603,139103053766752),(608,121510330736736),(610,141302211256416),(611,140202699579488),(612,140202699612256),(613,140202699120736),(617,141302210764896),(621,9298154428527721807969),(623,122610379268192),(625,1135024762163879977),(626,122610378874976),(630,9445732885817342558304),(631,9445732885816805687392),(633,1004422578033639521),(636,1139532208202743836),(637,1441220606745387053),(639,1153060607123488864),(640,9445881518900173791328),(688,13134568226422339960868),(691,9335119974269178150956),(694,1657385142522028073),(706,1657385142992019501),(723,13134568225872584286281),(737,860263),(758,141304223744064),(788,139654017663150),(798,11068816619139666124836),(805,13134644785965663854597),(812,130568490055422470280331314),(837,35666558530789407100928008),(839,17247936584),(851,70126147164364327743799460),(857,1711436585126035516),(870,116561924366485),(878,972894631594852445),(890,207996898847158477818741964804),(898,15089733908562725355524),(899,855787295844180131),(902,3481897),(905,3547417),(911,162732620193828),(916,126035018231867610875183154),(918,3481929),(922,3449113),(925,11843246584620313190420),(931,3416349),(932,3547421),(933,3481969),(935,3514697),(938,117109599527069),(942,3449129),(945,3547433),(946,3186987),(950,3416365),(951,309516445619203629735683063820),(959,3547447),(960,3383611),(964,1153060608600219836),(982,3449161),(984,140204713033918),(989,125358553669749),(996,287228688618555570703380414472),(997,3449173),(1001,3383639),(1013,1144003375592931454),(1020,3514721),(1025,3416421),(1026,3449189),(1032,3449191),(1034,572013784035156041),(1036,38387896309803697845370942),(1043,89070240825408),(1046,2535603293493636200440489587474482),(1048,188022797295701),(1053,990909029164671124),(1055,4612172460518357303325),(1063,1062952328209211555),(1080,13134644787616005259300),(1092,47833118367773),(1117,114856106887287382635020348),(1120,855787295844049043),(1123,990910679573217413),(1134,65893984296366659362726035),(1146,9445881518899099525266),(1148,468430991934431270),(1149,1044961022799544357),(1159,170432221462547),(1162,990910679572709445),(1176,130870057292402344325283848),(1184,10920927395333613625352),(1186,812119194395164532798566768648),(1201,1612349146651205673),(1211,14362271808),(1233,106389051204313617468227613),(1245,12819316881),(1246,1157541660923265108),(1247,3416405),(1250,3547457),(1251,9408947483511157735574),(1257,125355869642899),(1258,3383607),(1261,262472608100405034160608231430),(1262,3383655),(1264,1108009767845666994),(1265,3416445),(1271,1441205211435089980),(1273,9076770979996205891733),(1274,106390084249006641569333277),(1281,31435318121604709502599176),(1282,9076798002144061595846),(1284,1153060608197230765),(1288,108203214782563847118798889),(1294,9408839395470833500310),(1296,175926223011869),(1299,990912329042010260),(1303,3383679),(1304,141304291885153),(1312,8560320693827207323812),(1313,9076770979996407218326),(1320,1153061708848947263),(1321,1153060607123366045),(1325,309521886338974361763350609932),(1327,2892057),(1328,1585335794821406737),(1329,135255299866787),(1338,1441187618913476640),(1340,3578997150460208988201),(1341,1139538264443338925),(1343,139099832082580),(1350,8154420250116200046739),(1351,38388006981259840396427323),(1352,1022438076189417620),(1355,9335043413074439938211),(1357,140754468642973),(1358,139642272211003),(1365,140204712886460),(1366,104466155413658),(1368,12544348970109400285204),(1369,1711436584052031539),(1370,32644834448723071877021704),(1371,170432825614358),(1376,14020097521899197530172),(1377,631423777755086811763161129138),(1379,842268248611397716),(1380,1067479020399337635),(1385,1139531116543770772),(1386,1139541012483776675),(1387,140202900865202),(1389,37783433390988083753132092),(1394,125358755717318),(1398,563013732344012859),(1399,139652339056663),(1400,1396172513494843433),(1401,99135496273106796059893768),(1404,3514649),(1405,1396180759630700585),(1408,141295700901984),(1409,1333122667326545925),(1410,10330613570576129957908),(1414,7221379649562506678158901750562836),(1416,13134568224771998818340),(1425,812119194395110487953636663304),(1428,3837386673831293558792),(1429,10330613577175347306525),(1431,1031427680707649684),(1432,31434469656948460830851080),(1433,3800322046149255307296),(1435,175928370536508),(1436,3984965147613722910756),(1438,1711436586065633340),(1439,1585320401322975264),(1441,170430141284402),(1444,309521885268959629844599250964),(1445,12101951378661172650025),(1449,391848905736151072),(1453,7969952814327913545876),(1454,16576921702),(1455,4280131070491999150116),(1457,102815948374164),(1460,633901773269419509667746979988),(1463,17047404663),(1466,1396172513494769686),(1469,131403183644834),(1470,8707894648615906992292),(1472,1657384043480358985),(1476,9076793500193768792262),(1480,8154447273364238590130),(1492,139103590645933),(1494,202326179414120),(1500,19275915537287626663686616996913905672),(1503,120960709206164),(1505,1477234008990990377),(1507,4295303177),(1508,93998336303003415255498774),(1516,436896996973314107),(1521,1720444883556614203),(1523,116559172567189),(1525,3984960646212380631081),(1527,3984951630217771032612),(1528,69825498636347),(1534,30528623901011674745012246),(1546,3726679198787327827997),(1549,13134568224771998744612),(1550,1153061708849078335),(1556,13134604256868827963428),(1557,1720444884832018526),(1558,1657384043010400297),(1569,139100905013276),(1570,153937533730823),(1579,107598678076773038303813667),(1584,1333122671084642309),(1591,1148542164492017842),(1595,1711436586065502285),(1598,175926223011857),(1603,126034354072504369630486533),(1608,107598678076774687773073476),(1610,1711436583582261277),(1611,89070979162196),(1612,8449599694786998206597),(1616,563005485268607035),(1617,69825901060137),(1619,1139539363417989184),(1620,4612122914325386453021),(1624,95118762942611),(1627,1333204036488601636),(1630,959364588775964829),(1634,107599010100150317097525289),(1635,126035128867282862048190484),(1637,37783211994021603979001888),(1638,125906632155284),(1639,1022435876964696212),(1641,1769950940862922756),(1642,522474188402171945),(1645,10330573020586693599237),(1649,10805764242),(1652,15638233191),(1653,122060220833990),(1655,309521886338974364513270726688),(1657,3023169),(1658,32644834489251619695738940),(1662,1153060607526346940),(1663,990910679572963476),(1673,1139531116745236628),(1679,140753059381374),(1681,886400735498763035596462563366),(1682,1157541660923494484),(1684,1441220604597878829),(1685,107601666485343975495213154),(1687,10330613570576129982484),(1689,35893476559417857741561012497716887612),(1692,10330613570577740668948),(1693,14020088509751603519580),(1694,7708197100478817945883887130083396),(1706,1441205211435065373),(1708,1612358492500041766),(1711,1603350193733672996),(1721,702630265642000443),(1722,8412688192243149996164),(1728,66497819940297229112336524),(1729,1044961022799282245),(1734,1144042962843959422),(1735,56630687899689),(1736,2023550),(1738,1711498158918041660),(1739,1143983581497581609),(1749,162734633459748),(1755,1896153989909913636),(1757,8744815141316982169778),(1761,1031427680707567764),(1766,141295700672576),(1768,1711436585864364092),(1770,140754468577468),(1771,140204712763580),(1773,15301681193),(1785,309521885785499997353873653833),(1787,1053968221517553861),(1796,1053963823135039635),(1798,74357387496987284068671666),(1799,74356907868130568738226372),(1800,1139539913710534820),(1804,17046626368),(1810,1053967671761666148),(1815,8707894651361397219461),(1816,8560320698771720806533),(1822,8449455560355388473408),(1824,9335106465116342353948),(1830,8412688192243150135444),(1835,135255098540219),(1838,63140905975321728558710826870551740422),(1847,1396185710385913897),(1848,61146719133637255816206068160781336582),(1855,11806479210458210877469),(1860,1657380194719703085),(1869,1139539363417530432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2185c039081d 0x1eac4df8803190e 0x11a41a08bb906f6 0xc2a01cc05d0b6a) (w 0xd044df8803190e 0x210a185c5b508d2 0x37cc356865307b2 0xc361a086990bc6)) (q (w 0xc261de83d70611 0x1a0423783f51c1d 0x1a042388696862f 0x261c33481c4868b) (w 0x6745a988ad1316 0xda61248d7486c7 0x7740f282990d26 0x2d2c488437983c6))) (q (q (w 0xdf607086930862 0x227c16881511221 0x210c3d685b306fa 0x1a7c24886690d5a) (w 0x5da1bec9210bc6 0xdb441689a3019a 0x6541cf8cdb04ee 0x136c162846112ee)) (q (w 0x32f414e8919113e 0xfa41fa83f70846 0x1c4c3fc837d0cca 0x178c3568849108e) (w 0x21a41bc84910cd2 0x2df21bec9210d3e 0xc5a1c0c3f7031a 0x246423781991c1a)))) (q (q (q (w 0x19f4488823b1b1e 0xe040c684150707 0x33ac1ae89188703 0x1054488823b0692) (w 0x175c41f891086bb 0x227c168819506ba 0x24741c08483097a 0x24841bc849106fa)) (q (w 0x4ac19c435d9462 0x2d8c07482930442 0x22f2095c28105be 0x19f4095802d06ba) (w 0x241aec3791462 0xe0617b8a7886fb 0xe044ac438592aa 0x7c41aa83851942))) (q (q (w 0x32c43498b5b0676 0xb417580e10eaa 0xd740028d910256 0x1a3a1bec37d06f2) (w 0x278c3fc86b1167e 0x1a7c59b87930f32 0xe1e0ce84910596 0x1e643fc8b3f12b1)) (q (w 0xe3645a82c91442 0xe321c7c19d0922 0xe1e0ce8491070e 0x10541c6c9e31b29) (w 0xbdc6aa80a70f26 0xdf41c343958596 0x36441bc812b005a 0x17a095c35d000a))))) (q (q (q (q (w 0xb202fc46b033a 0x178c18041318262 0x3662d980d88603 0xd7616f83970ccd) (w 0x2aac3d882e509fd 0x118405442e58dd6 0x124c079821d02ba 0xb9411f898d1246)) (q (w 0x36440f9867905da 0xaac3d88aee8153 0x33545f5864305ea 0x35644ea86790bce) (w 0x27744b1860f03e6 0x169c239809882bb 0x2e0467484870d2e 0x1d741af88031046))) (q (q (w 0x1c1404f87a70eb6 0x15545af81d903a6 0x7d402489d5121e 0x14ec33c858b065a) (w 0x27746ac8d910b66 0x3cc33485e303e6 0x9dc1ae802c8133 0x155404c8af104ea)) (q (w 0x27746ac8d9113aa 0x19a466a804103e6 0x1b40ec8b5e813f 0x9e4016809b012e) (w 0x27c17a8af104ee 0x162c19681f513aa 0x14ec33c81f313ba 0x25e2f186690b66)))) (q (q (q (w 0x1b8c561817d0281 0xb416f8aad0dd2 0x2dd413a827705ea 0x275433c80970556) (w 0x183c0f98d591b22 0x335402089dd12c6 0x61408540978cd2 0x334c4918af90196)) (q (w 0x73c0ec876116c6 0x9dc0168b5f0416 0x3bc07981b50556 0x1244ea8097131a) (w 0x162c19681f51ab2 0x14ec33c81f313ba 0x335402085e30b66 0xc01140498cd2))) (q (q (w 0x1040548919012f 0x2754499815d0dd6 0x9ec2d9853b03ea 0x183c0f98d590aaa) (w 0x92204fc9dd12c6 0x25e407483f70672 0xb416f89190006 0xa9a054c66504ee)) (q (w 0x335402080a90132 0x27c4c586690092 0x3cc4ea89dd04f6 0x1260f986790aaa) (w 0x315c03686190c61 0x89c02c86690bc6 0x246204cc1f30b66 0x16cc105810305f6)))))) (q (q (q (q (q (w 0x1243ac81f30f22 0x74c6d5409f81e6 0x164113809f00da 0x24cc0f980490eb2) (w 0x2462024c5b301e6 0x1b63408d91000a 0x247204fc3ff0385 0x3be4be80a98006)) (q (w 0x2f22081c12b0081 0xfac0798b4308ba 0x266c002891c8257 0x9e013840a8283) (w 0xa6a0aec5db1ce1 0x29c73f417d85b2 0x332a053c2d7094e 0xb5c0c2c5e30cd2))) (q (q (w 0x5d60ba8040836b 0x1020e1c1e50081 0x9f437441d385da 0xafc15e82051586) (w 0x395c24082c283cb 0xa0c6e141f58502 0x2e446dd8e24840b 0xa0402a8dd50d86)) (q (w 0xdcc020427985c6 0x1b1425b83d084f7 0x2a7213ec2ed065e 0x131c22842e585ee) (w 0x24641fa846d0d0a 0x32c415a42ed922e 0x37e06f80e10eaa 0xad619683310b15)))) (q (q (q (w 0x102123c2470081 0x213c02042fb9412 0xcc63428500865b 0x102175c2eb0081) (w 0x77402041e383c6 0xb7e16f804083bb 0x102179c23105e5 0x934020435d8c02)) (q (w 0x8b6118822c849b 0x1ca117c231045d 0x8c403a40738462 0x886110804080eb) (w 0x102037c06f0081 0x8c4305435f8bf6 0xde653f804086e7 0x2dea1becb630081))) (q (q (w 0x92c02043878462 0xe5e46e80408497 0x1021cccba90081 0x32c4020439f94f6) (w 0xe8e6c080408743 0x9ba1d5ccbd0081 0x1c1c020426f8462 0xece3aa8040875f)) (q (w 0x1021ddcac90081 0x2cbc02043c395aa 0xe4e1c98040878b 0x1021e3cccd0081) (w 0x9402043c994a6 0x46e08d8040804b 0x102109c2130081 0x2a340204237846e))))) (q (q (q (q (w 0x9fe118827e8797 0x102183c3070081 0x8c411e42db85b6 0xf4654b8040847b) (w 0x274a0c6c18d0081 0x8c40dc43d98462 0x3e00780408373 0x10219cc3390081)) (q (w 0x3a402043e7888e 0x846108804081d3 0x1021e7c3cf0081 0x50c020423f847e) (w 0x6f60de80408287 0x1021f7cac70081 0xcbc020421d843a 0x7e118801e865f))) (q (q (w 0x102118c27d0081 0x11cc217404181be 0xa7206fc4b301c2 0x19941fc8435066e) (w 0x37c25980e10766 0xcda06fc47305d6 0x2dc20c427d83ba 0x9241aa83650282)) (q (w 0x2de19d83f50cc2 0x248a1ddc3bb0af1 0xfce3328661024e 0x1410e8b531319) (w 0xfce42483f3081b 0x2dc1dd8141167a 0xb43488b6f0d3e 0x9f414e837d058a)))) (q (q (q (w 0x19943308473086a 0x2de1fa83f907ee 0x77434f83f30d5d 0x8840bd427d96de) (w 0x178c13e43f385be 0xb2c6b9440f8cd2 0xfcc016840f0827 0x10940ee827b0282)) (q (w 0xfdc33280df0526 0xb213dc3f507f2 0xc1c1f982c504fa 0x39bc0f7427d8cca) (w 0x27542068923117a 0x1a4434f86b3107a 0x3a414e802d058a 0x19a413e824903c6))) (q (q (w 0x4b40ba81410bc6 0x2dc24884c10842 0xfdc1fc83f504f6 0x2de06f86610cca) (w 0x29d20bac1df1245 0x248a13dc005043a 0x27544e2827b156e 0x289a13dc83d1092)) (q (w 0x1acc6c682910922 0x91411b85d706ba 0x70c18483d7082a 0x1e4c4f18b3d0282) (w 0x1a7c165803114ea 0x1410e89a111aa 0x289c06342378926 0x1abc359866b0922))))))) (q (q (q (q (q (q (w 0x7bc2eb818d107a 0x248c34c82a1082a 0x114448c4245877a 0x7bc07380f30cc2) (w 0x2a3c41e827b09c2 0x5042f18669167a 0x24844918699048a 0x1a441de8493046e)) (q (w 0x134c12142458d26 0x24640ac8451098a 0x209c1ad812b00de 0x198c3328419122e) (w 0xa7418380df0742 0x1a4c12282c50826 0x386424989210d22 0x328c1de8277060a))) (q (q (w 0x8dc49182b1117a 0x7bc40281b08257 0x6c6651883d1086 0x27545178b4301f1) (w 0x315c32581a081f3 0x126407c88011852 0x104c06f891718ee 0x1a440d88b3d0d5a)) (q (w 0x178c33485b30162 0x78c0ee8141104e 0xef409581cf0386 0x21a448688bd1946) (w 0x124c49086991c32 0x8dc13b8923060a 0x22f41a0814881f3 0x24440ba8141122e)))) (q (q (q (w 0x24640f5860f03a2 0x1b4c02b8be300da 0x1eb45a18303054e 0x20f442189d5145e) (w 0x19d424989210d32 0x15e17282771246 0x4ae64a800d113d 0x215c5f183bd0ccd)) (q (w 0x504007854b024e 0x104c4138b3d0506 0x37c06d80e30532 0xb9402b812b018e) (w 0x248c34c80f90cea 0xa42007c4931242 0x49e00780578806 0x278c2a58b3d0281))) (q (q (w 0x2dc14187930cce 0x38c45b87eb0122 0x49c4c180df01b6 0x26846c8869f0596) (w 0x124c07c800f000a 0x32c1b58112801f 0x34cc2ae863900ba 0x178c33485b301fe)) (q (w 0x200c39a874b0a72 0x1e543cb86670282 0x288405b82130f26 0x11cc06f88b705ae) (w 0x251c10e82811306 0x23546c884931342 0x15c007802d000a 0x20141ce891080af))))) (q (q (q (q (w 0x178c35688430f96 0x12b4065866b0d32 0x2fc718818e81f3 0xcec55840ff8cc2) (w 0x175c2ed80bb0afe 0x214463b86ad0366 0x1c4c3b189bf13c6 0x284440b880f1022)) (q (w 0x14e415085ad0c2e 0x3e40a080ff0cce 0xa6444f8be7095a 0x243414080cb001a) (w 0x248c34c88bd10d2 0x2ee70c866b0806 0x12b444f8129079d 0x201460d40f98922))) (q (q (w 0x209c07c86ad1086 0xc1c0a081e30bc6 0x2ec1e3837d0242 0xa0433586910d12) (w 0x1a64007802d05be 0x124c02b89211246 0xf9c14981208177 0x277440280890abe)) (q (w 0xb7c140883d1086 0x3fe45e85b30426 0xebc19d82f500f1 0x1244191842d035a) (w 0x178c33480ff0d5a 0x84c33381410a72 0x245c2398689016e 0x248c49086990176)))) (q (q (q (w 0xb414082df00ae 0x922007c493001e 0xa04074866707ce 0xb44248802d035a) (w 0x54c59e86ad058a 0x11cc00785e30cd2 0x84c01640578d32 0x1e645e840b1946)) (q (w 0x12d405bc4c1069d 0x2ee1fa82ff08be 0x101414f81450549 0x118c0dd80f30d9e) (w 0x243405d891900e2 0x178c34c847310d2 0xa4a038c05d0cd2 0x73c090824d0442))) (q (q (w 0xd641318871076e 0xb7c07480710676 0x1a5c2d18e190502 0x101c4ea81531222) (w 0x21243b18713107a 0x15c42188050f5a 0x3c23980790282 0x248c45e80df113e)) (q (w 0xb945a1891880e3 0x1c401681df04ee 0x50402b883d13aa 0x22f4491800f00f2) (w 0x37c44f84731c32 0xb7411986c880af 0x24840e982fb0946 0x15e007847300ae)))))) (q (q (q (q (q (w 0x19ac48884690619 0xf1c651802c80e3 0x22f403881410816 0x11c0a040799246) (w 0x11c448c891106ea 0x6342be40bb8cd6 0x27cc5c48661022a 0x8ec48888f91232)) (q (w 0x3414c840b03e6 0x1c403c85a30282 0x22f424880bb0d2e 0x3c49182311242) (w 0x38ba05dc057122e 0x2fc1fd80e5031a 0x23e448c89f30cc2 0x102c0f9823b1222))) (q (q (w 0x1e40a0800d0532 0x245c45e892300e2 0x662038c6970b46 0x1e620583c50476) (w 0xb440082e50665 0x73c07c83fd0ac2 0x248c012829d104e 0x227c175800d060e)) (q (w 0x24441a085e3095a 0x66c3d4894481f3 0xa040cc802d06b6 0x1e40a080f90cca) (w 0x1a5c2d189231c32 0x12b444f82eb001a 0x22f4488805d08d2 0x20c40a6837a81f3)))) (q (q (q (w 0x7dc1a087d50f56 0x3e448c80470282 0x21a4488846900ba 0x2ec48b866b117a) (w 0x15c03886970b46 0x1c600782311242 0xdec27081870481 0x1ccc3d588310222)) (q (w 0x5040fb83410faa 0x3cc023805d0b6e 0x116423889191222 0x245c33580bb00e2) (w 0x248445e886900ae 0x1b202bc00f0462 0x22f402b83bd02c6 0x42c1ef808e80af))) (q (q (w 0x1d2c0a1820b0c72 0x73c0ec87350eba 0x2cc43ca8797005a 0x251c2f1809115da) (w 0x19a416b805d000a 0xb41f1837c80e3 0x363c59481c3131a 0x3644148823b19d2)) (q (w 0x23544ad805d0b46 0x1c4042408f800a 0x256c047840b0282 0x37c68f88b70b46) (w 0x87414888d508e6 0x3e0078057000a 0x15e132825f048d 0x1b8c1308267048d))))) (q (q (q (q (w 0x554105405780ae 0x4441bd816707be 0x1eac06780d51062 0x1f243ea87330eb6) (w 0x19ac1f580f303ee 0x1c61a0805d08d2 0x2512047c2a90331 0x20240c8874f06b6)) (q (w 0x73c4138b1107fa 0x34183829d004a 0x9645e800f0cfa 0xf4c39983710041) (w 0x12b406980390616 0x11c40478025113e 0x1c448c8345098e 0x2a4234805d0bc6))) (q (q (w 0x19f401389111bb6 0x2434201800f090e 0x19ac00188bd10d2 0x258c30786e0804b) (w 0xe626384870cfa 0x6ac15283890059 0x200c02c82270132 0x1dfc3b1881f121e)) (q (w 0xe440b880f13ba 0x7cc33c84870cfa 0x2fc47a40598b5a 0x1e411d8191089e) (w 0x3c26384870cfa 0x264155407188e2 0x1dfc3b18803103e 0x205c40789dd04ea)))) (q (q (q (w 0x1c4054803900b2 0x7cc33c890d001e 0xab400188bd004a 0xc49088bd004a) (w 0xa9460e8962804b 0x7cc33e89d513ba 0x1a7c075405981e6 0xfa41fb8339005a)) (q (w 0x130411440798cd2 0x209c03c842d096a 0x2d6c14780e301b6 0x357c2ae81cf0676) (w 0x11cc68f85a30cfa 0x22f400786cb090e 0x1e629d85e30cd2 0x277402c80391231))) (q (q (w 0x3c24380791002 0x11c48c4039917a 0x24740388911008f 0x22f400784870072) (w 0x4840d5802c8073 0x32c06880cd020e 0x4ec09c8135026e 0x1d8c0888405021e)) (q (w 0x22f448687130e92 0x1a7c16888ba80b3 0x48414e802d19fe 0x24742f18669039e) (w 0x2660f1824880f3 0x21c419d8b5b0862 0x202c48e830700f2 0xfa436e40bb9092)))))))) (q (q (q (q (q (q (q (w 0x1a7c16887290d6a 0xf7c0d540cf84ee 0x183c15c86330232 0x7ac0e683a9041e) (w 0x9dc34f82d10556 0x8340ec83e7005a 0x27c41387370e1a 0xa3c07180db021e)) (q (w 0x20ac05d80cb0532 0x19f44ea878100b2 0x24343658d1f0b46 0x22f402e80df113e) (w 0x11cc205891d0bc6 0x244423180f30cf6 0x121c01c843706ca 0x1e408340bb801e))) (q (q (w 0x4d409b80cb019a 0x1014087813b0272 0x1d143ac883d0222 0x3cc23180bb0e62) (w 0x24343658d1f0b46 0x11cc20580df113e 0x121c01c891100ba 0x199a03cc8bd001e)) (q (w 0x131c1fa82c1011e 0xe403c891905fa 0x11cc68f867d1242 0x1b2c24380250046) (w 0x92c00e4039801e 0x3dc132825f01b6 0x117c50e817f0626 0x131c1fa8c6f0dce)))) (q (q (q (w 0x19a42f18cee803b 0x22b44c3819305ee 0x23c00e40798d3e 0xbf426383e50582) (w 0x19f4016813f00f2 0xe43658d1f01be 0x9401184730816 0xda200ec00f090e)) (q (w 0x3a41f380bb8526 0x102c00e828101d7 0x9401184730cfa 0x16a00ec00f090e) (w 0x232c456898705ae 0x287406083ac80b7 0x16c26383f50662 0xe9417a8311061e))) (q (q (w 0x37c33e82810426 0x121c012802308e6 0x16e00e8039001e 0x121c2398ce91a3d) (w 0xc446540c18d96 0x16c01680c100e2 0x121c0128023003a 0x393200ec039001e)) (q (w 0xa640f181dd0492 0x9dc17b809c80b7 0x7401c82cb00e3 0xa0423980ea8183) (w 0x3ae007867d0426 0x2dd207cc4c902e1 0x36ac3ac89d501e6 0x73c1cb82f501ff))))) (q (q (q (q (w 0xc8c143829d0982 0x3ac19c82930492 0x304016828101d2 0xe4015867d003a) (w 0x94011847301f2 0x2ea00ec00f090e 0xa0407483390426 0x8c23980f90cfa)) (q (w 0x2ee0078487004a 0x262c17e83e50661 0xb41648b331112 0x11cc68f867d0176) (w 0x22d40c9802b0d96 0x121c012802301be 0x7601c801d001e 0x7427f80970461))) (q (q (w 0x25a00ec00f090e 0x2442012c00f090e 0xb1423889191692 0xb40e989210d3e) (w 0xbac44f80d305be 0x3c2438023003a 0x39c0b24039804a 0x1746c7868b1232)) (q (w 0x7cc11d891108d2 0xd041f040bb8882 0x9c488891d08d2 0x168c45e82770176) (w 0x12b406980391a3e 0x94490889f0d3e 0x3c24386cb0046 0xb417581d3058a)))) (q (q (q (w 0xbb2012c01d05be 0x2aa01cc0e701e6 0x25dc648843f0606 0x2efc19d83e91232) (w 0x12742578435085e 0x200c4f186b50922 0x1cc439989d50fa6 0x1a7c4868473021e)) (q (w 0x2da055c5e30cd2 0x2ee1fa825308be 0x2de22f80b7085d 0x20f442489d500b1) (w 0x444389865880b3 0x1274257813b02ee 0x2dc1f480590d6a 0x118c05580d1019a))) (q (q (w 0x178c05d891912ee 0x244448e805d0cd2 0x347c2d180f90816 0x22f443486cb08e6) (w 0x121c01c82770d3e 0x33a02cc4030cfa 0x19a429d85e31a56 0xca2055c9e31006)) (q (w 0x24741c1891107ea 0x7cc15587770156 0x9dc01c80590882 0x100c490889f117a) (w 0x11cc68f85a301f2 0x2cca01cc6cb090e 0xa5c01c802b0326 0xbac16f802d0516)))))) (q (q (q (q (q (w 0x9400e82c503a6 0xc41664059801e 0xa5c01c802b00b2 0xbac16f802d0516) (w 0x9400e82c503a6 0x178c0fd4059801e 0x2ae17582cd1162 0x2cf422f84c11c49)) (q (w 0x1e44f183f504a6 0x9dc18f809d0f26 0x35d203cc69f05ee 0xfd4260845f002a) (w 0x1e4444898b087a 0xe402c840b0156 0x11cc145829701f2 0xbac01680250806))) (q (q (w 0x7416282df03a6 0x3e007867d090e 0xa5c1b1838f177d 0x1f200ec00f03a6) (w 0x2b9404783e50a0a 0x102c0028d1f1b22 0x4746898014804b 0x15c012836506c6)) (q (w 0x33fc1318d75076a 0xc1c14e8b5b0cca 0x102c02d82b1001e 0x2b5a012c0051b22) (w 0x355201cc6c50846 0xe445a89590e76 0xa3c07180db013e 0x3c00e80250196)))) (q (q (q (w 0x6740f4401d8816 0x7454d89591332 0x3c68f840b0b46 0x256200ec0051b22) (w 0x1fe41fa80cb033e 0x1e644c5843d0e6a 0x67459b8b530f2a 0x3c00e86eb0206)) (q (w 0x760028d910806 0x1bac012cbd91315 0x124402f85668073 0x1b146ea86c30976) (w 0x11bc01c802503a6 0x234c00ec00f003a 0x74c00e811a804b 0x7a44ac401d804a))) (q (q (w 0x84c4cc802b1bb6 0x146c8819d005a 0x40c2174025801e 0x92400780250d26) (w 0xf9c0028d910526 0xb416f80e90502 0x375c25d812c804b 0x92422f80251556)) (q (w 0xa0416f80e907ce 0x960028d91005a 0xf24555835f1c81 0xe620186eb065e) (w 0x4744ac835b0691 0x100c248810308aa 0xecc015800f033a 0xb241628039116a))))) (q (q (q (q (w 0x256202cc025003a 0x1df457c811100ba 0x10f423080f31686 0x67401580e100b2) (w 0xe445a827705ee 0x9400e82c50592 0x2aa00ec403001e 0x106414e802d07ae)) (q (w 0xa4c1b281e301d2 0x198433283f50492 0x21a012c0051b22 0xd54055829d0cc6) (w 0x78c0748433005a 0xc8c237836501c6 0x1665a989508073 0x3c0ce82cb0702))) (q (q (w 0x229412788b080b7 0x84c6ed82630746 0x10cc19d805b005a 0x11bc01c804d01b6) (w 0x67400480250646 0x3644007801d0d52 0xb2c5a94025800a 0xa0c16f83e68073)) (q (w 0x5a4650838480b7 0xe445682ff0676 0x674004805b005a 0x1aa401282830766) (w 0xe12012c00f003a 0xcec0b481c50cd2 0x1e6354800905fe 0x4cc354839506c5)))) (q (q (q (w 0x2403c84a705ae 0xa0c0ee80798d52 0x1f6012801d001e 0xb5c09986a906c5) (w 0x924191846f011f 0x9403c81c303c6 0x1e603e801d001e 0x38c41d8355011d)) (q (w 0xa14191846f009a 0x3c03e80790cca 0x27d203cc025003a 0x27143fc80a314a2) (w 0x1f60cb880b1012 0x2552047c6690ac5 0x1f4047809d80be 0x1a4c0e7833b1bb6))) (q (q (w 0x10cc29c802b08b2 0xa4c333832305b6 0x84c02d8249050e 0x1e4016828101d2) (w 0x3c01282d7094e 0x9600e80051b22 0x124416b81850139 0x740078025033a)) (q (w 0xf2c0f488a480f3 0xa04074805b050e 0x376c0ce8ca1005a 0x146c8800900f2) (w 0x1aa400780250206 0xd6c08e405b803a 0x12f426783491c4a 0x16c45889550766))))))) (q (q (q (q (q (q (w 0x240ce849100f2 0x1aa400780250206 0x109c2054009803a 0x40c00481c300a2) (w 0x3c00e86a9004a 0x76330813c8013 0xd8a012c0310059 0xb401288b50592)) (q (w 0xcb4052824c8063 0x7940bd809b020a 0x36c14b802b0062 0x72c2a581dd01c2) (w 0x1bac081801d0526 0x146c88009001e 0x198411d808280b7 0x7406d805b00f3))) (q (q (w 0x364400786eb0206 0x229200ec009000a 0x12ec1e1405b88fa 0x43203ec32f1556) (w 0x794161830f007e 0x36c004800f0062 0x72c2a8854b01c2 0xa4c14b807d0056)) (q (w 0x1e400e80051b22 0x146c8800901b6 0x13cc2378d748063 0xba42e786e10306) (w 0xa7415b81e30736 0x1984004800f078a 0xc40028d91003a 0x1a5c2b58ce8807f)))) (q (q (q (w 0x1e66c8846f199e 0x9b203ec3630059 0x16a041c79113aa 0x20e01580831aaa) (w 0x138c047c4a70729 0x1f40e1802b00b6 0x1e416f802d058a 0x74018803f05d6)) (q (w 0xfe004800f000a 0xcbc0de837905cd 0x2400e8031007e 0xc6175807c803b) (w 0xfe18380990539 0x199a03cc0830059 0x1f60028d91003a 0xb7c07483390491))) (q (q (w 0xbac070803e8107 0x26e0e183948133 0x20c04c8079001d 0x2784004807d07ea) (w 0x760028d91003a 0x1f60f181dd0491 0x3c081869319fd 0xa0c142804d01c6)) (q (w 0xb14018409f803a 0xc600e8281001e 0xe4c0e483470dc9 0xc402b80790082) (w 0x3c41d8355006e 0x78c07182810012 0xa140028d91009a 0x11bc04f801d0506))))) (q (q (q (q (w 0xb2c02f80588063 0x12440ce802b09c6 0x24007846f0062 0xae00e8281005a) (w 0x1a5c218835519d1 0x38c004809f0056 0x146c88665009a 0x2600e8283050a)) (q (w 0x375c25d835f0029 0x74c375832f1556 0xa0c142804d0012 0x7544ad4009803a) (w 0x84411f8141003b 0x2400286a903a6 0x263401c802c8057 0x19941fb83f50106))) (q (q (w 0x1401589a1043a 0xf1472640318012 0x1eb45914057853a 0x6643ca814106b6) (w 0xcec1aa846b00ba 0x10c44ad898d13de 0x38c165803905ca 0xa1414087eb005a)) (q (w 0x1e600288d50506 0xc403c829300ad 0x2410e802b1342 0x15e00780051b22) (w 0xf9c1d782f5014d 0xe5433481408107 0x129c041802d038a 0x15c0ee83b3116e)))) (q (q (q (w 0x268410e8d9100f2 0xc446a800f0056 0xf9a018c009000a 0x87401c802d0502) (w 0x263446a895b1b1e 0xac4d0803108de 0xb6a02bc0050012 0x50402b804d0052)) (q (w 0x363c01680e908f6 0xd944ad803901e6 0xc422c846f131a 0xac4d088d5043a) (w 0x266a014c0050012 0x23540e286690136 0x22dc00784a7000a 0xa416f82eb005a))) (q (q (w 0x14004802b1342 0xa63f88b3e8013 0xfd423789110336 0x248c70c8bf11232) (w 0x65449084a7005a 0xc61a489108057 0x66c1ad87a915e5 0x11bc0cc846b00ba)) (q (w 0x19945f889191222 0x227c1d588bd1c32 0x3c49184110056 0x106a015c02d0012) (w 0x244440a83ff08be 0x107c34a891906ca 0x15e491868d08de 0x65417c8a5f06d9)))))) (q (q (q (q (q (w 0x27cc1ad803080f3 0x1e448c806d07ea 0x24840ca84a700ae 0x227c06588271246) (w 0x9a41be82db117a 0x3c015828101d2 0x11bc726402b8012 0x55c48840318532)) (q (w 0x15e434890d0602 0x98c1d18bf10059 0x12442538433113e 0x209c018891900ae) (w 0x248c49082990282 0x78c0e18009001e 0xae015807d03ba 0x1a9465181ef0051))) (q (q (w 0xa7401689110cc6 0x76c07181e301d2 0x227c0ca84911246 0x1a24348800f09a2) (w 0x12ec11981d30d86 0x122014c0090056 0x86c17a8b7508a2 0x7d41cb877f02f2)) (q (w 0x328c044802d102e 0x924413828508be 0x329c49181db001e 0x1a4c03381410d12) (w 0x8cc0e984cd0d86 0xa401580090976 0x154421186668053 0x1a2401483790506)))) (q (q (q (w 0x12ec65382330d86 0xa601581d30012 0xffc2eb861701b1 0x76c1e889e10d8e) (w 0xe640a086891246 0xac0e980290d8a 0xa4c01f40318012 0x1a2434980310646)) (q (w 0xac0e980290d8a 0xc41478cfe8063 0x74c01486c50d26 0x297c69740298056) (w 0xae45e8911167e 0x248444f8195094e 0x2400780cb01c2 0x10ca018c0291556))) (q (q (w 0x98a024c83b007e 0x61c02081610386 0xdec3d987130222 0x16dc02e82a3113e) (w 0x244423080f307b6 0x3c49088bd1232 0xa45df8aab0012 0xc601880490676)) (q (w 0x109c21081c31c99 0x19a42f18d3c8083 0xcbc1af8ca68093 0x12449080578dd6) (w 0xdec3d5880313c6 0x376c23583db00ba 0x209c1aa8911123a 0x22f4020829d050a))))) (q (q (q (q (w 0xa4004800f0676 0x10618380310922 0x126014800900ad 0xd9448c8d8f0239) (w 0x22f4218846f1222 0x15c332809880af 0x241c8839b09b6 0xa400780490206)) (q (w 0x24646c780868053 0x10c4237891106ca 0x10418386630cca 0x227a02bc009117a) (w 0x1fe41ed83151c12 0x1a441384591222 0x73c0f184310cd2 0xf1414e803f123a))) (q (q (w 0x124490802900ae 0x1244004800f117a 0xa602083070062 0x38444f81950055) (w 0xc424880290196 0x2bc2014c009001e 0x2acc45e805d1262 0x10544ea89e30b56)) (q (w 0x1fc43fe87f30386 0x20fc59f891d0bae 0x129c488846b02a2 0xbac490889f032a) (w 0x2401482c503a6 0x444f4009801e 0xb140e982eb1242 0x248c4e389188053)))) (q (q (q (w 0x328c11d8d8f031a 0xae48880510afa 0x29841158e5d02b9 0x208c1818afb0d5a) (w 0x1cb44ea89e30fea 0xfac3d487ab0f5a 0x2ee41bd864907da 0x1bc0ac802b0676)) (q (w 0x19ac34f8ca9113e 0x119c434890d0942 0x244402e85b707b6 0xbec348839e8057) (w 0xb445e802b1242 0x209c32f866306fa 0xa4183829d050a 0xae0078009122e))) (q (q (w 0x3a6c44f8c151221 0xc636286c306be 0x2f0c488403f8d22 0x7bc20c87a906b6) (w 0xc42f686a51946 0x2482018c8bd007e 0xac0548031002e 0xb414e86630cbe)) (q (w 0x245c014830706fa 0x83200bc00f0012 0x354586402b978e 0x14fc0ff40318696) (w 0x2c342b185e5023e 0xfe3368c290ac2 0xc401f83411221 0x73c2338869121a))))))))) (q (q (q (q (q (q (q (q (w 0xaa018c5b3122e 0xc4405802b8ec6 0x3c05885b3039e 0x2448b81c30152) (w 0xc401587d08063 0x78c05488270b66 0x22f400b81cf0386 0x3c48b8029060e)) (q (w 0xa600180178012 0x2cdc56d80450f25 0x22ac05688c08057 0x2d7c026802b05ae) (w 0xc1c0e781e30d22 0x328401682df06fa 0x364400785b3033a 0x155469282250f76))) (q (q (w 0x1400489830046 0x5c00480291192 0xc00488c88053 0x23c4554031802e) (w 0x29e201fc0031302 0x253c34882f71b06 0xf1433180030046 0x24007803f05d6)) (q (w 0xdf40168031002e 0x74c37582fa8063 0x5c00482910062 0xa400480ef0386) (w 0x349425381b4802f 0xa60ca8917000a 0x3444f816f1221 0xa44063800d917a)))) (q (q (q (w 0xc60048017001e 0x2e405f83f10179 0x3c001800c807f 0xe342bf4041802e) (w 0xb5c048897d0f26 0x3744558029094e 0xb201dc9170076 0x3944be8395007e)) (q (w 0x26040998029094e 0xeea014c9170dd6 0x13c4be82a118de 0x325c1f7802d1942) (w 0xa3c14b80291156 0xec48b819d0d26 0x1bac02089811192 0x5c14c86910062))) (q (q (w 0xa1a014c00f0012 0xb417a83af017a 0x11840798039043e 0x67401d802912f2) (w 0x3c0208981122e 0xa3c14c82970196 0x243488689002e 0x25c014c0310dd6)) (q (w 0x3400b40318012 0x3c00480290046 0x363c4c340098062 0x3e0018980801b) (w 0x21244e282f71a51 0x365c46a40178166 0xc606681a68053 0x30a01dc07b0011))))) (q (q (q (q (w 0x644f9842f0906 0xfd418b8a051486 0x227a00cc68108de 0xd0a01fc8b7000a) (w 0x1060f985ad0a76 0x8ec23783f50295 0x1bac02088b100b6 0x106004867d1132)) (q (w 0x226402d823b0031 0x10445a80771162 0x2444f80031156 0x10601f889903e6) (w 0x1eb41ad8bc31149 0x13ec455879502d6 0x227c45a80030012 0xfc44c84870dd6))) (q (q (w 0x71c1e640458082 0x106423c836700a2 0xf5c150867d0632 0x13e001889e8093) (w 0xfc02280491156 0xa5c21a40418082 0xa6a022c4ff09f2 0x11445a804985aa)) (q (w 0x1584744833b08e6 0x1d6c3ae88031046 0x179c0eb889f0e3e 0x13c45588a50012) (w 0x226402088b10b66 0x178c0eb802a808b 0x24015c2d50cd2 0x1bac44f88b5009f)))) (q (q (q (w 0x1044588045090e 0x34ea01fc03f1132 0x278c4018cc50be2 0x36c071804c8083) (w 0x125c08b8218808b 0x2043b28095019a 0x6dc2e2879f0dea 0x8d4032834d04ae)) (q (w 0x51c2b081090b0a 0x16cc2f38e8918c2 0x1d1c169800303ae 0x1d743c988030eda) (w 0xdfc3cb874b0f2a 0x12942ee803080af 0x2e04582871f064a 0x16dc1ed805f08d6))) (q (q (w 0x1d743a587f912b6 0x1e543cb87990e6a 0x251c44a82d306fe 0x248c0ce88d50012) (w 0x7e177801e8063 0x13ec02dccf31701 0x16dc00f89a10bd6 0x7e00488d512b6)) (q (w 0xac4d0801d1535 0xc401f801f1336 0x2446a89230522 0x1aa4042895a803b) (w 0xe9c3b7401f91aa 0x2c0c2048255040e 0x31f418f83270e3e 0xb543c9875b1042)))))) (q (q (q (q (q (w 0xa4400f89a10092 0x75c00e88950006 0x248c46a85b30012 0xd940148308803f) (w 0x12cc1298029931a 0x183c0e8402b81c2 0x1d2c105863103d6 0x17ac3ca87970eba)) (q (w 0x36442058b011442 0x1742db82d308e6 0x8ec00c80288063 0x2446a895b0062) (w 0xa44491802b007e 0x7400f899b1246 0x762f58c2c8033 0x97200fc4b3007d))) (q (q (w 0x128435940299946 0xc600280c88057 0x38401f4065917a 0x15dc1a9833e80d3) (w 0x74490406d8cc6 0x94c07d406f9222 0xfa03bc173052a 0x12fc01f407985ae)) (q (w 0x2060b0803e80fb 0x20e02487931a51 0x333a042caab0281 0x131c00c4087808a) (w 0x20ac4e284fa8113 0x23e464894f003a 0x140478d250045 0x26f4011408f8012)))) (q (q (q (w 0xfa011c005011e 0x18644ed408f85c2 0x127c00c40958c22 0x1984212857c812f) (w 0xf6c2f589588133 0x1aca04dc6370c62 0x1e624884b300f2 0x74204fc023122d)) (q (w 0xd5c18c40a3877a 0x29e3328250814b 0x1612054c6791421 0xc00040ab8b66) (w 0x2b62a881fc8003 0xa2058ccff01e9 0x1bac00c40298d4a 0x2e636f8018816f))) (q (q (w 0x6205dc5030031 0xc3c00c40bd8622 0x3063118018817f 0x62061c4010031) (w 0x132c00c40c7890e 0x33637180188193 0x62067c6e50031 0x1b2c31440198dc2)) (q (w 0x356092803e81a3 0xfa06bc0d7007d 0x134401f40d985de 0x376258803e81b7) (w 0xfa06fc1a5007d 0x56c01f40e18346 0xfe0af803e81c7 0x6a203ac13300e9))))) (q (q (q (q (w 0x4cc17940e58266 0x1fc070808a81d3 0x2fbc488407f89da 0x3d61ad81f881d7) (w 0x9c307833d1b99 0x82c0f581f30146 0x338a07cc05d0142 0x84227844d07fa)) (q (w 0x348a010c4710112 0xf4c010891908ae 0x2462010cdcd0c66 0x6427080890402) (w 0x8ec0f980210c1e 0x373448880a1004e 0x278c4118ac11b22 0x1d6c3ae87d313ba))) (q (q (w 0x8633584030eb2 0x19ac20180f91221 0x172407640218042 0xd8420c826b01a2) (w 0xa841eb83bd06ce 0x73c16286a681a3 0xa04488871f01f2 0x3734032802911e6)) (q (w 0xef41eb82a1004e 0x1d8c41e866b0806 0xa600485eb1092 0x11c422784e11855) (w 0x2a4073856d0c9a 0x277451782f11046 0xf0448c87590eba 0x16ac11d81f31b1e)))) (q (q (q (w 0x2a645e89110c2e 0x202c073c76304e1 0x2448e85e70b4e 0x20aa076c0651222) (w 0x3734073c06f01ce 0x2a448880090bda 0x2444073800881f3 0x1e2403e834e81cf)) (q (w 0x1f662186c51baa 0x31407b817f019d 0x224238844f089a 0x3e403e80e7018b) (w 0x2a46c8823b01a6 0x312069c8bd01da 0x11e6e680471b22 0x3166c880890315))) (q (q (w 0x3b411d80471221 0x58c45e40478152 0x331c41040e79232 0x248403785eb0942) (w 0x1f403740f78bda 0x1d7457c88231656 0x1740f9820b0ec2 0x22f406980f71222)) (q (w 0x16ac234800901ce 0x1f607680a91222 0x11e03e80471179 0x2442000c2d90001) (w 0xaea03ec8bd03f2 0x37c03983bf0772 0x124406a80e3007e 0x2b0435688f305b2))))))) (q (q (q (q (q (q (w 0x17ac01486990166 0x373424989210cd6 0x11e41ad807d004e 0x441ec83d70542) (w 0x11c1de80090806 0x179c0754011839e 0x73c71e891d0053 0xa340088009117a)) (q (w 0x247413f80288023 0xfe00488bd0053 0x82c0f58bad0145 0x1ecc3d687631046) (w 0x11a402e835b06ee 0x4c05085d70676 0xf5c03680511222 0xa141418827007e))) (q (q (w 0x100c008829d117a 0xedc3664011808e 0x100c1eb816d00a2 0x22f40148011008e) (w 0x4600882990012 0x82003c6bd000d 0x124c49088bd0bd6 0x11c0048403004e)) (q (w 0x8601f8011058a 0x11d400984450201 0xb8c003840b0516 0x39400083bd1242) (w 0xfc00880090806 0x1ba000c021008e 0x17ac01588450e96 0x310c4908021058a)))) (q (q (q (w 0x22f400480110002 0xd946c783d48003 0x19c23789111232 0x22f46c88001013e) (w 0x3345698222800f 0x43c30780cb0032 0x24641ed80f30c66 0x27c22c846f08e6)) (q (w 0x1742f68d910002 0x1d74411876115f2 0x1d6c40185610676 0x22f42d985e70e3e) (w 0x1c48e800904fe 0x128c0ca80da8023 0x280c08780cb086a 0x4e02e80f308c6))) (q (q (w 0xfd40c080f5059d 0xcec00880131232 0x1d844018af90ac2 0x404f871f0eb6) (w 0x16cc13f85ed1b22 0x1c48e85e7117a 0xdba003c9110012 0x8243ac833501e6)) (q (w 0x1c000809f1282 0x4645e805d0012 0x128c27f8297177d 0x22f400889190412) (w 0x24740048001013e 0x82445e40119222 0x124c488891d0012 0xabc47940118022))))) (q (q (q (q (w 0x110c1b38e5703d6 0x20541de83d70542 0x11cc488891906ca 0x27c008806708de) (w 0x39a003c0070002 0x46000809f08de 0xd8421985c90371 0xf5c15084430576)) (q (w 0x241de846f06ca 0xa8400d84188027 0x404f846f06ca 0x4a00dc01107ae) (w 0x404f800706aa 0x290433340138022 0xa841b381c7037e 0xd9400883d7077a))) (q (q (w 0x86000809f08de 0xd54009829900a1 0x460088001013e 0x84008801b104d) (w 0x240f6806e8023 0x404f84731222 0x22f40038011123a 0x124403489148023)) (q (w 0x200c020817d0ac2 0x19a44a081d70eb6 0xa8414080b48027 0x28a00dc001013e) (w 0x2064105860f03d6 0x23cc19083050eb2 0x19d406883650036 0xf5c1508dcd0d32)))) (q (q (q (w 0x27c009891d0816 0x24842f580110002 0x2f1c4888009000e 0x244402e80128037) (w 0x17ac0088001013e 0x4600480071242 0x1d8c19d88fb0e3d 0xf6c235882b156a)) (q (w 0x17ac488806f00ba 0xa8400480071242 0x6c008891d07ae 0xfd406240118142) (w 0x363c01d89190027 0x404f890d10d2 0x8ec48880071242 0x82c159806e8003))) (q (q (w 0x2400381f30002 0x44488805d0b5a 0x364403d83bc8003 0x248448688690002) (w 0x645e8009000e 0x4ba003c4b5144d 0x461fa846d0112 0x38a00dc0030045)) (q (w 0x23c14e402181aa 0x1e23980068047 0x11ca013c28b0d89 0xbdc2f385b119ea) (w 0x27c484899912b2 0x2cda014c23d0006 0x3402c402b80b6 0xd940ce825b0832)))))) (q (q (q (q (q (w 0x1945df84730d2a 0xb4001809f008a 0xa04331823d0052 0x326419d8665118e) (w 0x27c022883b009a 0x9c14282830006 0x67402c400d8012 0x2efc23985b1047a)) (q (w 0xb4001809f0012 0xb2c5ec8986804f 0x9c4cc8bbf08e6 0x9e0168003013e) (w 0x6742f5802b00b1 0x27c5df84730052 0xb4013823d0006 0x3400280b70012))) (q (q (w 0xa0433288c71932 0x134001809f008a 0xc2006c283050a 0x3a24492887300ae) (w 0xb2459b87970e96 0x27c00680db0946 0x9e140802d0006 0x3842014c2c90139)) (q (w 0x9c014835503ce 0x12ec06d80150012 0xc04f84a3099a 0x12441418285009a) (w 0x9e140802d001a 0x79c2bd86950861 0xae332866306aa 0xaa018c0931331)))) (q (q (q (w 0x134001809f008a 0x2562015c283050a 0x2cdc3cb874b1d12 0x124401580310126) (w 0x9c140823d001a 0xe1c13280cc8057 0xa0c140865f045a 0xcc13780ae8063)) (q (w 0x12ac0458431006e 0x199426f84e50192 0x27c142804d008a 0x34002802b0006) (w 0x12c67440338506 0x1d42398d1f051a 0x30401980cf1376 0x198c01885d50186))) (q (q (w 0x5400f80450cbe 0x1304142804d096a 0x140158003013e 0xc61408283001a) (w 0x10c2019c005018d 0x17241aa80190956 0x54019803104e6 0x197c01584b50982)) (q (w 0xc04f80450cca 0x341418285009a 0x360048027000a 0x53a00ac06901dd) (w 0x13ec3c989e30072 0xb540778015033a 0x9e34f80090bd6 0x7c1298071130d))))) (q (q (q (q (w 0xb540778015004e 0x2e416340278012 0x2fc0df807f01fe 0x2c44c3833705ea) (w 0x31c12984351522 0x233c077801f08e6 0xae0e780051b22 0x1e543ae871f12a9)) (q (w 0x73c1ec802b09f6 0x9c016808f053a 0x24467800d002a 0x36406d8084802b) (w 0x5607780151332 0xbd45a186430245 0x168c005860f019a 0x17ac18d84731a3e))) (q (q (w 0x1e444ea8d911332 0x1e5c3a5879313c6 0x3cc1698193064e 0x96410a80188017) (w 0x9e402a8cfd017a 0x364400582e3066a 0xb421b800d01de 0x1400a80091112)) (q (w 0x31c18d89988017 0x1dc2774019816e 0x4403c808907a6 0x462f5831b0812) (w 0x212013c3f5059d 0x444cc8bbf052e 0x261c2378d1f0b46 0x1e5c3a580190016)))) (q (q (q (w 0x64c193879313c6 0x5400280ef05a6 0x172c07e402b8012 0x13340148061005a) (w 0x9c01584910976 0x168c00889990cce 0x261c1fa846f1a3e 0x278c3a580190016)) (q (w 0x64c19387930f2e 0x5416980ef001a 0x247400480051b22 0x4630881a08017) (w 0x37400ac0d90d89 0xbd46944019812e 0x7043c9802d057a 0x296c026876d0d3e))) (q (q (w 0x18c1ec80350472 0x19a40eb8081053a 0x3416a800b0be2 0x17c433480168053) (w 0x1db431e82bc802f 0xc9c0458793017e 0xa40c380e101be 0x75c00b802d011e)) (q (w 0x7c16a800b0be2 0xc04f800d00d2 0x32da00bc0010012 0xcec2b0880b0ec6) (w 0x376c2f38069086a 0x5c007801f08e6 0x240eb80010032 0x2007c0650016)))))))) (q (q (q (q (w 0x31c06640178036 0x208417a80ab0c1e 0x3354024808316ba 0x2c2d986690012) (w 0x36dc3ca40198002 0x2ff2014c1d7063a 0x262c079895908c6 0xa417a80cf0112)) (q (w 0xae6c881d7066a 0xbc014802712a1 0x64c00582f71112 0xac016847305a6) (w 0x6400482d30326 0x400780170016 0x2a007c065018e 0x66000800f009e))) (q (q (w 0x16cc2f38b3912b1 0x3c005800903ae 0x5200cc0650032 0xc04f80db016e) (w 0xcac2b040038002 0x1e4c021880300ae 0xc169837f0852 0x16cc00481d70bce)) (q (w 0x3c0ce80190016 0x8ba001c0650002 0xafc16180bf0ba6 0x2005c0d50cce) (w 0xe0018005800a 0x3e04680d50099 0xa00ac54b0005 0x15cc001401986aa)))) (q (q (q (w 0xa62ba8002804f 0xa015c3510005 0x784001402d8bfa 0xc60f38002805f) (w 0xa019c56f0005 0x17dc00140358af6 0xe66fb8002806f 0xa01dcb690005)) (q (w 0x144001403f9c1a 0x10e1eb80028083 0xa023c4150005 0x110c00140498542) (w 0x13e05380028097 0xa028ca630005 0x2640014055840a 0x6401880348007))) (q (w 0x62402881f0806b 0x17241b0836507ea 0x104023802b06e6 0x10c0048049006a) (w 0x6241b2402b877a 0xac0178479009a 0x10c02480350002 0x2b877a))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,64),(1,1062966624209109141),(2,127),(3,120410818642016),(4,44),(5,40878020641924908563721617505174003740),(6,1466433),(7,3813556048864383215014489386131484),(8,2251602508857063349079402707206148),(9,968391031161602144),(10,1859747),(11,212),(12,14295801989),(13,1736769),(14,13577366641534864564265),(15,121510329843740),(16,66497856896837420582068252),(17,842270997860220956),(18,837738257080393769),(19,15637979301),(20,15906414757),(21,16913178726),(22,16980484301),(23,1351843),(24,1351813),(25,15906709701),(27,16980484331),(28,128657491927237),(29,77380587557297238167953556),(30,1477237309136633923),(31,9076779986095948996786),(33,1908838),(34,117108861214785),(36,1859686),(37,127557913190611),(38,89070240825409),(39,116011094409362),(40,16510501027),(41,563003284097703965),(42,12617801876),(47,436899746289295420),(50,40),(52,14295408668),(53,1711436584051908637),(60,114856107283605798574096449),(67,8375794704094791483457),(71,12685107228),(72,175930249584669),(73,563003285909807149),(74,274853822140283216529620975622),(77,13577938605836446998573),(82,140753059356871),(86,8707921651518684815463),(91,17249050750),(93,122610245099646),(99,17248010336),(107,10000424988),(108,16980090908),(109,139103053717532),(111,88520417607708),(116,1135011022428807197),(120,103367511432038939215151135),(150,1108014165824995506),(152,837726159902187561),(257,958536),(267,124258908258430),(285,1630311),(292,117112149655684),(346,13208400238713586081830),(411,108312969625746),(453,1711436583045398557),(472,1135009365041324077),(478,2023526),(480,1333122119449780262),(494,12101528030949210136584),(516,1657393389329055789),(524,1044959371652776038),(542,9298149886439818182740),(569,14564368480),(593,139103053717600),(625,1135024762163879977),(637,1441220606745387053),(639,1153060607123488864),(737,860263),(922,3449113),(933,3481969),(942,3449129),(982,3449161),(1001,3383639),(1159,170432221462547),(1258,3383607),(1262,3383655),(1264,1108009767845666994),(1265,3416445),(1282,9076798002144061595846),(1296,175926223011869),(1409,1333122667326545925),(1503,120960709206164),(1570,153937533730823),(1679,140753059381374),(1692,10330613570577740668948),(1736,2023550),(1749,162734633459748),(1768,1711436585864364092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2462740 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4b2005c2890015 0x1062016c02d006e 0x1a5c052804b00a2 0xef40158005016e) (w 0x82015c0490086 0xac00b402181ae 0xae1fc804e802f 0xac14e83370865)) (q (w 0x7c034802100aa 0x1a4011401f8502 0xc406f800e8043 0x84047801f005e) (w 0xa4219400f801a 0x36c14e86c70056 0x3c200fc0d900d2 0x2efc35789510c9e))) (q (q (w 0x1254101850f012a 0x102404d8dd10922 0xf42f58093003a 0x1cd43d6874b188a) (w 0x1e543cb87d313c6 0xb5427d87910f26 0x170c004801f033a 0x1a4000800d00ca)) (q (w 0xf7421e401d802e 0x17c3ca84910f5a 0xf6c02e819d064e 0xc40264021802e) (w 0xa7402a802b0016 0x256401082c50762 0x1a400f8065003a 0x400684030012)))) (q (q (q (w 0x22005c0051b22 0x76000800b00a6 0x4c200fc02112b1 0x24000829d05c6) (w 0x73c6d54021802e 0x7c00b80650042 0x100c51087950eba 0x194004800b05a6)) (q (w 0x7e00e8001001a 0x1444f0802d0005 0x1e5439a8d3912b2 0x11400a802f1442) (w 0x19400e801f0196 0x146c8800b05a6 0xe000800d0012 0x14410b803f010d))) (q (q (w 0x254450283f50176 0x11ac2308d910476 0x14006800308b2 0x400d80170002) (w 0x19400780248007 0x2e00b80030002 0xe407480ad0491 0xac00c8033004e)) (q (w 0x278c03c842f086a 0x1c00580910f26 0x42398d1f0d52 0xc00280c70bd6) (w 0x42003c0170012 0xf04318849d10e6 0xad41c5806b1606 0x278c3ae874b121e))))) (q (q (w 0x1e543cb89d513ba 0x2440f987910f26 0x1942e186790bd6 0x1c0228069035e) (w 0x5c004800105aa 0x128c14b803a800f 0x8ec00984e309fe 0x31c03284731a3e)) (w 0x5c0018005000e 0x10036 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h24 h27 h56 h64 h90 h92 h100 h124 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,Z974,Z2112,Z2798⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3923,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2299,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u12 Z550 12),Z4057,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u27 Z1564 27),Z2418,Z3324⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1876 37),Z2594,Z3589⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1054,Z2148,Z2843⟩,⟨⟨(R Z360 u24 24),Z3966,(R Z360 u24 24),(R Z360 u24 24)⟩,(R u27 Z1355 27),Z2341,(R u57 Z3116 57)⟩,⟨⟨(R Z625 u5 5),(R Z4077 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1629 u28 28) u64 64),Z2462,Z3386⟩,⟨⟨Z782,Z4167,Z782,Z782⟩,(R u37 Z1906 37),Z2646,Z3635⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z1112,Z2194,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z424 65),(R Z3986 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1497 u125 125),Z2366,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z675,Z4094,Z675,Z675⟩,Z1726,(R u57 Z2499 57),Z3446⟩,⟨(R u65 Z843 65),Z1958,(R u37 Z2710 37),Z3690⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3901,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u71 Z1165 71),(R u12 Z2230 12),(R u121 Z2942 121)⟩,⟨⟨(R u90 Z485 90),Z4006,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1532 90),Z2382,(R Z3258 u125 125)⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,Z1788,Z2564,Z3514⟩,⟨(R u90 Z899 90),(R u56 Z2031 56),Z2762,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z994 u28 28),Z2130,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z322 71),Z3927,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),(R u101 Z2313 101),(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u12 Z564 12),Z4063,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1569,Z2432,Z3331⟩,⟨⟨(R u12 Z759 12),Z4142,(R u12 Z759 12),(R u12 Z759 12)⟩,(R u37 (R Z1888 u5 5) 37),Z2616,Z3601⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1064,Z2158,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u27 Z1364 27) u28 28),Z2346,Z3158⟩,⟨⟨Z635,Z4082,Z635,Z635⟩,Z1659,Z2471,Z3395⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1910 37),Z2651,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,Z2207,(R u57 Z2921 57)⟩,⟨⟨Z436,(R Z3990 u84 84),Z436,Z436⟩,Z1503,Z2370,(R Z3210 u122 122)⟩,⟨⟨Z679,Z4102,Z679,Z679⟩,Z1730,(R u121 Z2519 121),Z3458⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101),Z3708⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3909 u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1172 71),(R u12 Z2238 12),(R u57 Z2951 57)⟩,⟨⟨(R u12 Z494 12),Z4010,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1536,Z2389,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z716 7),Z4120,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1817,Z2568,Z3525⟩,⟨(R Z913 u84 84),Z2064,(R u56 Z2767 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,Z2139,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z331 71),Z3935,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1319 90),Z2329,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4067 u96 96) u100 100),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1595,Z2444,Z3338⟩,⟨⟨(R u12 Z769 12),Z4148,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u101 Z1892 101),Z2623,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R Z2167 u122 122),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩,⟨⟨Z387,Z3974,Z387,Z387⟩,Z1447,Z2351,(R Z3181 u64 64)⟩,⟨⟨(R Z651 u69 69),Z4086,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2484,Z3432⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),(R u56 Z2659 56),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),Z2219,(R u57 Z2925 57)⟩,⟨⟨(R u12 Z451 12),(R Z3994 u84 84),(R u12 Z451 12),(R u12 Z451 12)⟩,Z1510,Z2374,(R Z3232 u64 64)⟩,⟨⟨Z688,(R Z4106 u100 100),Z688,Z688⟩,Z1755,(R u121 Z2532 121),Z3479⟩,⟨Z865,(R u101 (R u71 Z2000 71) 101),(R u101 Z2742 101),Z3715⟩⟩,⟨⟨⟨Z293,Z3914,Z293,Z293⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R u124 Z2255 124),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z500 12),Z4016,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1546,Z2404,(R u124 Z3302 124)⟩,⟨⟨(R u71 Z733 71),Z4128,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1839,Z2580,Z3531⟩,⟨(R u27 Z922 27),(R u57 Z2076 57),Z2771,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1049 u5 5),Z2143,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z335 7),(R Z3960 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 (R u90 Z1328 90) 92),Z2335,(R u57 Z3106 57)⟩,⟨⟨Z605,(R Z4071 u96 96),Z605,Z605⟩,(R (R Z1604 u91 91) u96 96),(R Z2458 u64 64),Z3380⟩,⟨⟨(R u12 Z775 12),Z4156,(R u12 Z775 12),(R u12 Z775 12)⟩,(R u101 Z1899 101),Z2642,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1102 u24 24),Z2181,(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z3980 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1472,Z2359,Z3198⟩,⟨⟨Z664,Z4090,Z664,Z664⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3437⟩,⟨(R u1 Z827 1),(R u101 Z1938 101),(R u124 Z2675 124),Z3665⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3897,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1149 7),Z2223,(R u57 Z2929 57)⟩,⟨⟨Z473,(R Z4002 u96 96),Z473,Z473⟩,Z1520,Z2378,(R Z3236 u64 64)⟩,⟨⟨Z699,(R Z4112 u100 100),Z699,Z699⟩,(R Z1761 u100 100),Z2559,Z3508⟩,⟨Z880,(R u56 Z2025 56),(R u56 Z2754 56),Z3721⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3919,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2281 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4053 u100 100),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,Z1557,Z2409,Z3319⟩,⟨⟨(R u71 Z742 71),Z4132,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1843,(R Z2589 u122 122),Z3575⟩,⟨Z956,(R u121 Z2100 121),Z2786,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,Z980,Z2117,Z2799⟩,⟨⟨(R u71 Z319 71),Z3924,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨⟨(R u12 Z551 12),Z4058,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u27 Z1565 27),Z2420,Z3325⟩,⟨⟨(R u71 Z751 71),Z4139,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1879 37),Z2599,Z3591⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z1056,Z2150,Z2847⟩,⟨⟨(R u71 Z362 71),Z3967,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u27 Z1358 27),Z2342,(R u57 Z3117 57)⟩,⟨⟨Z628,(R Z4078 u96 96),Z628,Z628⟩,(R (R Z1630 u24 24) u64 64),Z2463,Z3388⟩,⟨Z788,(R u37 Z1907 37),Z2647,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1118,Z2195,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z3987 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1498 u125 125),Z2367,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z676,Z4099,Z676,Z676⟩,Z1727,(R u57 Z2503 57),Z3449⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1962 7) 37),(R u37 Z2712 37),Z3691⟩⟩,⟨⟨⟨Z247,Z3902,Z247,Z247⟩,(R u71 Z1167 71),(R u12 Z2232 12),(R u121 Z2943 121)⟩,⟨⟨(R u90 Z486 90),Z4007,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u90 Z1533 90),Z2383,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1791,Z2565,Z3515⟩,⟨(R u90 Z907 90),Z2033,(R u56 Z2764 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z995 u24 24) u28 28),Z2135,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z327 71),Z3928,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u90 Z1315 90) 92),(R u101 Z2317 101),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4064,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R u27 Z1571 27),Z2434,Z3333⟩,⟨⟨(R u12 Z764 12),Z4145,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u101 Z1889 101),Z2618,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1067,Z2161,(R u56 Z2860 56)⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u27 Z1365 27) u28 28),Z2347,Z3168⟩,⟨⟨Z644,Z4083,Z644,Z644⟩,(R u37 (R u1 Z1666 1) 37),Z2480,Z3397⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1911 37),(R u56 Z2653 56),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,Z2211,(R u57 Z2922 57)⟩,⟨⟨Z440,(R Z3991 u84 84),Z440,Z440⟩,Z1504,Z2371,Z3211⟩,⟨⟨Z680,(R Z4103 u100 100),Z680,Z680⟩,Z1732,(R u121 Z2523 121),Z3463⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1988 71) 101),(R u101 Z2732 101),Z3710⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3910 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),(R u12 Z2241 12),(R u57 Z2952 57)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4011,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R u90 Z1543 90),Z2392,(R u124 Z3291 124)⟩,⟨⟨(R u7 Z720 7),Z4121,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1829,Z2570,Z3527⟩,⟨Z917,(R u57 Z2067 57),(R u56 Z2768 56),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,Z2140,(R u56 Z2808 56)⟩,⟨⟨(R u71 Z332 71),Z3936,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1320 90),Z2330,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4068 u96 96),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R Z1600 u91 91) u96 96),Z2450,Z3339⟩,⟨⟨(R u12 Z770 12),Z4151,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u101 Z1895 101),Z2626,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1095,(R Z2168 u122 122),(R u56 (R Z2882 u24 24) 56)⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1468,Z2353,(R Z3182 u64 64)⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,(R u101 (R u65 Z1692 65) 101),Z2485,Z3433⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R u56 Z2660 56),Z3660⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,(R u7 Z1145 7),Z2220,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z453 12),(R Z3997 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1514,Z2375,(R Z3233 u64 64)⟩,⟨⟨Z689,(R Z4107 u100 100),Z689,Z689⟩,Z1757,Z2537,Z3495⟩,⟨Z868,Z2011,(R u101 Z2745 101),Z3716⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3915 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R u124 Z2261 124),(R u57 Z3011 57)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z4050 u96 96),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,(R Z1550 u96 96),Z2406,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u71 Z736 71),Z4129,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1840,Z2583,Z3534⟩,⟨(R u27 Z926 27),(R u57 Z2083 57),Z2772,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1050,Z2144,(R u56 Z2815 56)⟩,⟨⟨(R u7 Z338 7),Z3961,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1331 90),Z2336,(R u57 Z3110 57)⟩,⟨⟨Z609,(R Z4072 u96 96),Z609,Z609⟩,Z1609,(R Z2459 u64 64),Z3382⟩,⟨⟨(R u12 Z776 12),Z4157,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u101 Z1901 101),Z2643,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1106,Z2188,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z418 65),(R Z3983 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1473,Z2361,Z3199⟩,⟨⟨Z665,Z4091,Z665,Z665⟩,Z1712,(R u57 Z2490 57),Z3439⟩,⟨(R u1 Z830 1),(R u101 Z1939 101),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3666⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3898,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u71 Z1158 71),Z2225,(R u121 Z2936 121)⟩,⟨⟨(R u90 Z476 90),Z4003,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1525 u26 26),Z2379,Z3246⟩,⟨⟨Z701,(R Z4113 u100 100),Z701,Z701⟩,Z1765,Z2560,Z3509⟩,⟨(R Z889 u26 26),(R u56 Z2028 56),(R u56 Z2755 56),Z3722⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2285 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4054,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u27 Z1558 27),Z2411,Z3321⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1844,(R Z2591 u122 122),Z3577⟩,⟨(R (R Z964 u84 84) u91 91),(R u121 Z2102 121),Z2788,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z991 u24 24) u28 28),Z2124,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z320 71),Z3925,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2307 101),(R u121 Z3037 121)⟩,⟨⟨(R u12 Z553 12),Z4059,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u27 Z1566 27),Z2427,Z3327⟩,⟨⟨Z754,Z4140,Z754,Z754⟩,(R u37 Z1880 37),Z2613,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1058,Z2152,Z2850⟩,⟨⟨(R u71 Z363 71),(R Z3968 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u27 Z1362 27) u28 28),Z2344,(R u57 Z3118 57)⟩,⟨⟨Z631,(R Z4079 u100 100),Z631,Z631⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),Z2464,Z3390⟩,⟨Z799,(R u37 Z1908 37),(R u56 Z2648 56),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,Z2198,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z428 65),(R Z3988 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1500,Z2368,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z677,Z4100,Z677,Z677⟩,Z1728,Z2511,Z3451⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37),Z3696⟩⟩,⟨⟨⟨Z261,Z3907,Z261,Z261⟩,(R u71 Z1169 71),Z2234,(R u121 Z2944 121)⟩,⟨⟨(R Z488 u76 76),Z4008,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1534,Z2385,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1813 u100 100),Z2566,Z3517⟩,⟨(R u90 Z908 90),(R (R Z2058 u100 100) u120 120),(R u56 Z2765 56),Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z996 u24 24) u28 28),Z2136,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z328 71),Z3929,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u90 Z1316 90) 92),(R u101 Z2320 101),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4065 u96 96),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u27 Z1572 27),Z2435,Z3335⟩,⟨⟨(R u12 Z765 12),Z4146,(R u12 Z765 12),(R u12 Z765 12)⟩,(R u101 Z1890 101),Z2619,Z3604⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1070 u69 69),(R Z2164 u122 122),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u27 Z1366 27) u28 28),Z2348,(R Z3179 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4084,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3401⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1912 37),(R u56 Z2654 56),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,Z2217,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z441 12),(R Z3992 u84 84),(R u12 Z441 12),(R u12 Z441 12)⟩,Z1508,Z2372,Z3225⟩,⟨⟨Z683,(R Z4104 u100 100),Z683,Z683⟩,Z1734,(R u121 Z2525 121),Z3469⟩,⟨Z859,(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101),Z3712⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,(R u71 Z1175 71),Z2250,(R u57 Z2954 57)⟩,⟨⟨(R u12 Z497 12),Z4012,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u90 Z1544 90),Z2398,Z3293⟩,⟨⟨(R u7 Z723 7),Z4122,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1830,Z2577,Z3528⟩,⟨(R u27 Z919 27),(R u57 Z2070 57),(R u56 Z2769 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z2141,(R u56 Z2810 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3937,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R u90 Z1325 90) 92),Z2332,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z599,(R Z4069 u96 96),Z599,Z599⟩,(R (R Z1601 u91 91) u96 96),(R Z2456 u64 64),Z3341⟩,⟨⟨(R u12 Z771 12),Z4152,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u101 Z1896 101),Z2632,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1098 u24 24),(R Z2169 u122 122),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1469,Z2356,Z3183⟩,⟨⟨Z653,Z4088,Z653,Z653⟩,(R u101 (R u65 Z1698 65) 101),Z2486,Z3434⟩,⟨(R u1 Z819 1),(R u101 Z1936 101),Z2663,Z3661⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3885,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u7 Z1146 7),Z2221,(R u57 Z2927 57)⟩,⟨⟨(R u12 Z455 12),(R Z3998 u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,Z1515,Z2376,(R Z3234 u64 64)⟩,⟨⟨Z691,(R Z4108 u100 100),Z691,Z691⟩,Z1758,Z2541,Z3503⟩,⟨Z876,Z2022,(R Z2748 u125 125),Z3718⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3916 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1235,(R (R Z2271 u76 76) u100 100),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z512 27),Z4051,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1553,Z2407,Z3317⟩,⟨⟨(R u71 Z739 71),Z4130,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1841,Z2586,Z3572⟩,⟨(R u27 Z935 27),(R u121 Z2093 121),Z2773,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2145,Z2821⟩,⟨⟨(R u7 Z341 7),Z3964,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u90 Z1339 90) u122 122),Z2339,(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),(R Z4073 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1627 u24 24) u28 28),(R Z2460 u64 64),Z3384⟩,⟨⟨(R u12 Z777 12),Z4160,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u101 (R Z1904 u69 69) 101),Z2644,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,Z2191,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z3984 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1495 u125 125),Z2362,Z3200⟩,⟨⟨Z670,Z4092,Z670,Z670⟩,Z1723,(R u57 Z2493 57),Z3443⟩,⟨Z833,(R u101 Z1940 101),Z2700,Z3670⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3899 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u71 Z1161 71),(R u12 Z2227 12),(R u121 Z2937 121)⟩,⟨⟨(R u90 Z483 90),Z4004,(R u90 Z483 90),(R u90 Z483 90)⟩,(R Z1526 u26 26),Z2380,Z3247⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,Z1773,Z2562,Z3510⟩,⟨(R u90 Z895 90),Z2029,(R u56 Z2757 56),Z3724⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3921,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u12 Z547 12),Z4055,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u27 Z1559 27),Z2414,Z3322⟩,⟨⟨(R u71 Z746 71),Z4134,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 Z1873 37),(R Z2592 u122 122),Z3578⟩,⟨(R (R Z968 u84 84) u91 91),(R u121 Z2106 121),Z2796,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z992 u24 24) u28 28),Z2126,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1279 121),(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z557 12),Z4060,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1568,Z2430,Z3328⟩,⟨⟨Z758,Z4141,Z758,Z758⟩,(R u37 Z1885 37),Z2615,Z3599⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,Z2154,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u27 Z1363 27) u28 28),Z2345,(R u57 Z3123 57)⟩,⟨⟨Z632,(R Z4080 u100 100),Z632,Z632⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),Z2465,Z3393⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 Z1909 37),Z2650,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,Z2201,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z431 65),(R Z3989 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1502,Z2369,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z678,Z4101,Z678,Z678⟩,Z1729,(R u121 Z2516 121),Z3452⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1973 7) 37),(R u37 Z2719 37),Z3707⟩⟩,⟨⟨⟨Z264,Z3908,Z264,Z264⟩,(R u71 Z1171 71),(R u12 Z2236 12),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,Z1535,Z2388,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1814 u100 100),Z2567,Z3524⟩,⟨(R u90 Z910 90),(R (R Z2060 u100 100) u120 120),(R u56 Z2766 56),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,Z2138,Z2806⟩,⟨⟨(R u71 Z330 71),Z3930,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1317 90) 92),(R Z2325 u125 125),(R u124 Z3095 124)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4066 u96 96),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1594,Z2437,Z3337⟩,⟨⟨Z768,Z4147,Z768,Z768⟩,(R u101 Z1891 101),Z2621,Z3613⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,(R Z1072 u69 69),(R Z2166 u122 122),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z386,Z3973,Z386,Z386⟩,(R u27 Z1367 27),Z2349,(R Z3180 u64 64)⟩,⟨⟨(R Z649 u69 69),Z4085,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2483,Z3408⟩,⟨Z811,(R u37 Z1913 37),Z2657,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,Z2218,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z444 12),(R Z3993 u84 84),(R u12 Z444 12),(R u12 Z444 12)⟩,Z1509,Z2373,Z3231⟩,⟨⟨Z685,(R Z4105 u100 100),Z685,Z685⟩,Z1735,(R u121 Z2529 121),Z3477⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),(R u101 Z2738 101),Z3713⟩⟩,⟨⟨⟨Z290,Z3913,Z290,Z290⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u124 Z2252 124),Z2999⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4015,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u90 Z1545 90),Z2401,(R u124 Z3296 124)⟩,⟨⟨Z728,Z4123,Z728,Z728⟩,Z1831,Z2579,Z3530⟩,⟨Z921,(R u57 Z2074 57),Z2770,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u5 5),Z2142,(R u56 Z2811 56)⟩,⟨⟨Z334,Z3938,Z334,Z334⟩,(R u92 (R u90 Z1326 90) 92),Z2333,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z602,(R Z4070 u96 96),Z602,Z602⟩,(R (R Z1602 u91 91) u96 96),Z2457,Z3372⟩,⟨⟨Z774,Z4153,Z774,Z774⟩,(R u101 Z1898 101),Z2641,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1100 u24 24),Z2170,(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩,⟨⟨Z410,Z3979,Z410,Z410⟩,Z1470,Z2358,(R Z3184 u64 64)⟩,⟨⟨Z663,Z4089,Z663,Z663⟩,(R u101 (R u65 Z1703 65) 101),Z2487,Z3436⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R u56 Z2666 56),Z3663⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3886,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u7 Z1148 7),Z2222,(R u57 Z2928 57)⟩,⟨⟨(R u90 Z472 90),Z4001,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1516,Z2377,(R Z3235 u64 64)⟩,⟨⟨Z696,(R Z4109 u100 100),Z696,Z696⟩,(R Z1760 u100 100),Z2551,Z3505⟩,⟨Z877,(R u56 Z2023 56),Z2753,Z3719⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3918,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4052,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u27 Z1554 27),Z2408,Z3318⟩,⟨⟨(R u71 Z740 71),Z4131,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1842,(R Z2588 u122 122),Z3574⟩,⟨Z940,(R u121 Z2096 121),Z2784,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1053,Z2147,Z2832⟩,⟨⟨(R u7 Z343 7),(R Z3965 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u27 Z1352 27),Z2340,(R u57 Z3112 57)⟩,⟨⟨(R Z623 u5 5),(R Z4074 u96 96),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z2461 u64 64),Z3385⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,Z1905,Z2645,Z3632⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,Z1109,Z2193,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z422 65),(R Z3985 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1496 u125 125),Z2365,Z3204⟩,⟨⟨Z674,Z4093,Z674,Z674⟩,Z1724,(R u57 Z2497 57),Z3445⟩,⟨(R u65 Z840 65),(R u101 Z1941 101),(R u37 Z2703 37),Z3689⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z3900 u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u71 Z1163 71),Z2228,(R u121 Z2938 121)⟩,⟨⟨Z484,(R Z4005 u100 100),Z484,Z484⟩,(R u90 Z1531 90),Z2381,Z3257⟩,⟨⟨Z703,Z4115,Z703,Z703⟩,Z1787,Z2563,Z3512⟩,⟨Z897,(R u56 Z2030 56),Z2758,Z3739⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3922,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1254 57),(R u37 Z2296 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u12 Z548 12),Z4056,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u27 Z1560 27),Z2415,Z3323⟩,⟨⟨(R u71 Z748 71),Z4135,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1875 37),(R Z2593 u122 122),Z3579⟩,⟨Z973,(R u121 Z2109 121),Z2797,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
