import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2462741 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449615) (lf 155653) (lf 155653)) (lf 8707709976289488486564) (lf 139103322218701) (lf 3326223)) (node (lf 927837191354318982) (lf 103916399599773) (lf 107598678076773038304280612) (lf 3293515)) (node (lf 50031738707987) (lf 1679437) (lf 69826438324271) (lf 3383707)) (node (lf 11476967587) (lf 990910679573102740) (lf 2072701) (lf 548904))) (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 483379) (lf 69825498701911) (lf 3391773)) (node (lf 82814444134824463330082835) (lf 175926223011872) (lf 1612349146718060582) (lf 3539287)) (node (lf 121506572230805) (lf 1695823) (lf 811091) (lf 1597447)) (node (lf 15369347237) (lf 14564384981) (lf 1139548160517701820) (lf 116559775957036))) (node (node (lf 581639) (lf 103366039732372) (lf 1843297) (lf 3326251)) (node (lf 117108525670547) (lf 15369609413) (lf 15772442795) (lf 3506533)) (node (lf 12819112095) (lf 1728595) (lf 8389566549) (lf 10469212184)) (node (lf 1333088032240467976) (lf 14967070875) (lf 9408965512754617893054) (lf 139650460008506))) (node (node (lf 86321394720901) (lf 1548349) (lf 9445746397716005126304) (lf 3375425)) (node (lf 117658348609670) (lf 972891882010476680) (lf 130307900350637) (lf 3359091)) (node (lf 53330676293661) (lf 102762974726248130400632900) (lf 8389615707) (lf 94568469331996)) (node (lf 129205167038635) (lf 68725987057693) (lf 3449251) (lf 14362001475)))) (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 121510330736797) (lf 3490067)) (node (lf 5435957257) (lf 16980091053) (lf 107598678076773038304034852) (lf 3244369)) (node (lf 102814874558611) (lf 6241755205) (lf 202317522370664) (lf 3539327)) (node (lf 1351717) (lf 9076798002144061571270) (lf 14020088513050675216444) (lf 14227767336))) (node (node (lf 4630814725) (lf 1532083) (lf 105784551419033653416149022) (lf 3326241)) (node (lf 14161191059) (lf 680003) (lf 860201) (lf 3277151)) (node (lf 6936696433977169445004) (lf 909391) (lf 2056439) (lf 1105999)) (node (lf 2751782947) (lf 1777879) (lf 1720444884832075870) (lf 138550008840236))) (node (node (lf 1630343) (lf 20804157462) (lf 53332555735073) (lf 3408183)) (node (lf 14295474325) (lf 125908377247941) (lf 8389501035) (lf 3424615)) (node (lf 14966579355) (lf 6107586579) (lf 17114783959) (lf 524312)) (node (lf 1333122667058069512) (lf 1810525) (lf 17249050849) (lf 1695808))) (node (node (lf 112711552966797) (lf 33539064438813) (lf 827491) (lf 3506497)) (node (lf 18143619768329) (lf 1044953874766004360) (lf 130307497500845) (lf 3252619)) (node (lf 53330676293649) (lf 102762974726246480931749908) (lf 8523833403) (lf 13087506460)) (node (lf 1417261) (lf 68725718491165) (lf 3383707) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 8265136760400524181660) (lf 3424537)) (node (lf 10805715081) (lf 140200551866543) (lf 1062977070778040516) (lf 3424597)) (node (lf 981871590655615122) (lf 14832771277) (lf 202317388120144) (lf 10470088732)) (node (lf 55528357437477) (lf 9076798002144061472918) (lf 141304224768237) (lf 16912449576))) (node (node (lf 11074117765) (lf 12550824083) (lf 140202833862875) (lf 3408169)) (node (lf 1220629) (lf 1728707) (lf 7449960491) (lf 3440993)) (node (lf 8117414157133615890572) (lf 1958095) (lf 2056419) (lf 14362402902)) (node (lf 3154436131) (lf 1843417) (lf 141304358985951) (lf 13087752250))) (node (node (lf 9739988966106397196292) (lf 11584825526706189451290) (lf 12986944727638820388896) (lf 3522871)) (node (lf 17044108140563) (lf 12027664488512300269574) (lf 7315693645) (lf 3457387)) (node (lf 1318945) (lf 14698602707) (lf 17248887001) (lf 1695768)) (node (lf 32438613270563) (lf 68725718605909) (lf 3195139) (lf 15301640256))) (node (node (lf 1302673) (lf 68723839311917) (lf 811043) (lf 3227973)) (node (lf 10330573015638421454868) (lf 1794253) (lf 1957999) (lf 3375485)) (node (lf 123705863938193) (lf 117112149942421) (lf 16980599003) (lf 117658213859356)) (node (lf 11068532865973856010252) (lf 139103322218715) (lf 3326217) (lf 17046683715)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 9298167940976408625308) (lf 3195163)) (node (lf 14027202705) (lf 175926223011872) (lf 1062977070777794724) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 13758931085) (lf 958515) (lf 11543830572)) (node (lf 11611185315) (lf 48934106603545) (lf 139104127525053) (lf 11543273516))) (node (node (lf 1105927) (lf 12013838485) (lf 140202699579551) (lf 3522857)) (node (lf 46731190542357) (lf 55531042021381) (lf 16846266603) (lf 3375461)) (node (lf 6375596059) (lf 12396644407632502292496) (lf 1859763) (lf 16912449543)) (node (lf 22542605918217) (lf 14967087323) (lf 9445881521099734106302) (lf 117660227125306))) (node (node (lf 24740957921293) (lf 9224227824150620029098) (lf 141302345474257) (lf 3195197)) (node (lf 5838659603) (lf 15638143175) (lf 68726792429645) (lf 3441009)) (node (lf 53330676293663) (lf 1744981) (lf 140753999036632) (lf 15301640216)) (node (lf 96218878664867) (lf 68725987057749) (lf 3293443) (lf 1597519))) (node (node (lf 1433735) (lf 11658900736126696652828) (lf 1053967672365564066) (lf 3162443)) (node (lf 1269787) (lf 1794243) (lf 1040495) (lf 3473789)) (node (lf 123156108116112) (lf 990910679573217476) (lf 17114816699) (lf 139648446742556)) (node (lf 130303739125901) (lf 139103053766813) (lf 3211535) (lf 14362992726))))) (node (node (node (node (node (lf 286739) (lf 16913129596) (lf 286739) (lf 286739)) (lf 8707709976289488486540) (lf 123709890863261) (lf 3457297)) (node (lf 1187857) (lf 139100906021037) (lf 107598382910851810972958756) (lf 3342667)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 131407344681134) (lf 3408255)) (node (lf 15235063971) (lf 1761367) (lf 68727731888189) (lf 1597480))) (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 417827) (lf 53332690001951) (lf 3522845)) (node (lf 10134659219) (lf 1597507) (lf 1908841) (lf 3277149)) (node (lf 88521223348365) (lf 663631) (lf 811059) (lf 1105987)) (node (lf 15369281669) (lf 14564384981) (lf 1153060608667254972) (lf 117659287601196))) (node (node (lf 1122439) (lf 3422871575) (lf 53332690051153) (lf 3375405)) (node (lf 14295408787) (lf 15369674949) (lf 9224444023324234498218) (lf 3539301)) (node (lf 14966595743) (lf 5839167571) (lf 7852564565) (lf 327704)) (node (lf 1333122667058085924) (lf 14698569883) (lf 17249067261) (lf 548928))) (node (node (lf 95118293082253) (lf 35738222026797) (lf 9445746397715736690848) (lf 3408193)) (node (lf 18143619768341) (lf 1044949476048404616) (lf 139104127639725) (lf 3391859)) (node (lf 35736342700049) (lf 102762089264516544363790356) (lf 8389615675) (lf 102265050841116)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 3482023) (lf 14362894422)))) (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 139103053717661) (lf 3211543)) (node (lf 10035389081661512712200) (lf 16980091037) (lf 130307766132963) (lf 3342673)) (node (lf 120407060603027) (lf 7315497029) (lf 1657385143260479568) (lf 196615)) (node (lf 24741763391523) (lf 8191327264458147414166) (lf 14020088513050138345532) (lf 14362001448))) (node (node (lf 9463472261) (lf 1466531) (lf 105785658228184424664121374) (lf 3309861)) (node (lf 10403111059) (lf 811075) (lf 7047258153) (lf 3318163)) (node (lf 8117414157133615939732) (lf 1712335) (lf 2023651) (lf 1695879)) (node (lf 3154452519) (lf 15101272277) (lf 210015244730478) (lf 139649520484396))) (node (node (lf 1122313) (lf 170427658059798) (lf 12986944728738600517712) (lf 3424567)) (node (lf 14295408773) (lf 125908377182341) (lf 68726792478821) (lf 3457383)) (node (lf 12819095703) (lf 14430150867) (lf 2105591) (lf 548888)) (node (lf 1400875) (lf 53332555817045) (lf 141304291885280) (lf 14227767360))) (node (node (lf 918828891648401540) (lf 68723570860077) (lf 7181475939) (lf 3522881)) (node (lf 48929945346057) (lf 12175328519692063703106) (lf 139104127393965) (lf 3449251)) (node (lf 87046200935750735069642768) (lf 102762974726248130400518164) (lf 8255266875) (lf 10469629980)) (node (lf 59926403964965) (lf 105180088500219139439820828) (lf 3178761) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 9298167940976811344028) (lf 3473689)) (node (lf 14026940553) (lf 140200551866527) (lf 1062977070778040484) (lf 3473749)) (node (lf 981886983952621714) (lf 15906513101) (lf 1007733) (lf 327687)) (node (lf 55528088969221) (lf 9076798001593970114710) (lf 141304224768221) (lf 17046683688))) (node (node (lf 13221601413) (lf 1466533) (lf 140202833862871) (lf 3424553)) (node (lf 15944596496403) (lf 1859779) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 2214846487) (lf 1712209) (lf 2056403) (lf 15033171975)) (node (lf 319523) (lf 6376104027) (lf 141304358756543) (lf 12482895930))) (node (node (lf 9740061023700435124228) (lf 11585104750433446281258) (lf 141302345490653) (lf 3359035)) (node (lf 1677910035) (lf 963883583311200390) (lf 7315693613) (lf 3285391)) (node (lf 18144022470681) (lf 14430134419) (lf 2105577) (lf 14227767320)) (node (lf 58827831877675) (lf 51133398294557) (lf 3227907) (lf 16912449600))) (node (node (lf 1433745) (lf 68723839311901) (lf 15772459235) (lf 3211591)) (node (lf 10330573011789929414664) (lf 1925325) (lf 909419) (lf 3391869)) (node (lf 88521290514576) (lf 121510599237829) (lf 16980598971) (lf 123155772080156)) (node (lf 97318390292621) (lf 123709890977949) (lf 3178765) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 1826911) (lf 3244315)) (node (lf 1204243) (lf 21475369020) (lf 1612349146718289990) (lf 3408215)) (node (lf 85837127663781805736230924) (lf 15906611405) (lf 1007715) (lf 12483354682)) (node (lf 125905692565667) (lf 53332287348761) (lf 1153060609606910172) (lf 13087637548))) (node (node (lf 73735) (lf 1548453) (lf 8265145767599913156766) (lf 3162411)) (node (lf 46730922074117) (lf 11953868503918561476612) (lf 15906726059) (lf 3391845)) (node (lf 6375596055) (lf 15101206733) (lf 1728691) (lf 16912539772)) (node (lf 57727112241189) (lf 14832853203) (lf 9445881521099733975230) (lf 123157785346106))) (node (node (lf 24740957888517) (lf 9224227824150620029082) (lf 9445746397716005191888) (lf 3244349)) (node (lf 5838725143) (lf 15638077637) (lf 68726792429613) (lf 3457393)) (node (lf 18143888220177) (lf 51132995625029) (lf 2056315) (lf 16912449560)) (node (lf 102816082665643) (lf 53332555767837) (lf 3326211) (lf 1695939))) (node (node (lf 1433759) (lf 12685107373) (lf 1876069) (lf 3195211)) (node (lf 32437673631771) (lf 1925315) (lf 909359) (lf 3506557)) (node (lf 1335331) (lf 990910679573217428) (lf 16846250171) (lf 11543085096)) (node (lf 130304007577765) (lf 123709890928845) (lf 3244303) (lf 15033172047))))) (node (node (node (node (node (lf 548883) (lf 17046683727) (lf 548883) (lf 548883)) (lf 8707709974640019669132) (lf 139103322218653) (lf 3358995)) (node (lf 1140957193) (lf 139100906021021) (lf 107598678058756990325784612) (lf 3178833)) (node (lf 10404369013426501148690) (lf 6241787981) (lf 7449976913) (lf 3441023)) (node (lf 15235113123) (lf 12617996333166656897046) (lf 14020088513050675347548) (lf 647208))) (node (node (node (lf 2483134469) (lf 139654889193596) (lf 2483134469) (lf 2483134469)) (lf 417811) (lf 69825498701855) (lf 3178785)) (node (lf 10403094675) (lf 565315) (lf 860261) (lf 3162463)) (node (lf 121506840682645) (lf 647239) (lf 679987) (lf 1597575)) (node (lf 1026915284114751620) (lf 15101272279) (lf 2089087) (lf 123156845821996))) (node (node (lf 1237127) (lf 170427658059798) (lf 53332689952801) (lf 3391789)) (node (lf 10537312389) (lf 14295801989) (lf 1941613) (lf 3359079)) (node (lf 10671579287) (lf 6107603027) (lf 2089207) (lf 11543085080)) (node (lf 10920940888539839889416) (lf 16846119067) (lf 141304359002337) (lf 1597504))) (node (node (lf 95118293049477) (lf 35738222026781) (lf 9445746396616225063072) (lf 3440961)) (node (lf 13745439023113) (lf 1044953874094915720) (lf 139104127590605) (lf 3424627)) (node (lf 53328528744465) (lf 102762974726248130400632852) (lf 8523833451) (lf 10469507100)) (node (lf 1053944578930204834) (lf 51132995575837) (lf 3514795) (lf 15033172035)))) (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 139103053652125) (lf 3375385)) (node (lf 10805715085) (lf 139100905906333) (lf 130307766132933) (lf 3375445)) (node (lf 120409073885339) (lf 5167947789) (lf 202317522370640) (lf 1105944)) (node (lf 55528088969251) (lf 9076798002144061571222) (lf 114852565098911132447113276) (lf 15033172008))) (node (node (lf 10000343173) (lf 1466515) (lf 105785658223678075989245982) (lf 3326245)) (node (lf 14161240211) (lf 1614019) (lf 1908965) (lf 3375457)) (node (lf 8117414157133615939724) (lf 1695943) (lf 2023635) (lf 14228185172)) (node (lf 3154452519) (lf 15101272277) (lf 210015244730462) (lf 12482773050))) (node (node (lf 22541666164741) (lf 20804059158) (lf 12986944728738600517664) (lf 3473719)) (node (lf 954848892909928580) (lf 8412670172895966150788) (lf 59930565189677) (lf 3506535)) (node (lf 14966579351) (lf 14698586323) (lf 2023657) (lf 1597464)) (node (lf 32438747504683) (lf 68725987057755) (lf 3162371) (lf 14362001472))) (node (node (lf 9961593105864873607174) (lf 68723570860061) (lf 6778806307) (lf 3547567)) (node (lf 18143619751945) (lf 1695949) (lf 1135037413930598604) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 121510330785989) (lf 17114833147) (lf 13892812828)) (node (lf 11068532865973856059428) (lf 105181121531399715726917660) (lf 3211529) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 9298167940976811278492) (lf 3490073)) (node (lf 11879587985) (lf 105015844126878) (lf 1044961022799544484) (lf 3490133)) (node (lf 1286173) (lf 14832738501) (lf 958563) (lf 1105960)) (node (lf 10773096719422698307588) (lf 1777753) (lf 139105067180253) (lf 102266124582956))) (node (node (lf 13221666949) (lf 1466517) (lf 140202833862815) (lf 3457321)) (node (lf 46730922074131) (lf 1613893) (lf 16040960235) (lf 3514795)) (node (lf 6375612447) (lf 6510223437) (lf 2056371) (lf 15033491552)) (node (lf 385063) (lf 6376087579) (lf 140204310257855) (lf 13893058618))) (node (node (lf 79174032212100) (lf 11585104750433446281242) (lf 123710025212065) (lf 3391803)) (node (lf 2080579607) (lf 15637995717) (lf 8389501005) (lf 3375473)) (node (lf 35736342749209) (lf 14698569875) (lf 2105561) (lf 14362001432)) (node (lf 10994736874783114616866) (lf 68725718605853) (lf 3252619) (lf 17046683712))) (node (node (lf 1695889) (lf 68723570745373) (lf 15369789603) (lf 3227975)) (node (lf 10330573015638421454856) (lf 1794255) (lf 8523735147) (lf 3416479)) (node (lf 123156108132508) (lf 121510599237781) (lf 17114816747) (lf 125354795368476)) (node (lf 95119232770189) (lf 139103053766869) (lf 3326221) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 138553498501216) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879694480) (lf 53332690034775) (lf 3277083)) (node (lf 1812111379) (lf 175926223011872) (lf 1612349146718289958) (lf 3424599)) (node (lf 88521223397525) (lf 14832738445) (lf 1007699) (lf 524295)) (node (lf 15369281699) (lf 53332287332377) (lf 1153060609606910140) (lf 11543371820))) (node (node (lf 188423) (lf 1548437) (lf 9371954918371161129118) (lf 3195179)) (node (lf 46731190509573) (lf 11953940561512599404548) (lf 16040943843) (lf 3424613)) (node (lf 10805829787) (lf 15101206673) (lf 1126035161941164210) (lf 17046683655)) (node (lf 57727112241161) (lf 16846135515) (lf 9445881521099197104318) (lf 125356808634426))) (node (node (lf 9887797112474236461060) (lf 9224218816401005428890) (lf 8302034753247350751392) (lf 3277117)) (node (lf 84023517438318590189256710) (lf 15638143185) (lf 59930162339885) (lf 3482023)) (node (lf 35736342732825) (lf 51132995510293) (lf 8523849851) (lf 17046683672)) (node (lf 102815948431523) (lf 68725987057741) (lf 3350935) (lf 14227767363))) (node (node (lf 1695903) (lf 12685107357) (lf 59930162274341) (lf 3244363)) (node (lf 32437539397651) (lf 1925339) (lf 8523735087) (lf 3539325)) (node (lf 3422855203) (lf 972894631594852500) (lf 16846119099) (lf 12482723880)) (node (lf 130303739076749) (lf 139103322218709) (lf 3260687) (lf 15034081376))))) (node (node (node (node (node (lf 548899) (lf 17047347326) (lf 548899) (lf 548899)) (lf 8707709976289488437388) (lf 139103053717709) (lf 3424531)) (node (lf 5435957261) (lf 12684992669) (lf 107598678076771388835266596) (lf 3211601)) (node (lf 87421711769747) (lf 5436448781) (lf 1657385143260479568) (lf 3473791)) (node (lf 8338730055520019054755) (lf 12617969311018801217558) (lf 14020088513050675347516) (lf 1695784))) (node (node (lf 4630618117) (lf 3959840803) (lf 69825364418591) (lf 3244321)) (node (lf 12013707411) (lf 581699) (lf 7047258153) (lf 3211615)) (node (lf 121506572181645) (lf 778319) (lf 13651140117477859147826) (lf 1695751)) (node (lf 1368103) (lf 15101272279) (lf 69827243663455) (lf 125355869110316))) (node (node (lf 1368199) (lf 20804157478) (lf 53332555800657) (lf 3359031)) (node (lf 117108525670533) (lf 15369543813) (lf 7315742821) (lf 3408231)) (node (lf 12819095707) (lf 5704933395) (lf 2023639) (lf 12482723864)) (node (lf 1333122667058085896) (lf 9224371956933029675162) (lf 17249067233) (lf 647232))) (node (node (lf 112710479093893) (lf 68723839311931) (lf 1859683) (lf 3473729)) (node (lf 48929945346069) (lf 1044953874766020744) (lf 139104127590573) (lf 3539315)) (node (lf 53330676293657) (lf 102762974708232082422267924) (lf 8523833435) (lf 10469531676)) (node (lf 1053944579064422562) (lf 68725718556701) (lf 3547567) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 9298167940976811344076) (lf 3408153)) (node (lf 11879456909) (lf 1135011022429847708) (lf 130307497435301) (lf 3391829)) (node (lf 120409073868947) (lf 14027432133) (lf 202317522337872) (lf 10469212167)) (node (lf 24741763391493) (lf 9076770979996205891734) (lf 14020088509751603462204) (lf 15301640232))) (node (node (lf 11074084997) (lf 12550824099) (lf 123710025195735) (lf 3375401)) (node (lf 7748434236364146507923) (lf 1630403) (lf 7315742763) (lf 3408225)) (node (lf 8117414155484147122316) (lf 1827023) (lf 2023603) (lf 14362001415)) (node (lf 335911) (lf 1777877) (lf 210015244632158) (lf 12482797626))) (node (node (lf 22541666230281) (lf 1531963) (lf 12986944728738332016672) (lf 3506487)) (node (lf 1237015) (lf 1630279) (lf 8389501029) (lf 3539303)) (node (lf 14966841503) (lf 14295916691) (lf 2023641) (lf 647192)) (node (lf 58827026571307) (lf 53332555816989) (lf 3187075) (lf 15033172032))) (node (node (lf 1187975) (lf 35738221912093) (lf 876643) (lf 3178821)) (node (lf 10330320810210796666888) (lf 1679555) (lf 1067481769849749676) (lf 3219847)) (node (lf 123705863954589) (lf 121510330785941) (lf 16980599019) (lf 116558702215196)) (node (lf 11068532865973856059404) (lf 123709890978005) (lf 3227913) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 9298154428528259072156) (lf 3522841)) (node (lf 14027071633) (lf 139650795946142) (lf 1062975421309026468) (lf 3539285)) (node (lf 51129505521677) (lf 15906480325) (lf 958547) (lf 11543085063)) (node (lf 10773348923200854310916) (lf 53332287348821) (lf 141304224653533) (lf 11543248940))) (node (node (lf 13221798021) (lf 12685041813) (lf 140202699612375) (lf 3506473)) (node (lf 15944596496389) (lf 55531042086981) (lf 15906726115) (lf 3539297)) (node (lf 2080595991) (lf 6510223377) (lf 1859795) (lf 15301927012)) (node (lf 11678310534) (lf 8255135771) (lf 9445881521099734106334) (lf 116560715481146))) (node (node (lf 1155085) (lf 11585104749883086422042) (lf 141302345490593) (lf 3522875)) (node (lf 5838675991) (lf 15638077639) (lf 8389500973) (lf 3408241)) (node (lf 53328528793625) (lf 8043744303020015894674) (lf 1908953) (lf 15033171992)) (node (lf 10994736881380318601250) (lf 53332555767885) (lf 3285391) (lf 1695811))) (node (node (lf 1302663) (lf 11658900734477227884572) (lf 15772442787) (lf 3342663)) (node (lf 10330573015638421438472) (lf 1925327) (lf 7449960495) (lf 3441021)) (node (lf 123156108132496) (lf 121510330671253) (lf 17114816731) (lf 138548935098396)) (node (lf 130303739125925) (lf 121510733455517) (lf 3162383) (lf 14362001487)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 69825498701915) (lf 3326235)) (node (lf 1812127763) (lf 21475368992) (lf 1612345847780524070) (lf 3490135)) (node (lf 86322065875085) (lf 15906480269) (lf 1007667) (lf 1105984)) (node (lf 11611185285) (lf 123709622509781) (lf 1153060609606779068) (lf 13892943916))) (node (node (lf 319495) (lf 1351829) (lf 9371950412022486253726) (lf 3309867)) (node (lf 10537312403) (lf 14295867589) (lf 16040943787) (lf 3457381)) (node (lf 10805829783) (lf 1008921229322190992) (lf 8389566565) (lf 17046757502)) (node (lf 57727112224777) (lf 14832853147) (lf 9445881518900173848766) (lf 138550948364346))) (node (node (lf 9887797121270329483268) (lf 9224227823600260169882) (lf 9445746397716005191840) (lf 3350935)) (node (lf 86871553228934) (lf 1044953874766020804) (lf 139104127639781) (lf 3539313)) (node (lf 53328528777241) (lf 64327672045589) (lf 8389615723) (lf 10469310492)) (node (lf 129204227498147) (lf 53332555702301) (lf 3416479) (lf 14228676692))) (node (node (lf 1695919) (lf 16980091067) (lf 107598678076773038304280644) (lf 3260747)) (node (lf 50031738724379) (lf 1053962173398220994) (lf 8523735147) (lf 3359103)) (node (lf 2886000675) (lf 990909030104334484) (lf 9372081034554964132026) (lf 524328)) (node (lf 6936768500368374268044) (lf 123709890928797) (lf 3293455) (lf 15302516836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1132413c2c306f1 0x1142414c3cf083a 0x9221efc33507be 0x36c21183850a4a) (w 0x6d427d849c81b7 0xfe420682fe9057 0xd8c28b836a905b 0x35c1cd838686c7)) (q (w 0x20be291824686d7 0x202418c1af093a 0x922419c17102de 0xbf420b48358c8e) (w 0x20de1fe859a882f 0xbac2e986e90cf9 0x100417f48398012 0x1bd4347483b87e2))) (q (q (w 0x20fe0678248907b 0x21061fa840705fd 0x1afa335c5e70cd5 0x17542e948438dba) (w 0x17e22eac0090ba7 0x2403685d10dde 0x16c07e80fb108b 0x1992423c11b0232)) (q (w 0x60c23c48498dd6 0x213638086469097 0xa64123884f8cc2 0x1c043624851835e) (w 0x120424e86b910a7 0x21562348191035e 0x198c379c6f50de5 0x216614e858910af)))) (q (q (q (w 0xa7242dc6f50cc5 0x59c42c485d90ae 0x80c0c081e690b3 0x179434a41e7840e) (w 0x17960b3829c8407 0x180234ac3e10899 0x19dc300c06d0bba 0x1274291824a8cef)) (q (w 0x2186064824090bf 0x14c2fb86ed0bd5 0x1b84293486380da 0x219e1f3858890cb) (w 0x162437087010de1 0x1bd430746e18a4e 0x21ae1a5838890d3 0xa7a436c7010cc1))) (q (q (w 0x6bc24e486f82ce 0x1314199850a90e3 0x21d628a887090e7 0x124243bc34d0a79) (w 0x1bac34e48798592 0x21e417f487b8e0a 0x1bac32548798b22 0xe3243ec7050c97)) (q (w 0x15c443c487f8696 0xa8243cc5310ade 0x1084226488182ba 0x221627c85089107) (w 0x221e0a280ab01bd 0x1c12444c5730a79 0x1bfa445c6c90dd6 0x179c328488d8e02))))) (q (q (q (q (w 0x1b2637586c88ca3 0x16ac37fc86d0dfd 0x223e44686d490db 0x1b5a448c5090b52) (w 0x198414d48938de6 0xe3a44bc5e9112b 0x1ad435948998696 0x113444dc6690d67)) (q (w 0x227e1fe837a913b 0x227a450c40b0b3d 0xffc1bd489f875a 0x229633082989147) (w 0x105244bc8970c8d 0x1bbc33d48a785fa 0x22a603682eb0bf2 0x1832455c4fb09e6))) (q (q (w 0x3c4456c6470e02 0x22c638086d4915f 0x14f2459c1490221 0x11d424a48b588ee) (w 0x22e6426862e916f 0x22be06788af0495 0xa6a45dc88d0d59 0x171c408486d90da)) (q (w 0x1c6c00e48bd9016 0x1bac35e47b18f62 0x1cb43fa80808d7b 0x1f7e3ef801c917f) (w 0x18f630586ef0c79 0x1aea460c4e70b39 0x1bd4322485b90b6 0x186637786189187)))) (q (q (q (w 0x15241c648c58c16 0x23261a18366918f 0x16742d1856f1081 0x23362f086b09197) (w 0xb9c172830f0599 0xc3e37a86ba859b 0xb9a311c5e70c45 0x202467c32b065a)) (q (w 0xb92468c2110282 0x1252469c2ad055e 0x1b7437c48d58586 0x23662a382d291af) (w 0x236e2ae84db0b0d 0x188246ec56d0b35 0x139c24946218dea 0x66412048df8342))) (q (q (w 0x202471c28911c3 0x77410048e5842a 0x15142e1855891cf 0x1b1645886c491d3) (w 0xbfa458c3d908a1 0x1192475c56f0ae2 0x14dc1bd48ed8676 0xa16142859e91df)) (q (w 0x96c12e814111c9 0x23c621085ac91cb 0x20922eec5dd0d05 0xdea479c5730af2) (w 0x97247ac40b0696 0x15242dd48f783ba 0x23ee2e288f98866 0x23f614882930101)))))) (q (q (q (q (q (w 0x23fe40e82710f49 0x167a480c2630f7d 0x9ec12d49038b86 0x19ee33d82ea920b) (w 0x1242483c5310b41 0x147c2c449098586 0x1a4637586909217 0x147c2d6490d8dee)) (q (w 0x24462b48252921f 0x10f2489c3430709 0x5e248ac1490782 0x20c20bac17500e2) (w 0x161a0bcc4f90952 0xf042e049178aba 0xcdc288491984b6 0x247637785d09237))) (q (q (w 0x247e2e7867905d5 0x84e04a82130101 0x248642082bf06f1 0xde2491c84d0de1) (w 0xd441c44925869a 0xb2417f4927885e 0x14cc1bc856f0ae2 0x173c34283389253)) (q (w 0x65a342c06d0bee 0xefc088417d82fa 0x1c0434c4197814a 0x24ae1d683808d33) (w 0x59c496c85d0b0d 0x21b628f886c925f 0x24c625381af0385 0x161a46dc53f11b5)))) (q (q (q (w 0x92a499c4810a36 0xa6a49ac03d007e 0x158c2c3893790ae 0x91a49dc4d71273) (w 0x2124308493d835e 0x12524a0c299127f 0x20ec2cd4943858e 0x185241dc53108e6)) (q (w 0x51408946158d6a 0xafc1d08378828b 0x6ac12349458a66 0x25260348206928f) (w 0x191e2f486471279 0x253614f894b8cc2 0x1f043ea894f8442 0x175c33f49518ae6))) (q (q (w 0x19fe35185d785d6 0x207a4a9c2630535 0x168c0b389558b92 0x1fcc2b78807105a) (w 0x25660c781c892af 0x8f43ae89570fa9 0x256e164849692af 0x23ac2b785331241)) (q (w 0x24862b687f3100e 0x15624aec15d0eb9 0x25861d8895f895a 0x258e242852106cd) (w 0x3c20a2c0ab0289 0x18c24b2c39d02ce 0x21a43474967861e 0x19f633e82ea8d1f))))) (q (q (q (q (w 0x18ca434c2651101 0x25a614f88499092 0x6bc49e88b9038d 0x226c228496b8442) (w 0x25be0d0824092db 0x124a4b8c6eb0c65 0x168a4b9c5310aa6 0x2142188c3130622)) (q (w 0x25764ae89758442 0x1f044bbc2650f26 0x25e62b687d50ae6 0x25ee2f086331261) (w 0x21a22f1c5e30c69 0x25f611086359296 0x15cc3e089770ef1 0x2824bbc56d0faa))) (q (q (w 0x2417580d30202 0x17cc2e785cd0cf2 0x9c290852300ba 0x12240e481d3010a) (w 0x18cc0f681f10902 0x178430286450d76 0x198c33285e90bbe 0x9e26984ab0cc2)) (q (w 0x134c042c4690901 0x15b43c985430956 0x198c2ef86bb0312 0x168c2a984908203) (w 0x40441184e50582 0x201c41688eb0a62 0xa2c2b687f30ade 0x88412a410192ee)))) (q (q (q (w 0x1eac034812f01f2 0x15cc3e0855b0202 0x15bc403882d11d6 0x8fc4bb828b0fe6) (w 0x15b433085e90ca6 0x15b414d87d48203 0x2540f341018202 0x41c2e4817700e6)) (q (w 0x168c00e812f0262 0x13ac0cc819f00d2 0x1cfc08082630f56 0x1f5447585730f82) (w 0x1fcc2b78807105a 0x8fc4bb828b0ada 0x41e03482048203 0x984145895d0ef1))) (q (q (w 0x1e4c3ea85730f82 0x57442841e78ada 0x17a406b88348b9f 0x16444ab89508bbf) (w 0x9044bc87790f26 0x15b429a810103ce 0x17860a481128b23 0x98c0c880270535)) (q (w 0x13ac41187ab0a86 0x5ec2c885a309ca 0x20b405f80c5003a 0x2c43ae89790ef2) (w 0x1e4c08081e70482 0x20142b785350faa 0x1f0439f87f10e7a 0x201c47583010ae6))))))) (q (q (q (q (q (q (w 0xdfa013c56d0fe6 0x15bc4208533047a 0x201c01388111196 0x23ac15f856d0fe6) (w 0x9c40887f3100e 0xebc1bc41018ada 0x23ac2998101062e 0x1fcc01388111082)) (q (w 0x4062b688070ade 0x185a0f3c5f900d9 0x154449445918bce 0x9c408884110f2) (w 0x15b4403856f0fe6 0x1bac30845518202 0x20442aa89208bcf 0x161a2f4c101004e))) (q (q (w 0x1afa2fcc53f099e 0x185e2c2861191ae 0x922319c15f08a1 0x224c288464581ae) (w 0x14941b246798b0e 0x1afe13389388d77 0x20b606a80d31089 0x191241ac51d06c9)) (q (w 0x88414c8841909e 0x15041ec8364909f 0x11bc238883890f3 0x235e29d82409197) (w 0xffc49548eb86fa 0x24c44b384809243 0x3d2494c469094e 0x9ec120492b9282)))) (q (q (q (w 0x146448549398452 0x1a0e34182ea9217 0x25462b183e10b11 0x1a724abc8530c5d) (w 0xe1434ec44d119a 0x17ba466c0d702be 0x1ba433845ef8dd2 0x1bb42e680088ce3)) (q (w 0x25762ae85ac8b9b 0xe324b3c4bf03c5 0xe324bbc0cf0836 0xbc42094979819e) (w 0xbf420744138832 0x162428e83608833 0x105e179841692ff 0x16f62df85290b79))) (q (q (w 0x16da2dfc33d08c5 0x260621983890a66 0xe224c1c2b505bd 0xd924c2c3bb0772) (w 0x2c41b449878686 0x18c0944369856a 0x1f0421087b89313 0xefc12d498b8f76)) (q (w 0x1b4c2fe498d877a 0x1b4e2ae85888bfb 0xe2e1c5852d0721 0xe460d784f90941) (w 0x263e197832b08c5 0x26461de83b90b75 0xe081800303a9 0x75417585dd0c81))))) (q (q (q (q (w 0x242e9861a8bbb 0x77c0c345d38206 0x264e2bd82588c83 0x21924cac1dd04b1) (w 0x11d40c348658e02 0x234604a88d0932f 0x195a329c7010ca5 0x174400446578cda)) (q (w 0x2448e860a8ba3 0x17f4036460b81ba 0x247606b83848bfb 0x20d42c449998686) (w 0x26761c987f89337 0x13e44cfc4690939 0x221e02288869343 0x65a48ac32f1229))) (q (q (w 0x15b42f441218242 0x17a610b8966832f 0x10ea169c2af05a5 0xcbc21f443b865e) (w 0x11e61598478887f 0xd5a425c2b31095 0xcbc21e43578562 0x140e1988502887b)) (q (w 0x382023c047036d 0x11406f40e1808a 0x6de195833e81bf 0x236202ac04300a9) (w 0xcc4109433f855e 0x37601e80dc8427 0xb4219cc3230671 0xec02842d18082)))) (q (q (q (w 0x14e01d805280a3 0x10aa15dc2a50575 0xc9c214442b864e 0x10b6193842c8853) (w 0x92215ec2a50579 0x8ac47148d98442 0x20ee159883a91c7 0x218a4b3c3991331)) (q (w 0x129c42a48638076 0xb3646982cc90ab 0x24ea469c26310a1 0x15f448c493b84e2) (w 0x232e15588ca9233 0x20b24b1c54312c5 0x9a4423482d807a 0x176e2ed8008908f))) (q (q (w 0x1b2004c5d90011 0x17dc03645d98bf6 0x1b62ff806c8bef 0x282045c6030115) (w 0x181c05045fb8c12 0x28630280a08bff 0x12ca175c68105d5 0x1b8c29344b38da2)) (q (w 0x181637285268c07 0x282293c6e70a4d 0x1b7436540a18e02 0x182636e86da8c0f) (w 0x12ca045c6dd0115 0x1ad434f44b38dba 0x17ee35a85fa8d03 0x180a32ac6f50ca9)))))) (q (q (q (q (q (w 0x1bac2ff46038dea 0x181637586048bff 0x1a9231cc66d0c71 0x1bb431d466d8dda) (w 0x17de37685f68c77 0x174232cc6ef0cb1 0x1bbc33d45d18dde 0x19d637486748cf7)) (q (w 0x1b2004c6ab0011 0x1aac175406d8d56 0x17c632f85f085d7 0x187a2fac65f0be9) (w 0x197c314461f8cbe 0x18b632f862c8c53 0x722edc65f0bb5 0xab400e42b38566))) (q (q (w 0xbbe177801c855b 0x72158c2b10039 0xa8c00e42fb85f6 0xabe157801c8547) (w 0x7217cc2f90039 0x1f6400e465f8e42 0x1a963ed801c8d3f 0x72355c79b0039)) (q (w 0x1fcc00e46b58f06 0x1b463f5801c8d97 0x7236dc7690039 0x1f1400e46dd8fc6) (w 0x1b963a6801c8dc7 0x72373c7ef0039 0x6417f401d8fce 0x4600882fe8033)))) (q (q (q (w 0xbfa00dc01b05fd 0xa9c16842ff8e4a 0x1cac35242d1864a 0xb4e19682d28d4b) (w 0xa8a19fc32d067d 0x12415742a38e46 0x197e01c865e855f 0xbfa34fc7290d3d)) (q (w 0x1c6435542ff8e56 0x1ad638a86b48d57 0x1b42365c73f0d95 0x1c4436d46d18e6e) (w 0x1b7639886dc8db7 0x1b8a374c72d0fbd 0x1c3437246e38e3e 0x1b9e39d86e68dcb))) (q (q (w 0x234a00ec7350039 0x6437146eb8442 0x77435280808ddb 0xab41bf46ef83b6) (w 0x1c0600c86e88deb 0x972087c10f05f1 0x15f417c810f0462 0x1c86299837c821f)) (q (w 0x43c392c22f04b9 0x19f2087c3bf0afa 0x161c1ea83e90abe 0x133c3c747298b1e) (w 0x1cd623688648e5b 0xdfe18d831706fd 0x1cde118822f05f1 0xf1a3a6c4730a79))))) (q (q (q (q (w 0x264c00d47698afa 0x16cc22e478383ba 0x14cc1bd479b88ca 0x1f6611089468f8b) (w 0x1d4c11085cf0f95 0x173a3edc76f04d2 0x1f8e13487df8442 0x1f6e3d087db0f11)) (q (w 0x1eda3f3c3a91011 0x134c28847db8fb6 0xd941f286828fd7 0xedc289851d0ad6) (w 0x20b40e6825104a6 0x34c05c82210bb6 0x9941378794839b 0x73c26681ec84a3))) (q (q (w 0xf4c15e867d0322 0x14941b2836707ca 0x173433785cf0a32 0x34c05c882d0baa) (w 0x173a0e7c7b30f5e 0x230c3f181cf0446 0x13401d8663107a 0x179c07880f7009e)) (q (w 0x2e40ae82a10cca 0x73c4be8794839f 0x13364a5829a876f 0x173e3a3856b8442) (w 0x1fac3c743b7876e 0x17242ac895f0946 0x22408d83db0f1a 0x258c3c747ef80b2)))) (q (q (q (w 0x17242ac895f0946 0x8c08d83db0f1a 0x91a011c05b0042 0x8c0e688630362) (w 0x1e2c06a85470fde 0x182432280f101ee 0x188441e830f0bce 0x1994333884d0ca6)) (q (w 0x2e40ae86610cc6 0x1d0c3c8822110d2 0x1df43c287130f02 0x1d7a011c3b70ef6) (w 0x8c0d8c7630ad6 0x1d8413187628047 0x64449841cd84a2 0x151c2e4895f0f7a))) (q (q (w 0x1f8c3df87b90f76 0xe74150866512e2 0xede2e7815d0732 0xedc3ca897d0e89) (w 0x1e3c19987ea876f 0x15644af84650946 0x1e3430485470b92 0xe641ce86670f16)) (q (w 0x1df43a1879110d2 0x8c0d883b70ef6 0x1f32011c7db039a 0x8842ef41b18a8e) (w 0x1fae26987d08b9f 0x1f440c885431251 0x1fbe4af87eb8fd6 0x45c28881bf03e1)))))))) (q (q (q (q (q (q (q (w 0xb9c15a833306c6 0x12c262854d05ca 0x1a3436a80f301e2 0x35c2e7860d0c86) (w 0x14a419f81b10b36 0x215208bc0b90fde 0x1f4a0dfc54309a6 0x183208bc765022e)) (q (w 0x173e11080f70c8e 0x1f64321c1a91059 0x134110884d048e 0xccc17447f3809e) (w 0x1ab41b18451056a 0x1fcc46c48558d1a 0x21560258855109a 0x173c42a84ad0fd5))) (q (q (w 0x1f3c05c83db02be 0x17243e187c70eca 0x45e3d681170fa6 0x46c0d48059108d) (w 0x213431082470fb2 0x2156110860d0c1e 0x1eb4431c2690ec9 0x6c43f74117822e)) (q (w 0x234e2e487ce8363 0xe641ce81b10fa6 0x1d243cb877f022e 0x40a011c7db0046) (w 0xed42e941178c36 0x244412a85ad03a2 0x1fca0d8c2210ad2 0x35c3dc87e10fee)))) (q (q (q (w 0x19942f380f701e2 0x2e40ae82a10cc2 0x1dc40b3884e83a3 0xea40e887630ee6) (w 0x7460e683950762 0xf6c0af885501e1 0x1c743e187c70f9e 0xea43e680d70172)) (q (w 0x1eb41ca87650762 0x11322e9c7ad10c6 0x6ac32147f38836 0x1f6c0e885d28c87) (w 0x211c05e85d490ab 0x3640d483370bb2 0x36c2288249048e 0x1d5c3aa83db02c2))) (q (q (w 0x1d2c1ca83b10752 0x188434c874f0e16 0x1f6433486b30cc6 0x9a414d8661109a) (w 0x1d1c3a087490442 0x2f601187db10aa 0x1e8c2f380d712c9 0xec41d486650f4a)) (q (w 0x1d8405c879510d2 0x1f6c05e87450f2e 0xea43c540bd8046 0x21a4330884d0c8a) (w 0x1dfc06cc7430442 0x8c05e877d0ebe 0x2f600d87008047 0x1fec134c643048d))))) (q (q (q (q (w 0xa9413447018fca 0xf6c22883630646 0x3c4026804f0e02 0x252a380c0b901ee) (w 0x6436d474f8442 0x15c427587db8036 0x211e2cf85a30ade 0x1dcc42ac1671299)) (q (w 0xa2442385c910c7 0x211e110897d0eee 0x251e00d80190f61 0x168c2b7857109d6) (w 0x214c0bc49998b3e 0x268e14f8661109a 0xa244cc85c30f82 0x211c3b187bf02ba))) (q (q (w 0x6c00c86e4908f 0x168c2b7857109d6 0x18f406e49a58b3e 0x3ec25881d50842) (w 0x16b40d581a901fa 0x91c12a82530b56 0x2134329888d11b2 0x1d742b4829b0cc2)) (q (w 0x26942e485c30eae 0x1d04110828904ca 0x7a4423875b0e8e 0x179c359870081fb) (w 0x1994334884d107a 0x57443486610cc6 0xea440b463d8442 0x9a446c48478c8a)))) (q (q (q (w 0x1f8c38642698442 0x8c38c871b0e22 0xb4c02a82e08e1b 0x44c48a838d00e2) (w 0x4c409680bf028a 0xc5c18988ed063e 0x15bc2b8895f09de 0x168c29985290ada)) (q (w 0x198a0a2c28b0b3e 0x98c14d82550caa 0x230c02b81f08e23 0xa6c07c8663025a) (w 0x1e92476c2630e22 0x10a248ac95310de 0x13c0b1808b066e 0x187430c85fd0d4e))) (q (q (w 0xed4096810300ae 0x15a408a871101f2 0x88449e40578652 0x8844a589148117) (w 0x18660b389a28853 0x10a4353c7bb0f82 0x5160a285c90b86 0x27c08188c501b9)) (q (w 0x1c4409d8421083e 0x1d742b488d90b5a 0x2316131856a81bb 0x1c6a4d3c7450e8e) (w 0x269c0a28719118a 0x16ac02b85ac828b 0x254c3308667111a 0x15c1d487a280af)))))) (q (q (q (q (q (w 0x91c06980d50356 0x88432288d9126a 0x6400d86aa80af 0xc4c23089148e33) (w 0x254c2d6841b0e32 0x213432586610e0a 0x15bc2b8810100ae 0x15e2cf85a30ab6)) (q (w 0xa2c02b85c90851 0x63c0d84057828a 0x2364476809f026e 0x156c08084c50e22) (w 0x88408a859f0b46 0x2234329884d04c6 0x1d5a0d8c9530cc2 0x6c42e485c301ba))) (q (q (w 0xa2c330884d111a 0x1d143a5870b12a6 0x15e08a822100ae 0xea4446898b0b59) (w 0x1eec0b3829f0cc2 0x2fc089814908c2 0xc4c18f8131025a 0x15bc2b88101128e)) (q (w 0x167c2d1855b0ada 0x170c35340dd8516 0x1d1c06e81b18b92 0x44a02bc14500ae) (w 0xa2c098812d017e 0x1d403e82f500d6 0x15e386805705da 0x1d82035c94b12a5)))) (q (q (q (w 0x37611088c50c6a 0x88406e806b0e89 0x7441db81ce80d7 0x1d8c3ca87b70e8e) (w 0xba2035c1cd00d6 0x17242aa8553036e 0xcc12085350b3e 0x18403380310056)) (q (w 0x1ac14580c50262 0xe7431e402b80ae 0x1fd43b6898f0ffa 0x15c427580108063) (w 0xce2cf85a30ade 0xc402bc0fd0512 0x118431e40318056 0xcbc19587f50eda))) (q (q (w 0xac018839500ae 0x8844be88628063 0x182a018c0310b92 0x4ec04f81a90842) (w 0x236412382550b5a 0x19844268653111a 0x1d5c3ae85690536 0x7c01985c90b86)) (q (w 0x1d0414480fd04ca 0xc43a5870b0ea2 0x1aea00fc02b0442 0x179c35987010a32) (w 0x1994334884d107a 0xe7414f86610cc6 0xcc2e487bb07b6 0x57405c80fd0512))))) (q (q (q (q (w 0x1d8c3da87b70e8e 0x7200fc02b003e 0xccc0b3841b08c2 0x1c14288829f0b5a) (w 0x213432586090cc2 0x1b44255808b0c9a 0x2672018c0190036 0x213446c8645019e)) (q (w 0x1ff40b3829f0cc2 0xcbc195832d08c2 0xcc01840578442 0x131427584e700ae) (w 0x156c2b785710202 0x167c2d185330a52 0x27406980f08063 0x13e42d540578206))) (q (q (w 0x207a033c56900c3 0x1984382806710de 0x1724045884d0c96 0xc614680310b86) (w 0x182035c0331349 0x376325809d8e0a 0x1d7407ec5690116 0xa343a8806b0b86)) (q (w 0xcc4cc40318062 0x1ed43a381b100d7 0xac00f828d0062 0x1984437875a803f) (w 0x1c14033402b909a 0x21bc40e40318c96 0xc441285c70277 0xc63ad884d0cc2)))) (q (q (q (w 0x24f20a2c4410b95 0x117a018c2210062 0xac2d6881d0836 0x6c632587050ad2) (w 0x106c2198967102d 0x2094437881d08be 0x213434086610362 0x88449e875b0c9e)) (q (w 0xec440e40318062 0x1d6c01888470056 0x1562015c80f0442 0xac3df40318752) (w 0x1ed4035401f803e 0x91c43e85aa8057 0x79a035c1ab09fa 0x55c0b282790cb2))) (q (q (w 0xf5c22841b182be 0x13d42fe85d7066e 0x16b42d58425083e 0x193c32586b30e0a) (w 0x1c7432e893d036f 0x1ac1ce87c70f86 0x9a20e7c2210ad2 0x173c026804f01ba)) (q (w 0x73c13c81d18172 0x1f1c3e1871d0362 0x15a403588d3073a 0x6c611085c30faa) (w 0x16ac1da84b10005 0x1c1412a89110b5a 0x15a4324864b0caa 0x1b430e863f127a))))))) (q (q (q (q (q (q (w 0x57c0ab81650bfa 0x15a403587c70e3a 0xed402b40038442 0x187412a85ad0272) (w 0x6dc32a86150e0a 0x884324864f0c96 0x1c7449e8569073a 0x15a403587c70f86)) (q (w 0x6c400181d10442 0x1f1c1ce87d50ad2 0xe46985c30f86 0x1f24019801b0dd9) (w 0x15c42d184eb09c6 0x15e14480338b3e 0x7a402b80030f95 0x15a406e893c8007))) (q (q (w 0x15e11085c30faa 0x6c00c80110dc5 0xa2c2e987ee80d7 0x1f5401385450b3e) (w 0x1e5c3e5805701fa 0x170c3ea40038006 0x6c61a3836482af 0x7c20dbc0110e31)) (q (w 0x34c050405980b2 0x1340e240a1868e 0x7c0018748838b 0x3c4027882c8007) (w 0x59407b41cf81ee 0x109445441d1809e 0x40c12b4269883e 0x17f431f861d03aa)))) (q (q (q (w 0x444a3406d80da 0x7c00187ac83ab 0x95e1d4895e8007 0x6bc2538469093d) (w 0x10ac336862484f3 0xecc027813502da 0xd9407980f112ce 0x193c41e86150d02)) (q (w 0x35c1a183990c92 0x7c00187d2826b 0xa6c37f80608007 0x13c4284401f8ad2) (w 0xf2c1eb868282db 0x5b6304816c876b 0xede00b800f0199 0xd92214c56911e1))) (q (q (w 0x10ae1ce80b907b6 0xe142e7c6990c19 0x174e1a1839d12ca 0x1dca305c6b30899) (w 0x140a312c16702ba 0x6442404635896a 0x196600887da8c7b 0x1aa042c4a30109)) (q (w 0x2214080406b8f92 0x19762d1859f098a 0x2f2336c28b0b3d 0x137c2d040bd8022) (w 0x223c28446a78ade 0x1ec038821c8d77 0x12a427c889080e3 0x143c22285ae80f7))))) (q (q (q (q (w 0x131c2358480888b 0x1bfe27c85a88ddb 0x4400d80190d69 0x198444680668e03) (w 0x174a386c29d0e17 0x9a22e9c0d70842 0x114410684b1010e 0x16b42d5811b07be)) (q (w 0x188435982471222 0x19a44268653111a 0xf6c43486610cc6 0xe7411082650172) (w 0x1c121efc56902ce 0x88423480670c0a 0x22b44b246058ad2 0x25cc2d0471191b2))) (q (q (w 0x126a38cc1a109ce 0x19c27c87070c0e 0x14841c782cf094a 0x1e2c06786050682) (w 0x174e3a185d30e22 0x640fe856f0b41 0x1ad4116810b0482 0x4c4471806900ca)) (q (w 0x42e14587870256 0x42c2a180b10ba5 0x15543bd87190f1e 0x1c3414582630a96) (w 0x1e4c0b383df0ebe 0x17242e1877f0f1a 0x1d0c3c087130f0a 0x174e3c387008217)))) (q (q (q (w 0x4b41d38149087d 0xc4418f846508c2 0x167c2b785710ba6 0x1e343af828b0b46) (w 0x1c32188c16702ba 0x13ac3bd843f84c6 0x167c2b785710ba6 0x18163af828b0b46)) (q (w 0x106c22f83df0f19 0x21a4330888d0b5a 0x15a4188860501b2 0x1e0438987850b4a) (w 0x8a06cc10b0e86 0x9c2cf82890516 0x1e44085877f01b2 0xc38a877d0f12))) (q (q (w 0x36648384968047 0x1bb424482b70cf5 0xd9c15c85d08217 0x15a427e85aa8623) (w 0x181621285ac87bf 0xaac43247018ad2 0xecc1b247118552 0xa941b343b3868a)) (q (w 0x1a8c1f6474b8552 0xc241b343ed8bae 0xc2c1b1430986ca 0xc8c193844e8d47) (w 0x89c39a82bc889f 0x1a0c48f85db0cde 0xac4159853c844f 0xa241458760857b)))))) (q (q (q (q (q (w 0xc1418183628e6b 0xc8c194850e860b 0x1fbe14587648fb7 0x211e01e803b01e9) (w 0x1132238c471093d 0x88438848638796 0x1e940d0881a8e23 0x79c27b867c90cb)) (q (w 0x1b9227bc5d10baa 0x71a442c0bf018a 0xfb2010c1c30042 0xc261d983650612) (w 0xece0cc89490035 0xfb613281610539 0x223e05f80c50f61 0x71a448c18d0901))) (q (q (w 0x6a4111824b01ca 0xce019879691db 0x56e027815b01ed 0x241e2b7857100d5) (w 0x1b9a05ec7f50179 0x200c00d80110032 0xd1c05a8366922b 0x131c23e86830bb6)) (q (w 0x134433d44c789a2 0x722085c6ed0216 0x125a0e4c04d0326 0x11d4159493588ea) (w 0x91c3218248928f 0x62c0d481c28c87 0x2566026895892a7 0x174a4bec9530baa)))) (q (q (q (w 0xd4429e49998ae2 0xe961d2845e933b 0x1a9c2b884e50ba5 0x224623688908d4f) (w 0x269615482a506c1 0x1dcc05f80c50039 0x4de09b8254934f 0x1de21f5c67f07d5)) (q (w 0x64c4b1467f850e 0x26a6187883d0572 0x17521d2c4330749 0x1a7a4d5c67d08da) (w 0x16da34fc0bf018a 0x35412449ad8aea 0x219a4d8c221135f 0x1ba24d9c56304da))) (q (q (w 0xd8a4dac0c5017e 0x24ba4dbc6f70d22 0x117a497c56304ce 0x216216ec46105ba) (w 0x21624dcc56304ce 0x21e242cc54107b2 0x21f432249bb873a 0x10a61108429137b)) (q (w 0x26e62a083d91371 0x142419b83351155 0x54c08c48ab8a22 0x59445840fb81f6) (w 0x261a0a9c39d066e 0x26dc2c249878732 0x26de2a0839d07b2 0x26fe14380bf0481))))) (q (q (q (q (w 0x27062a285c712c1 0x193a464c3991191 0x135c33c49c38d02 0xe962e383a48cf3) (w 0x12bc081861f0d05 0x95404f825304aa 0xd9c34780f2813f 0x151c1d3855881e7)) (q (w 0x18f626d863c895f 0x24be29f84cf125d 0x161a4e2c4210b51 0x136c4e3c8430df2) (w 0x179c35849c98c7a 0x245c44985089397 0x273601a87b09127 0x259a4e7c85d0b1d))) (q (q (w 0x1a0a34ec39d0d3a 0x27462c2855f0ac2 0x12544e9c53706f9 0x146432349d58586) (w 0x64449889290c5e 0x88c11285d08c8f 0x644269892893af 0x13405b80f693b3)) (q (w 0x1c8418a87c493b7 0x1f16303864c8e43 0xb424eec13f01bd 0x35c06a86778cee) (w 0x20ac24f80f102b6 0x1a3434b88530b22 0x182c36649df835e 0xe34167841b093e)))) (q (q (q (w 0x151c0d78469071e 0xd042928817115e 0x6bc4ef842b130e 0x1ce42a1879108d2) (w 0x155c1ce84a31002 0x2e440e815f07b6 0x27862568820915f 0x25dc22648af915e)) (q (w 0x278e30a86b301e2 0x127424d81ad0ced 0x11fc0c684c68cef 0x18e418789a90386) (w 0x131e2a186cf0d8e 0x26a616886750cf9 0x131c24e849f09e6 0xd8c46483e507a6))) (q (q (w 0x150c05c81af13be 0x1ce43e9815d08d2 0x26021e9c8010fda 0x127c41284f1059e) (w 0x21344298179093a 0x194412643e5835e 0x198414f44c78d9e 0x11a40ae83e51193)) (q (w 0x1f4c1cc88170a8e 0x199414f43d387a6 0x27964b4893093bf 0x1b5434583390a15) (w 0x13ec06988530bb6 0x73c0ad80f11056 0x13c416824c82b7 0x214c2f1882b038e))))))))) (q (q (q (q (q (q (q (q (w 0x6bc3068613109a 0x245421989ac839f 0xb8449388250676 0x127416784f109f2) (w 0x12c07584c7093e 0x151c1f2862f038e 0x73c0ad8399102e 0x5744f2818d08fa)) (q (w 0x2e440087ed0e72 0xae415a84690882 0x6bc1d883d3056e 0x278445784a30fa6) (w 0x1274303866682b7 0x56a1e9c1af053e 0x2604412415b8aa6 0x1e421f2c4f109f2))) (q (q (w 0x1acc366415b82b6 0x19144e1896688fb 0x8c4084825a898f 0x184e11789948a17) (w 0xb42457c50b0dce 0x26062e889278ce6 0x26561a18347093e 0x26b62a383a310d5)) (q (w 0x199a4e1c4d71259 0x262c48e49e18c12 0x75228bc5170f72 0x14ec1bd491d880e) (w 0x125c23981d49317 0x27963da8599080e 0xebc4f3c2c306f9 0x68c0ce87b1069e)))) (q (q (q (w 0x27ae429849e93d3 0x8ac1be82cb0f61 0x92a4f6c53b045a 0x1efc0d7858b1246) (w 0x1ee44f284c501ae 0xf241a583bb092e 0x144c1c0837d13a6 0x9843a3877d0a32)) (q (w 0x27a41d789ed0482 0x21240e349e58586 0x137c27281d49093 0x14644a649e98f6a) (w 0x1eb43dd816113db 0xdec20587630efa 0x14fc3df889f075e 0xdf244fc9e50f7a))) (q (q (w 0x1aec4e249ef875e 0x1d8c0ae89ec938b 0x1d1c29f87bf0516 0x27943de877d0f5a) (w 0x27ce0b389ec93e3 0x27d63a3877d0f5a 0x27de1fe85c90b3d 0x14cc4f889f50f76)) (q (w 0x1ef429f87bf113e 0xfc44f4489f93ca 0x168a4f2c59f0b3a 0x15bc4f481d50802) (w 0x27963da89e50ae2 0x27c607885df0c19 0x12bc3dc839901ae 0x1eb40ae80b90a32))))) (q (q (q (q (w 0x17244f2828b0ec6 0x15043df85430f7a 0x150c3de84ad13eb 0x227e3a3889f0f6e) (w 0x1ef24fcc5c30b71 0x1edc2a189fb895a 0x12a427c83d293fb 0x227c4f987ba87a7)) (q (w 0x227e3be87470f5a 0x29c11589cd0929 0x3c24e6c89f0a72 0x15b429e49f382be) (w 0xfd448e49ff8a8a 0x20ac416491d8f6a 0x1ee42e484ae9403 0xe741cc87bf0f76))) (q (q (w 0x27b43be4a038a82 0x28163d6815d13db 0x11d4503c19d11a9 0x32450287629413) (w 0x280e50187b7113e 0x13e412587c50939 0x1ee406b84a9035e 0x14542a285470f82)) (q (w 0x1562502c77d0a32 0x1a0428b85c90762 0x145c32782488a2f 0x35c5028a030a32) (w 0x25943d645178f72 0x922501c7b70f76 0x1ee406b8a0b8a32 0xebc1d88a02941b)))) (q (q (q (w 0x1564506864f0c2a 0x2c406b85170b86 0x145e3dc8a05113e 0x173e1c285cf01e1) (w 0x27b2501ca050061 0x280c2e487bb02ce 0x235228bc5170f5a 0x1edc3de823f08ea)) (q (w 0x145c3df85410a7e 0x247228bc747113e 0x27b62ce85a30ade 0x2142501c23d113d) (w 0x1d8c28c815d04a2 0x1df444f87470192 0x138c48e42518f5a 0x944428c9ed0056))) (q (q (w 0x94628b89fd1406 0x9424fec9e10a11 0x27ea128c5170aa6 0x145c12887bf0a7e) (w 0x30c06587b084a3 0x75228bc251113e 0x5841e949fb8ade 0x170c3dd87ad0f82)) (q (w 0x223c3b185150b92 0x15043df889f04a2 0x280e3be85170f6e 0x1efc44f823d0b39) (w 0x145c3db85310a82 0x5d40114a039406 0x25343d645978b2e 0x122c4fa87bb02be)))))) (q (q (q (q (q (w 0x1d1c3be85191406 0x227c128888f0ec6 0x145c3db85430f7a 0x12b411c89cc8917) (w 0x5d400183bb0a7a 0x227c128888f140a 0x15c424585430f7a 0x145c3db85410f7e)) (q (w 0x279211cc7470efa 0x1ef444f8239047a 0x1edc2a087bf0a86 0x17242cb49cd8a2e) (w 0x94444789e9139a 0x1ef42a087bf113e 0x165e28b87b70a86 0xc544e6c4ad0921))) (q (q (w 0x1df40ba80030822 0x150444f8251111e 0x145c3db85430f7a 0xe11c85970916) (w 0x1ef400185c912c1 0x1edc2a085430f7e 0xe3a38a050a2e 0x8e6256823b0925)) (q (w 0x17243da883b13ca 0x15bc20081d484a3 0x1ed42ce85a30ae2 0xd9434780f08917) (w 0x27643ca451782ba 0xc144877d0b2f 0x172424582510f7a 0x122e0c8892884a3)))) (q (q (q (w 0x1e5400189d90ef9 0x10041f881d509c6 0x20ee3de82510f6a 0xa7c33386090cb9) (w 0x754189846502a2 0x1ed42cf85710ade 0x128c12887ad0b92 0x1df232ec83b0aae)) (q (w 0x131400187950916 0x197414487bd04a2 0x27f414d448b895a 0x138c0e6865d89f2) (w 0x100420283f103aa 0x197241dc4c50f6a 0x131441d859f04c2 0x1f043d6852904a2))) (q (q (w 0x122c2e485590a8a 0x944254877c84a3 0x122e10d850284a3 0x20ee2dd865d8b6e) (w 0x752128c3b104a1 0x151c018488f87f2 0x7542b7859c8063 0x1ed41fc840d13d2)) (q (w 0x168c2b889e8913f 0x27ea44fc89f0b3e 0x168c2ce83f9081a 0x13c42db49e58f6a) (w 0x1d8c0b089a293eb 0x1eec2ce89e5004e 0x1e524d1c7ad04a2 0x138c2cb49e58056))))) (q (q (q (q (w 0xc2cb49fb8006 0x223a501c7bd0b2f 0x280c3da802b09d6 0x268c44f87bd13f6) (w 0xd0c2158746911f 0x227e25680310f72 0x198c41e85970f7a 0x58400181cd0542)) (q (w 0x9443dd888f0ec6 0x1a3c4b249fb8f5a 0x1f042a2883a9407 0x7541dc846907a6) (w 0x138c27585950f7a 0x5844fd802b09ce 0x1ed44d1888f0ec6 0xae3d682510f76))) (q (q (w 0x16562b883f50b3d 0x27b42cb87bd13d2 0xae01587b710a2 0xd3441dc3af104d) (w 0x27322ccc59913d2 0x15c42b781d50592 0x16643da859b0a62 0x11cc11c48518056)) (q (w 0xac2cc8851123a 0x165e14485968473 0x8e601582390f7a 0xaa2ccc4d30a11) (w 0xc44f45978b2e 0xa84331883d0f76 0x1eec145876302c2 0xac13087ad04a2)))) (q (q (q (w 0x165c3de82390f6e 0x8e644d829e8057 0x1df22cbc4b50915 0x1494321402b8056) (w 0xe1428e88f090a3 0x198434c888d111f 0xe1244dc39b0bca 0x35c1cd86450a4a)) (q (w 0x227e1fa837a870b 0xde248ec5671151 0x159448e49a38696 0xa7c4f0850c8acb) (w 0x1a04382888e8a1b 0x126a447c64f0c96 0x1d1a48ec0610a36 0x9443dd877d0c32))) (q (q (w 0xac2e187c10f5a 0x53405180de8057 0x902128c38f0712 0x9c414d46198312) (w 0x278615a847e939b 0x12b41d887bd05c2 0xb3c02584a30666 0x27b642e891693d3)) (q (w 0x26822d9c5b3118d 0x1acc36049a1894a 0x28161e4837893f7 0x22a24aec88d12b9) (w 0x161a506c4fd09ea 0x1612507c4c90abe 0x11fa508c47f0a36 0x13e44364a138a36))))))) (q (q (q (q (q (q (w 0x19ac14d486d899a 0x285e2b08588942b 0x1aea50cc52d06f9 0xb8235dc06109f2) (w 0xad416783330aae 0x11fc24f85110096 0x210c3038609038e 0x6bc25180030bc6)) (q (w 0x11a401587bf099e 0x1ee250dc4ad0f7a 0x1eec06b83c9074a 0x21bc126858502a2) (w 0x199c32686f9053e 0xc35d87c11436 0x133c0d784a30e8e 0xac3df84ad0f7a))) (q (q (w 0x127c4f48510874b 0x181c30487bb038e 0x19340b3830f0bc6 0x147c49e894d0c92) (w 0x128c3a38003074a 0xac3df84cf035e 0xe9625687bd08d2 0x27a621983a70715)) (q (w 0xa1c06488d71145 0x2d405d85d091af 0x28762e385589437 0x287e381830f08fd) (w 0x932510c0c91145 0xee421e487d90fa 0x2264128814d06f6 0xd2c1d18547135a)))) (q (q (q (w 0x16b445d844c9447 0xe1e29283869177 0x21f60d7887d00c1 0x35c01587bf0aba) (w 0x275c0f34a258e8e 0x28a60d7824c944f 0x28b63a38a2b81ae 0x28be2a283b11439)) (q (w 0x1984517886f0f75 0x28943e08a2d109a 0x1132512c3a50e8e 0x11fa516c39d07b2) (w 0x14f426784ab08ce 0xad4161822d0f7a 0x16c421c837d01be 0xd2c4d6889904a2))) (q (q (w 0x156401587bf0006 0xd8221cc5470752 0xb7c1c482b50682 0x22c451683330836) (w 0x10e43db839d07b2 0x19a441e830f0d66 0x1eec0b3829f0cc6 0xac3df8003145e)) (q (w 0x151c1d287470752 0x21f221cca250f72 0xea41c585b1819e 0x1efc21c87c10aba) (w 0x26b651287b90056 0x5e2512c1671459 0x1c2438386510c0e 0x106c516c5ad0e0f))))) (q (q (q (q (w 0xac3df855d135a 0x28a221cc4390f82 0x157451649ad819e 0x1982516c02b0f7e) (w 0x2534437852313d6 0x28bc3dd81670952 0xb3c0d78a2d0f82 0x106c21c83a50e8e)) (q (w 0xd2c2d8838c93d7 0x1c6c21c833f075e 0xac3df855d13d6 0x16c638d843905a6) (w 0x1ef426784ab1421 0xdf41e482b50586 0x1ee24f5c00306f6 0x1d1c1a0834b06d6))) (q (q (w 0x28b6485893c9423 0x3243b183e104e6 0xc3c3798a1113d6 0x1984331884d0d32) (w 0x28bc3dd8167053e 0x1efc1d785b10f82 0xb3c1d287470056 0x261c3dc45b18872)) (q (w 0x198c334883d13c6 0x59c1ce83d910de 0x1d1c01587bf0006 0x1edc38d8439067e) (w 0xd044dd471b8b62 0x1edc01587bf0e36 0x21bc331883d0b62 0x12a40e3471b8e8e)))) (q (q (q (w 0xad4174804b035e 0x1c6c05d885106c2 0x1acc0a988b10666 0x19a4426883d12e2) (w 0x21bc33086630cca 0x1ebc3d9816707b2 0x1d1c01587bf0006 0xe742d887b7074a)) (q (w 0xe2d887b70e8e 0xac3df855d01b9 0x184445817881bb 0xac3df855d01ba) (w 0x1ee41a1836a8057 0xc33083a90d32 0x1f0451787bb10de 0xb3c1d287470056))) (q (q (w 0xe2d887b70872 0x1ec2015c273139d 0x16ea06ec22b045a 0x14cc1a980df0296) (w 0x52e21983890716 0x127c06782cf071d 0x5e642688530496 0x21120a6c14d01bd)) (q (w 0x1eb20d4c1ab0352 0x242c12540038006 0xe9625286ba86d7 0xdea21cc5451439) (w 0x1df22d8c34b0746 0x284c2c340038006 0x173433782ba8e37 0x1ebe28f85868efb)))))) (q (q (q (q (q (w 0x26aa1eac3d5142d 0x132c2c3446b88d6 0xa1c43047b18abe 0x1eee41a85848f67) (w 0x26724d5c2c511d5 0x61a4cec5770a92 0x19624f5c2150432 0x8a448246598eda)) (q (w 0x97405581108edb 0x261a055c2fd097e 0x248c2c4490587ce 0x248e1108267127a) (w 0x204a508c5411275 0x1272509c39d0732 0x214c50bc469094a 0x233250ec4f90de2))) (q (q (w 0xcbc2db48cd87b6 0x8b43654a318662 0x287650e85849467 0x28724d9c5411365) (w 0x120250ec4cf0aba 0x79a51ac469094a 0x133c51a46058c0a 0x30c1564a378a7e)) (q (w 0x1eaa51cc37b06f2 0x167a51dc7a90b86 0x9fc12d4a3d8792 0x1dd251fc5730452) (w 0x224a520c6d1017e 0x2332521c53f099e 0x158c00148cd8686 0x157426783a4948b)))) (q (q (q (w 0x129427c89c4874b 0x291e26b8916938b 0x162a524c6c50a11 0x14f22c5c58f0a26) (w 0x271c51b458f897a 0x9b43b249c7899e 0x11fc308858a9497 0xdf41bd82b50792)) (q (w 0x20f4379897e8c23 0x1674145841092ff 0xbcc17e84b50b36 0x16ec2db821b0a06) (w 0x3145204a4d8ada 0x4240974a418eea 0x137c2ce4a4f8502 0x168c353859e94a3))) (q (q (w 0xfd420380108d4f 0xb2c24b80d908e6 0x294e379858481b3 0x26a6210841f1351) (w 0xb661c982d90719 0x131a52ac52b0925 0x138c2d14a578842 0x5c420b4a59851a)) (q (w 0x140c19e846308b6 0x6c00c86ca882f 0x30c4f34a5b900e 0x151436583ad0a5a) (w 0x20941fe859e94bb 0x209413987d494bf 0x1cfc2968a3907fa 0x1d72530c545075a))))) (q (q (q (q (w 0x213437b836b01ae 0x11a424286b90d7a 0x298e29f81af094e 0x1f04532c15d109d) (w 0x1eac49c87d50eba 0x151c40c81890322 0xad453185450f26 0xf241fe837d104a)) (q (w 0x14b43c98a390186 0xeb42a388190e7e 0x29842a288230d96 0x29762a2877914ba) (w 0x29861f783fb0035 0x281a531c4c50b15 0x27841bc4a078a56 0x273c33183c9061e))) (q (q (w 0x14b429f84cf1102 0x9fc2cf4a6782ba 0x11a4533882507fa 0x213c0018a071046) (w 0x1e4c3ae815d0952 0x14a42a6854b0faa 0xeb42a285471032 0x1f541398a5e940f)) (q (w 0x9842a285290a96 0x15143bc8a5d140e 0x238c0a38120940f 0x167c0ee825d04b2) (w 0x9bc41280030f56 0x152c3ea827304ca 0x9842a285290a5e 0xfd4271801894bb)))) (q (q (q (w 0x9bc41287ab0b3a 0xdec3ea831504e6 0x30c2a7854b06fa 0x14b41308a5d0d96) (w 0x29762a288070a52 0x25ea0d2c1a50481 0xa843c986650322 0x1f542a2816112f7)) (q (w 0x137c27188230f56 0x167418d83f514b6 0x281c40f85290b3e 0x152c2a2877914ba) (w 0x242424782e494bf 0x25ec025882311aa 0x58406b839b1256 0x15342a787d50eba))) (q (q (w 0xcfc2a388190a56 0x2974503881f0e7e 0x2352247c5450ef2 0xdaa495c52b0342) (w 0x1834307884d0de6 0x12144fd845086d7 0xb9c15a81890666 0x2c4025837d0482)) (q (w 0x129c1b580f101ea 0x24ac41184690a7e 0x5840d780d70736 0x153c3ea87930eba) (w 0x2064296852f0a9a 0x151439f833f0a8e 0x209424787ab07c2 0x2974503881f14be)))))))) (q (q (q (q (q (q (q (w 0x3c21b5c5450ef2 0x1bac3e0448f927e 0x24ae144827f0f56 0x129c4958a671049) (w 0x58446a882308d2 0x8ec3ea87930eba 0x14ac1b5854d0a9e 0x1de452e8a07103e)) (q (w 0x158c491436b8a8a 0x35c1cd89f29247 0x25ee0ab859e927f 0x209429f84db1251) (w 0x14b41d7837b0816 0xdac06485450f26 0x1eac0c4882313e7 0x24c02a49fb8a8a))) (q (q (w 0x12b416182df05ca 0x1cfc19f89fb075e 0x281e0d089fb8a8a 0x4240f0c1e104b9) (w 0x1f5429f89230006 0xfdc204882514b6 0x28e436583c90816 0x208c1d78199050e)) (q (w 0x14b429789fb140e 0x1e4c1b5873f0a52 0x6444f949fb8a8a 0xdac29787b30f56) (w 0xdae4fd85450f26 0x27ec295854d11a9 0xdae2a2836b1046 0x32c2a782c506f9)))) (q (q (q (w 0x12121b5c36b0a5a 0x18e40e149f38d72 0x281e2a2875c93f7 0x145a52ec6c50941) (w 0x24c4c1451787ce 0xb34025805501e6 0x902079c54308f6 0xb3629780c5050e)) (q (w 0x1de40ae81cf01e1 0x1fc43ea80f3059a 0xd0c39f833f100a 0x15340c4839901ae) (w 0x20442a38819140e 0x634253846906d6 0x15140c887ab0326 0x19fc12040f38a9e))) (q (q (w 0x1eac07980b10172 0xdac408852f0322 0x3ce2a28189140e 0x20943d58a110f81) (w 0xa2c143827d0faa 0x2c405c82410ef2 0x281c1b588110a5e 0x932166c1890a8a)) (q (w 0xd9c346854f909a 0x19b41fc8a5a86cf 0x15041b3467f89be 0x14a42a5867f104a) (w 0x20441cc80d70686 0xad424981af06d6 0x153424a82c70582 0x3cc411852b0312))))) (q (q (q (q (w 0x15142a38819140e 0x145c3ea42c1859a 0xe6406b83430a82 0xdac40885471032) (w 0xb043bc82cd140e 0x14540e745178a8a 0x1f540ae836701e2 0x1eac0c7818b0952)) (q (w 0x1de428b882511be 0x125415a82cd0582 0x14ac0d780f31046 0x35c1a188050fe2) (w 0x151c40c8a070732 0x15140c4836b1022 0x8844f840f38a9a 0x15140798792839f))) (q (q (w 0xb06328852681e7 0x289a166c5450f25 0x70a1b3c04f009a 0x19342f1836b8952) (w 0x3cc06b824d0a2f 0x206450382cd035e 0x2762079c5450a8e 0x4452d42cd8a86)) (q (w 0x1241694529900e 0xcfe024833e85a7 0x75206ec22901b9 0x1e7c0db41d58f6a) (w 0x95e2a38256836f 0x26fa2a6c0c91369 0x14fc3d8467f845a 0x28611280a08f63)))) (q (q (q (w 0x18f238cc2890e31 0x9b44a8463d8a7e 0x1e0e117878291bf 0x1df2457c281115d) (w 0x14fc50e477d854a 0x25fe2a0897e92a3 0x2aa4c1c53f138d 0xc9c4d440ab8af6)) (q (w 0x9a619382689353 0x27221d9c2870765 0xaa442849b58a7e 0x6a601f81a890a3) (w 0x283238dc53f0e35 0x15043dd49bf8652 0x23361ce88cc8f77 0x42a1b3c03b06cd))) (q (q (w 0x108444d410b8a86 0x13de19484f69137 0xc22290c5211329 0x1f6c4554309864e) (w 0x184629f86109157 0x752113c2a5044d 0x7562bc85750aee 0x26a2050c0b50141)) (q (w 0x9c44e14995854e 0xaa615485209353 0x105a184c74b0611 0x3cc2ac441780e6) (w 0x124629b84908a43 0x71a3a5c10d0ed1 0x22b4126476992d2 0x243c49e49c381ea)))))) (q (q (q (q (q (w 0x1b243288705138f 0x6bc253849f0d9e 0x3b44a649c988d2 0x9043df821f12d6) (w 0x6443d482871272 0x270441084a30312 0x35c12649f18162 0xb3c1f28817140f)) (q (w 0x2134429849d093e 0x1efc1328298941b 0x27c407687771272 0x6240e386610162) (w 0x18bc1b581910f52 0x128c1d88469141a 0x20840d785450b8e 0xe6418449f19382))) (q (q (w 0x203c2a189670552 0x205c434877711ae 0x127c27982cf07ca 0x193c3038681093a) (w 0x1ce4110893d0c9a 0xaa60d784690882 0x20cc19e812108c9 0xa4c14888fd04ba)) (q (w 0x31437388af03ba 0x15e439d88030cfe 0xc2613d89390452 0x44419e843108b5) (w 0x9640a3812111fa 0x30c37381dd04ba 0x1ddc0ad880f0196 0x8a449c827b0612)))) (q (q (q (w 0x171c39d88030af2 0xaa43df43098762 0x6440c687a90612 0x1a341b581c90312) (w 0x27c4506862f0cc2 0x20843c88469035e 0x171c2a283b11382 0x15141d885590946)) (q (w 0x922154c7d30b8e 0xf742c54309915a 0x17944ae8660867b 0xf9625d899287bb) (w 0x1a062be810d04b5 0x1eea392c57b0e49 0x235239dc83d0de6 0x13c07a48ad88e6))) (q (q (w 0x674120416582ca 0x1014013859e915f 0x16a4282844a92bb 0x6c2225c567083e) (w 0x1cdc47b41b1816a 0x1416140810d0afa 0xa3427385710b41 0x229e17988a68b53)) (q (w 0x174220cc2f30831 0x23de19481e70042 0x264e3ea85c70f9d 0x167a4f8c5c70f55) (w 0x15b4506c59d0636 0xbc02a4a118b86 0xb14063837c943b 0xafc2048378944f))))) (q (q (q (q (w 0x297e267848894b7 0x299e25484a50f1d 0x6a534c211052d 0x6643d94a6b89d2) (w 0x13ac271801a94db 0x86c0fe84c294df 0x15ec0a3829713d6 0x6c47e84770e4a)) (q (w 0xa04117806900c6 0x77400a800f0a0a 0x130e2708a6a83fb 0x1c960cd84e912b5) (w 0x66e0cd84c30409 0x1e4a170c2d305c1 0x25421d2c78f074a 0x4cc47b495b835e))) (q (q (w 0x290e27c8a4294d7 0xa0403481fd0f05 0x7f600a800f0a0a 0x812538c22f14d9) (w 0x111414f4a738332 0x29ca222c6650db2 0x29ce14081dd03fa 0x9344eb80d7124d)) (q (w 0x11a40d7893d093e 0x1ce4317884d10a6 0x12ac49481930fda 0x29d64298a00924f) (w 0x196c13b82990cc2 0x93411280e90baa 0x1fb44008739048e 0x9de02784ab0fa6)))) (q (q (q (w 0x259441282a91039 0x185450b8a0109f2 0x9dc326864f0c0e 0x1fb4400824f02f6) (w 0x71c02789290326 0x150c3e989270956 0x2c43ad8469035e 0x203c0f481151272)) (q (w 0x13140fd87911042 0x66c5388a7314de 0x5428281dd03fa 0x7fa0fdc00f0502) (w 0x7740fe81fb0332 0xec43cd41fb8502 0x189c2f7805084ef 0x872154c13302d6))) (q (q (w 0x18560ff8187041e 0x144122c0d30489 0x1a1c2f785d513ae 0x17fa313c03b0d12) (w 0xaa611280a10552 0x17ac02880e90499 0x1b5436c82a90b9a 0xd6c31383390a22)) (q (w 0x194414f882f08fe 0x17ea154c03b0cd6 0x193c028834701a6 0x189c2f785d513ae) (w 0x144419c86890d0e 0xaa601d82a90dbe 0x14fc0c982b914bd 0x18a40b5435b8956))))))) (q (q (q (q (q (w 0xce427b868b0142 0x1444284803d0266 0x25c442686d9049a 0xaa43b481c70c5e) (w 0x133c255853f06b6 0x2861ec83d107c6 0x8428886270671 0x213431c86d9038e)) (q (w 0x28435c86c30d7a 0xf641f184cf0956 0xe7439d86628143 0x27ac023416b90de) (w 0x6640ee822f030e 0xa043c184770553 0x5400785050036 0x13de1ec89508673))) (q (q (w 0x24c22e6c4cf1251 0x83c02345eb9172 0x9341128a6a8bdf 0x1df22ffc1af127a) (w 0x147c11285850142 0x2742313c2a50a7e 0x14fc3be85db0142 0x3440284629854a)) (q (w 0x14742f886010bf6 0x14601d858513a2 0x160c1f583490a4d 0x18a402884490142) (w 0x17fc32786510c4e 0x144401d84f309f6 0x1b540e387db0a12 0xa6c14f81af0c5e)))) (q (q (q (w 0xc3c23f82a50de6 0x2112028c4690a7e 0x89401e81330652 0x24f412688311056) (w 0xa94028884d10a6 0x11a429f830f08fe 0x23da028c29f035e 0x89401e8133054e)) (q (w 0x934418849f1056 0x19243638631127a 0x6bc234829f00a2 0x89401e862880a3) (w 0x24f4126847f0fb6 0x213418786f30c12 0x14433086630cce 0x64c234853f035e))) (q (q (w 0x2861ec816a80a3 0x203405082771035 0x14449440a18eb2 0x14653380a10a7e) (w 0x19243638a010499 0x1f3c1ec839d0e76 0x6bc494819304ee 0x1f2c3e387c30a7e)) (q (w 0x119c02887490fa2 0x29a447e80f90106 0x96412e80b1023a 0x17bc0c385311272) (w 0x1c4262831b0626 0x299c0cc81ff040a 0x66c117817b022a 0x3c28281dd03fa))))) (q (q (q (q (w 0x7ec5388281002a 0xe92028c3390602 0x7f40cd86130af2 0x54007850503ba) (w 0x28602881fb0502 0x7740ff81830551 0x1e341ec89d081a3 0xa40ca82770c5a)) (q (w 0xc3c3798a3508fe 0x11a429f87810f0a 0x59c0aa86848053 0x1b5c14f882b0a22) (w 0x1d0c01486630d8e 0x2640c182050636 0xe9410e82a90106 0x7a40bd8a670e5a))) (q (q (w 0x344108830103ba 0x1dfc38987850502 0x29c43c4878f08d2 0xce402880d111a2) (w 0x14140ee819b03f6 0x28414081fd001e 0x54414f400f802a 0x150429f880c8053)) (q (w 0x3242aa838080a3 0x273442b88da8133 0x3461d685208143 0x3e62e484050b3d) (w 0x4ce20683f90035 0x245a0b5c2250489 0x65614d818390ae 0x16f403f807d0529)))) (q (q (q (w 0x28c42bc832f0662 0xb1402a419b81e6 0xcac1d782df119e 0x52a0fdc32d00ea) (w 0x884123414b8a92 0x8460fa812883fb 0x91610080c50ddd 0x90213bc1a11271)) (q (w 0x96c0f181210302 0x1fc03e82f704b2 0xd4c06f42a98452 0xcbc1c483318716) (w 0x201a19cc32d00fa 0x544011419b8336 0x1f419783308693 0x24342c24331865a))) (q (q (w 0x6ac21383668717 0x934322896701ea 0xe6442686990bce 0xa7c3fa86610cca) (w 0x118c22d815107fe 0x1f5c190832b065e 0x66c3e483b101ae 0xcc41c443218ea2)) (q (w 0xc843fc8547074e 0xce2190c32d065e 0xe12195c3a90a8e 0x21bc330884d0d32) (w 0x66c196c4210ea2 0x1ff419587f90f92 0x3218642 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1523770),(4,14942159955973048942596),(7,927844339186688157),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(15,69823350931515),(16,1333122667058085893),(17,990908478737612924),(19,139105066270805),(20,21476155457),(21,37783211994021603978772509),(24,17181769943),(25,9445872497403911209004),(35,1425575),(40,125358553669749),(41,1188972292932182020),(42,9664798852),(43,1157564196750581801),(44,90673421238057828436123665),(48,25636626554),(51,25636626491),(53,128657491853376),(54,1924905700249282630647034802247058569367169066872187518982),(56,1450143),(61,572024230133874729),(66,13135131182973301071908),(69,20804231209),(76,1157546064809066653),(78,28186763386),(79,28683330126454147512456834814764752020243250118679),(80,4686036000205347192877),(85,591806370107132173578044407959),(94,1053962173800874068),(104,1153049063056908414),(108,626468994951327847962184548485),(109,12618969115634038399007),(110,12013568058),(111,10604437650),(112,14362591383),(121,2023550),(124,1139548159779242141),(125,703177749821822150881258446868),(126,8523309097),(128,140754468954238),(131,71334187369105191335133341),(133,7971868418978875625020946746196004),(135,66801232054392092378579076),(139,14610226646838981910546),(144,121506639339669),(153,9335106465119698444445),(154,423332202143578285781845620160614044475412),(155,94905178115550791935975447),(157,11807051237433834741785),(162,141304291885153),(165,9445881507353825304774),(166,14966513810),(169,12987070831176964055057),(171,141304223744064),(173,9298208420038216753177),(178,84628386437713650757320721),(181,170426852646931),(182,233662260805736),(186,15033704604),(188,8377244298097395597140238621098022),(190,10773348927049614794756),(193,11843381721201470439484),(202,4686036008454570123324),(203,16980598910),(205,17181565054),(210,68915708495540880294445188),(212,193138594917351635189179219972),(216,102762974726248130400165907),(219,1053962173263740972),(223,495451490052579369),(226,89464347758918368374235141),(228,10920940921525389959173),(230,837764099160416317),(231,26599578030720639184322580),(232,84628386437713650757304337),(234,140204578537530),(240,75566534542408513138040986),(243,14462598659850004201478),(253,15571001551),(254,20804231206),(257,3514709),(264,465517747122530971192527110292),(265,1076457628526428294),(275,37726371516969674292023755677576319172429708574724),(284,23689961504),(290,2631743856840812610365215818222449366070853766),(296,9076770979996205891733),(299,17181745367),(308,2576128492272046993798200480104454),(315,125906632155284),(316,196819359940649),(322,9445872513898734117021),(337,89070240825411),(340,75566018119144492129280172),(342,887298196832829572),(343,109412279795844),(344,950348591616016516),(345,1022406185653944452),(349,1459212463857246212),(350,75566940325728392431321220),(352,11474424316780132057138),(358,55531041824809),(360,21878194247),(361,1753287),(364,9076847545038497530006),(366,9445782428162425847968),(368,972895181216448648),(373,14942340130748496445506),(375,923326993851793540),(380,986377388634980484),(381,1058434982672908420),(383,128657491853447),(386,12544182333624384331796),(388,18858000406),(391,3416421),(392,4382559234806134603776467419316554896158900230),(400,140751381176361),(405,1761487),(406,932314948364329025),(414,14020088505352818630716),(415,2023623),(420,990908478737317921),(427,981902380739747986),(429,13134644785965663854597),(433,12544200349672429617172),(436,102765963355508643740688466),(437,162730472685604),(447,1067470223769706644),(450,12618969115634441052185),(451,12617969311017995755542),(453,12581242475301330321500),(456,1612358492566896681),(473,584378428746855199988344184989),(474,123314344747336099095494722),(475,116559172567189),(489,572011033108226080),(490,14020088509750462349341),(494,38388006895683748948836377),(495,210015244214319),(498,8744815141316982169778),(502,1441205211435065373),(521,1135030266232471708),(523,633901471259307521595970060433),(524,1135036313747824852),(532,572010484828954649),(533,102762974748764479068282905),(534,12913288357382577635358),(540,140203303641304),(541,1008928926708973726),(542,1144037465621479582),(543,571992890763747360),(546,126951304944026010237280321),(549,945892580172120557804403253336),(551,1585320401054588960),(565,2048768509300306193827614299308036),(568,1612345845901213731),(572,128658163130530),(574,2941281),(581,16040935615),(583,11843206029682604687380),(584,1062977070777917636),(599,140753059455191),(601,128452869835063674763231274),(609,8744788135113588580515),(611,423386199433297945),(614,35738154844201),(635,4686036000207494881318),(641,16040935598),(645,9224227824150619857043),(646,495455338007896096),(651,170976809893924),(656,140753059381374),(659,15938536382617843548210),(660,1144042962843959422),(678,89070979162196),(679,27716272150),(680,139105067114622),(690,2576170576490284032236265043787782),(693,35738154917929),(709,1711436585126035516),(711,9224480053770520772786),(712,3547417),(714,1153060607526346940),(715,16040960191),(716,1657385142992019501),(724,9335083946572678275229),(728,120960709206164),(729,77682892722613247452635286),(735,9445746397715736297617),(742,563013731874054180),(743,232759326963785795111649198100),(744,14499438098204019703812),(745,128657491853352),(746,14647012050793696116740),(747,14794766178158820032578),(748,14610172612439680614406),(749,15089733908562725355524),(750,2150158270771006118235230364327970),(751,227054990016537),(752,1004422576154566802),(753,3481897),(754,1441205211435073561),(755,3449113),(756,131403183644834),(757,170980836450340),(759,1450151),(762,3350797),(763,14351918195407746891782),(764,1711436586065633340),(766,14794640053176776130566),(769,15385134060406556999730),(770,7951650389209365051927854758100998),(771,3481959),(772,3481969),(773,15827743316089871466528),(776,35893476559417857741561012497716887612),(777,9224227824150619988131),(778,4584290089683631130798050187018380),(779,13171538285660035973212),(780,103366039601189),(783,3350811),(784,3416349),(785,3547421),(786,1008892082800304153),(793,106389051208817216625811481),(794,16040960174),(796,3547433),(797,3186987),(798,107599010100150317097525289),(800,71032730632416633300484259),(801,767546400845613675959059349508),(802,170430141186073),(803,59380406263849),(805,3449143),(808,3547447),(809,3383611),(810,3416379),(811,3547451),(812,1053962173263609884),(814,77380661420849021530652863),(815,89070240825351),(821,3547457),(822,1153060609606779037),(824,3252549),(826,3252551),(827,59485184133952537023322939729964564486),(828,37783433390985883588984877),(829,14499618272979467206722),(830,14610298737421724516418),(831,95118762942611),(832,8080529691580627828893),(833,15053020595190753755202),(839,2793753),(840,3449173),(842,106390084249006641569333277),(844,3383639),(846,29319919527919615060738073),(847,89070979162191),(849,102762716471831098466869268),(850,113810326306948),(851,9445872502353862033448),(853,774708206148550700),(857,3514721),(858,89070240825384),(861,69827176530024),(862,3449189),(863,563013732344012859),(866,3023207),(868,3449191),(869,1144003375592931454),(872,1026909785281298532),(873,14020097521899197399100),(877,729668911339962396),(878,963859390498111574),(880,309521886338929343361746174002),(881,89070240825408),(882,89070240825368),(883,1134996176338190460),(884,954852191243370580),(885,292766414392336416),(886,13134604256868827963428),(887,463041867043928677747883294852),(889,3416445),(890,544758000333823975430472908932),(895,210015244730462),(896,1720444883153936415),(899,25703735337),(901,21542985787),(902,571992890830970912),(904,1860053724098486331),(908,1157564207824863405),(909,940942028867007175288410374204),(912,1130522268021661844),(914,8449626716386507464867),(916,8032775075259130370905942308388893),(918,125352715067432),(922,139100904849436),(923,986391134744920196),(925,126035128867282862048190484),(933,8191345281055680061597),(934,9224480051571094864050),(935,21542428713),(950,1126004372998037658),(958,25390246427773483714920452),(983,14020088509751603200051),(984,1711436585059000380),(985,959364588775964829),(989,940937193163728710173769506836),(994,2941239),(1004,170428262113321),(1007,2398346977998228660249),(1009,2398342466702019895321),(1011,119311239397460),(1013,1026867448579989545),(1015,139100905013276),(1017,12987512183940916641824),(1043,1031445275444158674),(1044,106389051204313617468227613),(1045,196819561496623),(1046,193138595101796555179694358532),(1047,20804558886),(1048,1612459098283769897),(1049,8301962670360853979270),(1050,102763233088753752615854100),(1051,9445872513899808170197),(1052,2150158270771006118228631549427716),(1053,125908847075538),(1054,3416405),(1055,20804984882),(1056,176477455138841),(1057,3481957),(1059,1261056276323049479),(1060,1445712657742348296),(1061,128658163130533),(1062,3383607),(1063,3210026235790549581849),(1064,93694813530953309426417668),(1065,3383655),(1066,436884901338619929),(1067,3121473),(1068,37783433305407044301848601),(1069,2924865),(1070,209461327659040),(1071,13209264933140642971670),(1072,959370086669648029),(1073,106389051217826065685323808),(1074,1008897032951955500),(1075,114852565098911130903347229),(1076,1441187618846122009),(1077,9076798002144061595846),(1078,69823350931497),(1079,175928370536473),(1080,1612349146718289961),(1081,1657454969026887784),(1082,1612352995411689513),(1083,9224480046622621474994),(1084,102763306790159455309414420),(1085,3137879),(1086,69827175981078),(1087,9076798002144061595798),(1088,1441187618913230873),(1089,106390158035981836896362528),(1090,89070979162136),(1091,1269911),(1092,9335160511064274591922),(1093,3137895),(1094,3383679),(1095,93998668384932987367251990),(1096,107598678076773038303813667),(1097,38388006981260940847939644),(1098,27649384508),(1099,20871389244),(1100,9076770979996407218326),(1101,38386973832963681685807126),(1102,11843246596168608317472),(1103,9335038908376978964628),(1104,9445872513898264363165),(1105,8302007727800892760212),(1106,226503757889568),(1107,1135036313747824796),(1108,2150158270771006118235229424582662),(1109,911156513748529143291366850566),(1110,1058473471150563492),(1111,1031427680707567764),(1112,106390084249003342833516576),(1113,1004422574141300882),(1114,9224480051569819533475),(1115,1044961020786016419),(1117,38387896215219308503695392),(1118,1157541660923265108),(1119,954858789118541908),(1120,9445872513899338105005),(1121,3416365),(1122,35738087694377),(1123,9408839395470833500310),(1124,27649384480),(1125,29924234800717893378031620),(1126,3579091736499086139417),(1128,927846538478362758),(1129,141304223498304),(1130,1044961022799683748),(1131,8302007727798409789597),(1132,20804231190),(1134,1153061709319864540),(1135,14020088509750864994333),(1136,846774598091694228),(1137,139099832082580),(1138,5071112489035516588560464538108038),(1139,71333560175304735051776163),(1140,140204712984792),(1141,7969952814327913545876),(1142,93702671961022300678201365),(1143,1022438076189417620),(1144,1720444884831969367),(1145,138001259675772),(1146,9335025397028340605076),(1147,3300661392034747819765687906686853233099538438),(1148,9445881521098324631742),(1149,9408979025751650787518),(1150,9408767324131020636294),(1151,9298167914030587977789),(1152,9297996750854388424749),(1153,1148557009979408572),(1154,841837009925958029092501790740),(1155,139105066909760),(1156,1062977070778040533),(1157,1711436584052031539),(1159,210015244501043),(1160,11585127268431583133738),(1161,12617996333166656921622),(1162,1135035763589218428),(1163,14020097521899197530172),(1164,631423777755086811763161129138),(1165,1657384043480358929),(1166,14094924830807067263046),(1167,14352044320389790793794),(1168,1013427027301343380),(1169,4612208486566060318761),(1170,990912329042010308),(1172,522476937181208612),(1173,76776124449279852794945568),(1174,37783433390988081605607456),(1175,4612140935320428830745),(1176,162734499242020),(1177,7708197100478817945883887129821220),(1178,1062975419295498403),(1179,25569009724),(1180,102815948374164),(1181,563013729458282541),(1182,20804157481),(1183,10330613578271906013204),(1184,154485746270240),(1185,1044961022799282309),(1186,1130524467179200717),(1187,1031449119036588164),(1188,71334187369106840803901597),(1189,21542354985),(1190,35737483681824),(1191,35738087661600),(1192,572025878931537958),(1193,1333122667326545955),(1194,1157564759190519904),(1195,2941225),(1196,10920940890739064381445),(1197,572025878931537961),(1198,77380587521250845002809429),(1199,140753999012056),(1200,140753999012065),(1201,7221379649562506678158901750562836),(1203,1540282755446382617),(1204,19931865120),(1205,57178564403208),(1206,11843246595068828188704),(1207,1031427680707649684),(1208,3449129),(1209,1157563108783071396),(1210,292766965087674400),(1211,9076770979996205047831),(1212,9076798002144061571095),(1213,9335178522162772295744),(1214,8052849504587476586312412143173638),(1215,126035128795223068785541180),(1216,25994524856629262324645892),(1217,563017030409093156),(1218,9076793500193768792262),(1219,102762974726247580644352020),(1220,56825896815999337094086801),(1221,990910679572963476),(1222,8154447273364238590130),(1223,1153045214162182304),(1224,9445881518899032973502),(1225,141295700672576),(1226,4685950429615417294919),(1227,8449410519962276364451),(1228,1139548710139166760),(1229,7708157486397560741648699153154068),(1230,1148542164492017842),(1231,1612349146718314534),(1232,196821105025062),(1233,990910679707459780),(1234,12544308438262711230531),(1235,1008895386972848156),(1236,4612235521357963960352),(1237,7969952809928256290949),(1238,20804984873),(1239,170427658002457),(1240,170428261982233),(1241,1711436583582261277),(1242,309521885896220999688657412137),(1243,309521886043776930733535469588),(1244,4612122914324849582105),(1245,102763306790157805840179220),(1246,210562315599897),(1247,314470320990737138909272211462),(1248,17114636513),(1249,3246798111352585109512),(1250,4686022493257172000855),(1251,1720545490481430569),(1252,572012684322062377),(1253,2892057),(1255,37783211994021603979001888),(1257,1022435876964696212),(1258,8560320693277451124884),(1259,1769950940862922756),(1260,63778452774953),(1261,84628054184646193965113349),(1262,10805764242),(1263,28186255392),(1264,107601666485343975495213154),(1265,583965419778733641544080756008708475133972),(1266,77380587498732848811556908),(1267,1031443076219551892),(1268,1148541614467629206),(1270,38388006981259838450270240),(1271,117112082825364),(1272,1157548810836099116),(1273,124523639533361798771671076),(1274,9445881521099733975151),(1275,1139548159779446972),(1276,9408979025753060262078),(1277,1950115816007843876),(1278,176478999117928),(1279,1148557008368713906),(1280,59485062424633589274709829473244676100),(1281,103064505173339140929011732),(1282,972894631594852445),(1283,170430141087769),(1284,127558718496931),(1285,20804706326),(1286,1153060609606656188),(1287,1711436585663029308),(1288,140204712763580),(1289,1008923970248548377),(1290,29058670652),(1291,196819964174374),(1292,1112507869512106132),(1293,118780098020886115820675078),(1294,11074142345),(1295,115758927359171785233547332),(1296,1013428677710069917),(1297,1144037465084567750),(1298,106390084249006641368277017),(1299,972894631594532997),(1300,20804083734),(1301,170430141112345),(1302,14020921680629395324969),(1303,17114661089),(1305,1144012722515509374),(1306,1603345246266892324),(1307,195721459179556),(1308,66498890031626627358703748),(1309,1157519670690938924),(1310,1153060609606516829),(1311,139100973129882),(1312,1026909785482362908),(1313,572025879132938300),(1314,12483272827),(1315,14020097521899197136941),(1316,197369720045672),(1317,702630265642000443),(1318,77380661434359819741675732),(1319,66497819940297229112336524),(1320,9445872513899741094076),(1321,15385147574505182167132),(1322,1112518865903722660),(1323,4685909891720541519897),(1324,9445872505652396794013),(1325,972894631594926237),(1326,1661888742619136038),(1327,107599010154195162094927908),(1328,8634089657922559262883),(1329,1711498158918041660),(1330,3210026235790549557273),(1331,1867881),(1334,959364588775956637),(1335,9335119974269313196195),(1338,68623504895654885900923503012672045060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462741,get4 s2462741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d40b983b1131d 0x1fe2190c32100fa 0xc843fe832b065a 0x21d20cdc7c90336) (w 0x135c44985090d8a 0x1fd2190c4f90952 0xf6415a86590132 0x162c38d83c907c2)) (q (w 0x1ff4331830f0de6 0x65440385c70536 0x133c17a82f705da 0x19fc12240998a7e) (w 0x196449481891272 0x1afc001809904e6 0x13b425584cf0a7e 0x1f417b82ed0ffe))) (q (q (w 0x1fc10e872b05ea 0x1f240cd858100ea 0x1a9437789968133 0x19fc1148277018a) (w 0x9cc13386590006 0x1f403a82f705da 0x1d60d0872b05ea 0x8940be80090c55)) (q (w 0x24f40e180210446 0x1984332884d12e2 0x12a40d780750536 0x1fc04c847b008e) (w 0x7a43e487d70e4e 0x1c6409082768013 0x1b243828444808f 0x1db402387ff142e)))) (q (q (q (w 0x3f427c80030ae6 0x1f414b84a9035e 0x17243fe87c900fe 0x2440185c3100e) (w 0x134c32340098336 0xf4c28d86ba808f 0x1d442d08167098a 0x3f400185730552)) (q (w 0x1f2403f807d052e 0x201c2e487fd0012 0x1d6254819b0b86 0x146428f84491351) (w 0x182449e858b0a22 0x198c333884d0de6 0x171c14d87fd0cc2 0x135c2548321100e))) (q (q (w 0x1d4401879f04e2 0x263e4819b0012 0x1d613d89d90f3d 0xa1c32c83e11245) (w 0x1ed42b189b50f3e 0x201c2e387fd00ea 0xbb4234853f1486 0x1f240cd82f505ee)) (q (w 0x1d6254800904c2 0x7ec3a889b90fe9 0x1d43ff87c9095a 0x171c00f880680eb) (w 0x1f240cd80750ffa 0x1d63da800904c2 0x6740d1834f0561 0x1ff42e3880680fb))))) (q (q (q (q (w 0x162c28483e109f2 0x198c33386f30c12 0x1fc440875080ff 0x9ec32c879f09ae) (w 0xbdc176807504fa 0x9843e4819b05ea 0x1c3203ac4a90012 0x1ff440387b502c2)) (q (w 0x17242e1827f0cb2 0x98403a88030516 0xbdc17687c90012 0x2682004c19b05ea) (w 0x9cc4404075835e 0x13541f4858a80ff 0x48626a858a8133 0x1e1a0bec3af13a9))) (q (q (w 0x47c10240098012 0x66e210888e832b 0x102c1fa84070cb1 0x10241fb891483f7) (w 0x2052122c80f0eee 0x13c44fe42a98b62 0xbd6255848085db 0x26ea17bc3a1104d)) (q (w 0xd41bd43218716 0x13a4103432b86f2 0xfe42718528865b 0xcc60048832865f) (w 0x2392040c0090101 0x2447e43398012 0xe2e00488d086cf 0x6200dc0090035)))) (q (q (q (w 0x2400840198012 0xe9600483b28023 0x298206cc00901b1 0x2426143b38012) (w 0x109e0048a6e87d7 0x4ca007c009001d 0xd2c17b40098012 0xb0c248883a8267)) (q (w 0x5360a6838885ef 0x111629b836d092d 0x62224c40700d5 0x22a2240c53d0aea) (w 0x170c40744918416 0x171c40e44c39022 0x255441245058b86 0xfe405e45058a0a))) (q (q (w 0x22822c1c59f09c6 0x5c06f45bd8202 0x105e20b80808be3 0x17ee0228049071d) (w 0xe02190c3d90641 0x139446e45ff858a 0x6c1564601880e 0x18a617f86278032)) (q (w 0x72164c2cb0592 0x18ae00c80110036 0x4400c801b0db9 0x64157886a8c5b) (w 0xfec1cf83b30022 0x193e1a9853c8767 0x101c32dc3f50a51 0xd2c1d08a5a8d0b)))))) (q (q (q (q (q (w 0x4fc04681768d0f 0x18aa344c12b025e 0xfbc1d9468b880e 0x15b42e285b68767) (w 0x1de419787aa8d4b 0xcbe2cf8a0d0b3a 0x18aa362c56d13f1 0x167236bc7a509c6)) (q (w 0x6c36846d98506 0x1b92377c0110032 0x15e4285471b8032 0x15dc21b85c08e4f) (w 0x1d4627084968e57 0x1da62ba85770035 0x1c6e008801b0e35 0x2ba3c1c0350929))) (q (q (w 0x32c15e47878212 0x32447a479b8186 0x27e09b809e8f3f 0x205a09bc1590899) (w 0x16ac2d7855d0842 0x9c40cf87a282b3 0x1b8a3dac8170dba 0x1b623e4c19d0346)) (q (w 0x169c24e46d98ae6 0xac437a449d8a36 0x1bd620f88628b4f 0x18f623484a70c79) (w 0x61a3ebc27b0f51 0xfd422447db8396 0x1e1e1a987868893 0x25ba3e4c7c90481)))) (q (q (q (w 0x67435a47f58512 0x22344e341a38346 0xae424247f9909a 0x1ffe11488888ffb) (w 0x1b4a401c141052d 0x1504369c27310ba 0x1a2e1fa868a900f 0x91a044c08908a1)) (q (w 0x67c1204833841a 0x14ec4bc8248908b 0x64c3fe485d843e 0x2176297885c8ffb) (w 0x267a435c19911cd 0x8544014875835e 0x4240f080189113 0x1c1c2d7488f8462))) (q (q (w 0x1274030470789f2 0x193430381af0952 0x20c224ec64b0e0a 0x12a4030849d1116) (w 0x147c49e464b89f2 0x127624e864b1117 0x26fa088c1470221 0x192e2d785ad0ace)) (q (w 0x15964df85650b55 0xfb2449c1891469 0x9fc00148a18e16 0x233e11281a89173) (w 0x23463d482670f29 0x1b4e0b083e10da5 0x236e0b082730539 0x28a2472c4ad1211))))) (q (q (q (q (w 0x1fe642687f912ee 0x44612c811104b9 0x1222473c6f10b11 0x103a241c4830a2a) (w 0x4ac03481f5021e 0x127438341298252 0x584137829c83eb 0xca419385ae8913)) (q (w 0x4de2128136893b 0x247228ac34d113d 0x16be27c8853111a 0xdaa2f5c5eb1279) (w 0x1f41be436b835e 0x251a03ec2c311d6 0x12b424c8493058e 0x159c20f85ac858f))) (q (q (w 0x103427585a08acf 0x10341fc871a8e0f 0x23d621289be913f 0x26fc32584430a19) (w 0xf5c19a84508c97 0x243633882ba91fb 0x19f248ac04d01ed 0xf9c40345018a02)) (q (w 0x16ac47a85ac900f 0xa162b9828491eb 0x103620683f900d5 0x1aa2edc0d30bb5) (w 0x7d43a1491d89d6 0x164e2c98022924f 0x121e15284870fd1 0x279241ac5131069)))) (q (q (q (w 0x190a4a3c59f0ae6 0x150c3f4495593ae 0x1fa63cc89a50fea 0x6ac0e080e50499) (w 0x1dec108875e81cb 0x200c0a3825d01ca 0x2c42b98209052e 0x51c47e8564828f)) (q (w 0x2c405c82410fd2 0xe7437a849d0452 0xc1415288f4828f 0xe744238363106a) (w 0x67c3c386b48357 0x8a43bd878b0ebe 0x255407281e68383 0x96444381810382))) (q (q (w 0x51c12087e9147e 0x6ac05880b90176 0x211c24e82290ae6 0x113421084510dea) (w 0x4dc2288337073a 0x20f42f389710d66 0x1994334884d111a 0xe7414f86610cc6)) (q (w 0xfc4e140e582ce 0x6aa01dc03d0076 0x1994446883d0bce 0x114437a86610cc6) (w 0x20f441a403d873a 0x269428c806c828f 0x23f427a88f5000e 0x109420f832709fa))))))) (q (q (q (q (q (q (w 0x2d42b485ab1176 0x1acc423803d0172 0x194c446883d0bce 0x198433186650cd2) (w 0xc0b3829f073a 0x25b414f40e581ca 0xe740b38181866e 0x1acc04480f68357)) (q (w 0x22633286690bce 0x121a072c1ab01c9 0x23d40d5c79904ee 0x6aa0e0c51f0a46) (w 0x92406a864b0556 0x15cc2d084c50382 0xf5c1e481670006 0x1c4447a41ab8796))) (q (q (w 0x179c42381ab0ad2 0x1994426888d061e 0xd7c14f86610cc6 0xf5c0b3839d0162) (w 0x70649380e50796 0x3c05f80c50d69 0x1442104c75f0ef6 0x91c2218781037a)) (q (w 0x144c28c85ad11ea 0x13141e583d70356 0xf2400185730b42 0xc3c330888d109a) (w 0x211c33386090cc6 0xe7414f86650bce 0x7d410441ab82ce 0x19942f380f70356)))) (q (q (q (w 0xf6c0b3839d053e 0x88403641ab8006 0x159427a8005000e 0x1c042d583df108e) (w 0x194c44685e7093a 0xe7443786610cca 0xa8a002c56902ce 0x1e3b380bf018a)) (q (w 0xf6c0e080050355 0x249c07283cb07ae 0x1b627c850c800b 0x13140b381ab866e) (w 0xc1e485730b42 0x59c385829e837b 0x8462f389de8383 0x6f214bc16703a2))) (q (q (w 0x249c07280050382 0x147c0da8246800b 0x7d43c088f50aca 0x12744268181026e) (w 0x179c4238661111a 0x1acc47e86f50cca 0xe740b3829f0cd2 0x192c28f89ae81cb)) (q (w 0x21340fa878111ea 0x179c4238661111a 0x1acc47e86f50cca 0xe740b3829f0cd2) (w 0x168426281ab01ca 0x15cc0b380e50792 0x255428f8604826f 0x1e020d5c49d0c86))))) (q (q (q (q (w 0x131432582ab07a6 0x15cc01e83c90b42 0x1bd4330888d0076 0x35433486b311fa) (w 0xe7433285e701e2 0x59c01e403b82ce 0xea01ec6690d66 0x131403641bd8162)) (q (w 0x60419b83c90b42 0x10fa036c29f037a 0x4de09b800302ce 0x12240dec0890079) (w 0x249c09b80048547 0x59c1ce82a2800b 0x22209bc3db0172 0x17542fe83b50176))) (q (q (w 0x40c30d861d0c3e 0x954106817f03a6 0x23640fe80d31222 0x1c042d586f50442) (w 0x2134329888d0d66 0xe7414e86610cd2 0xc2b4826102ce 0x1d9c3b5873504fe)) (q (w 0x21a2044c28b0e1e 0x2e40b3839d037a 0xc044810387b6 0x16493800504fe) (w 0xa7a0dec1f50f19 0x213451442a3891e 0x1600281bc854b 0xc162ae827110b1)))) (q (q (q (w 0x1402193c00f1109 0x89411185ab0baa 0x213432181ab0a3e 0x2ec48a41ab911a) (w 0x19940d585e706bf 0x21ba0d5c39d0cc2 0x243a1b1c6b70cd6 0x7d43c843b590f6)) (q (w 0x392002c00507a7 0x1694002892707b2 0xa5c01e886e800b 0x822072c39d007b) (w 0x8a412080b1007a 0xc1413082670006 0x15040c486d310b2 0x249c1ce83d90aba))) (q (q (w 0x25f408b403d800a 0x1ea412a80d30376 0xa1c11088d903fa 0x21342b487ed0eee) (w 0x1c0433289710ca6 0x9842f28661111a 0x77c10240898112 0x49c1fc8009084e)) (q (w 0xf5c0d5886e8013 0x904058829701ca 0x200400281890452 0x1fb439c83630dea) (w 0xf44938167073a 0x45e110885481cb 0x39649380e50006 0x2c414b803b10dd)))))) (q (q (q (q (q (w 0x140c482290482 0xee0728927073a 0x179c0fe81b901ed 0x21bc3308665109a) (w 0xe740b380050162 0xee493803b0006 0x87c4a5886f124d 0x140c4803b0482)) (q (w 0x1ea409b87768077 0x39613f827b04fa 0x39400181030111 0x179c35988470dea) (w 0x9842f286650cd2 0x59c01e80050076 0x90201dc927073a 0x624114857300da))) (q (q (w 0x1e441ce8167000a 0x16493803b007a 0x249c00281c10005 0xc081875e800b) (w 0x1e4400280e50516 0x1601e89270076 0x1a42998355111d 0x4243448a4f015e)) (q (w 0xf604f88d88077 0x79a036c5db0d05 0x140de408982c6 0x67c0cc86b4800b) (w 0x9fc3eb409f8ef6 0x3de1e8858881cb 0x40e2a0827310cd 0x40a09bc271148d)))) (q (q (q (w 0x574403416390ae 0x223c2bd80188357 0x6ee1f984030373 0x18c19c857d0371) (w 0x293c09581bd80d2 0x70600981090376 0x24e439688930f1d 0xc114820912de)) (q (w 0x1dec143829b04ce 0x19ac18786f3026e 0x6ac38487030ebe 0x15742a0874300c2) (w 0x4aa09bc3d303ea 0x1b420d5c1090376 0x290449c819f0382 0x8a43ba87a7001e))) (q (q (w 0x1dec104893883fb 0xa5c0e0809e852f 0x127a0e0c2290412 0x1a40dc4305905e) (w 0x26b21b1c1bb149e 0x67c49c43df8ca2 0x8241b1809e883f 0x1d7c3bd8287052e)) (q (w 0xfcc1aa874a86c7 0x1d7c14b8363013e 0xa162028284887f 0x110e27183f10cb1) (w 0x131411088b90b39 0x121e0c886470bd6 0x123e20084eb0b45 0x110e2cf84430b39))))) (q (q (q (q (w 0x6920dbc4e5036d 0x4440068017014a 0x13bc25d822904ba 0x7e00f8002801b) (w 0xfc42e941a584fe 0x1b6424784e30b3e 0x32141c5730506 0x16742cf8a0d07e2)) (q (w 0x15cc142828304fe 0x1c3420283488507 0x21a2142c5810ebe 0xd6414283498e16) (w 0x7d41418003124e 0xa1600281370b92 0x3e42478a591331 0x98c3af877b080a))) (q (q (w 0xc142826104ca 0x1409b85c90506 0x137c2e9428383ea 0x1a9c2ce8a0d07e2) (w 0x26f2142c57304fe 0x95c3c580670442 0x17243a182850006 0xa0c0fa8137000a)) (q (w 0x1bc444685aa800b 0x13e4267855d122e 0x2260aa808880cf 0x3e209bc4b708f1) (w 0x2e415141558516 0x11a450f428382ba 0x2e4078428580c2 0x275c124440582ba)))) (q (q (q (w 0x13be1158a6c893b 0x1caa27ac5450d89 0xff434544fd8a92 0x143623a87248a03) (w 0xbda289c3f90b51 0xa040dc42f7895a 0x159613d886a8373 0x6ea2d4c28d0e0d)) (q (w 0x14fc52f41bb8502 0x16b61328a648b57 0x1ff22eac4a710e9 0xa3400445db8a86) (w 0x6ae14081aa8013 0x24ca155c2ab08d5 0x5a40c0446b8a7e 0x6060ee811082d3))) (q (q (w 0xaf22f5c51f0491 0x10122fec0110036 0x61423c43098612 0xfc24f44c18982) (w 0x30c372403f8082 0x14fc03340418196 0x1d1c13b874480cf 0x1c22302c26704e2)) (q (w 0xfdc0dc461b942a 0xec204c4090c3b 0x1a2621385a08c97 0x14441e4833308b5) (w 0xb0449e468b8b16 0x82c2ee42c188d2 0xdc156420b82fe 0x1776007854c806f)))))))) (q (q (q (q (q (q (q (w 0x2202353c42107b9 0x60e29f84cf0306 0x27a362c0d71135 0x1a9c3c546f5869e) (w 0x30415647018f1a 0x1ed2381c3790656 0x3c3d98a21069e 0x1c1e11487a30ee2)) (q (w 0x1ecc064864b0f69 0x9843d18771001e 0x192c00e47098452 0x32447f800f033e) (w 0x1c2e130822910c2 0xe12386c32b1471 0x1912388c19b10f6 0x84407a4387870e))) (q (q (w 0x84630680f081eb 0xdea063c0c70261 0x153413b41318e06 0x143c44703801e) (w 0x1cae43687888e4b 0x35c4268699070d 0x1d2e2a38898870f 0xb2224dc46f0935)) (q (w 0x30c00e47878afa 0x1c4447847b58196 0x9f443047118842 0x1fa62bd874c8faf) (w 0xf1a3ebc2290fad 0x28821c9c393110e 0x1fd61d681550a66 0xe123fec55506f5)))) (q (q (q (w 0x35c0cd8645076a 0x9f413d8760870b 0x16002872a876b 0x1574030472b84c2) (w 0x1662403c88d00c3 0x20843c884ab09f2 0x199c3048661100e 0x60c3d348358542)) (q (w 0x249c0ae883501ca 0x1dda0c1c27b04c2 0x60c1da87750142 0x120a050c26104fa) (w 0x1e4426984ab0322 0x198c18788071042 0x248415a829b0cc2 0x9840f4828f0192))) (q (q (w 0xd2449341838142 0x1e9c1438774851f 0xa6c33186f30bf2 0xa3e2b48261051e) (w 0x1ea414383490eed 0x2840018927051e 0x8f44ea40a18306 0x28411d84ad0762)) (q (w 0x9840d240a18e56 0x17e2050c0a10307 0x129414241a58de6 0x223403083d2850b) (w 0x984312829d0cc2 0x249c130801f04fa 0x1a9c40a401f8142 0x14fc3fc88e680c3))))) (q (q (q (q (w 0x2862ae878d1036 0x95a147c6c5102d 0x60c00f43498b96 0x60e0fa8724803f) (w 0x1e3a2e5c1f50f11 0xf4c033c86d00ce 0x13bc1a681308d4f 0x1dec3af836307fe)) (q (w 0x1c1c06b887d0e2a 0x99c13882730006 0x1b161e9855d124e 0x24c03e80cb00a9) (w 0xb0c17282df0086 0x1b143538043895a 0x7c0c183af05a6 0x214c4ca82788d4f))) (q (q (w 0x27b433084ff09b2 0x59c1ee85e502b2 0x14fc49388130c36 0x35c44b8a2882b3) (w 0x566493815909b3 0x1c040ac80611035 0xa3c40e4061924e 0x1dca030c92700c2)) (q (w 0xe6c38841598e16 0xc38480d702b2 0x1574133827104e6 0x66c1264159924e) (w 0x205c1cd81af01ae 0x1820cdc81d0f22 0xb4c0cd81590086 0xebc3538927003e)))) (q (q (q (w 0xb44ea40438306 0xb7c0498055005e 0x2292017c2c305ca 0x8fc45640558ff2) (w 0x4cc03e84530766 0xd2c2fd84ad04ae 0x1403383a90a8e 0x1d7a002c01f0086)) (q (w 0xd2c510806183ea 0xea400282730306 0x189402a40058086 0x242c41f4055924e) (w 0x106c42686f3071a 0xa741ee86610cc6 0x16c41e480a102ce 0x60c1a585470192))) (q (q (w 0x10c1d48005124e 0x1d7c29f86d280cf 0x19c02a878d0f1e 0x140c1834b0a8e) (w 0xe3202ac0430752 0x9e420d86cf07be 0x27ca033c7751392 0x14fc25384690ff2)) (q (w 0x3c0dc86d08143 0xfdc15a80a10f4e 0x1f5c2d8837d0312 0x19c0648687144e) (w 0xb3c1a583a90a8e 0x16c2033c5a51446 0x1dec343809f0c3a 0x19c3af82970412)))))) (q (q (q (q (q (w 0x99c13882730006 0x16940c1834900aa 0x161e980050086 0xcac1bc82bf0c51) (w 0x14cc2b785710087 0x1561d883fd13ee 0x7e002801f0306 0xbe1d784ad005d)) (q (w 0x19e1cd84210709 0x249c0fa878d0f16 0x16bc33040a1803e 0x1e6a0acca6710de) (w 0x8a43ff819b88ea 0x1d7c45080030ae6 0x279c1a585fb0f3e 0xb3c0fa878d02b2))) (q (q (w 0x2842a3834b1446 0x1400f8183075e 0x220a002c9270b4a 0x6cc416401f8736) (w 0x2861238249036a 0x5663dc827d0ee1 0x60e009800b0dc9 0x1d043a283270e8d)) (q (w 0x1814139827104ce 0x9c448041b38eb6 0x1a40dc41f591a2 0x6f40d5428f949e) (w 0x8a400980bf149e 0x7862bd81e0837b 0x3da193c2ab0909 0xf8c09040f78ac2)))) (q (q (q (w 0x3de2a080f68243 0x1c9c04fc09f052d 0xcae1da875f0f26 0x26942af830b0bad) (w 0x15042c4858b12fe 0xc2e37980f7107a 0x1721a4c5c711f1 0x960f781ed004a)) (q (w 0x17a402ec1850a79 0x142c2dc825906ae 0x3cc0f7c5790d02 0x8a43b087a513e2) (w 0x3144224357876a 0xece2e6832a870b 0x1b0a1e9c3c11165 0x129c31e819113f6))) (q (q (w 0x52e1d3814a87bb 0x20e21efc68f130d 0x15e43df445381ee 0xf6c08c44a78ada) (w 0x12ac0c881c289ff 0x175e00c85fc8b5f 0x25721b2c34506c9 0xa2446045e98516)) (q (w 0x175e17f85d68c0b 0x12fe25f82170a05 0x28342ce84b50bad 0x16e42cf89910c37) (w 0x18a623c853c8c3b 0xcba30ec5c30c39 0xcbe130826304ca 0x1aa451280d50859))))) (q (q (q (q (w 0x213418586b30492 0x158433086630cd2 0xf6442c829d0a3e 0x354248430b82ce) (w 0xc2e002830a885b 0x216414e851f1081 0x286c188449182ce 0x16dc02484168623)) (q (w 0x10cc0a582930522 0x15e41a485c7074e 0x1acc227830a8693 0x105e0b3829d0cd2) (w 0x3dc090803d0b0d 0x194c14d86630de6 0x1e141108895109a 0x1e041a480030ac6))) (q (q (w 0x150400280f306b2 0xf420b878c807b 0x217430c403d8f16 0x116c4268983024a) (w 0xb5c44a878f08c6 0x52c00185631382 0x171c1a484af0866 0x3cc1ac878b0f1a)) (q (w 0x24ec3bd4619800a 0x186413e82870006 0x150401e8395073a 0x1bcc3d78644807b) (w 0xa6c3308663109a 0x10c421f461989ae 0xd8e2a0861906c6 0xc11085df1129)))) (q (q (q (w 0x12443c6436386c6 0xf63af803d06c6 0x6ac39382910661 0x3c1c286dd017e) (w 0x9e20d5c2290e62 0xa1b1c93d0f8a 0x3cc1ac83490ad6 0x92221fc03d000a)) (q (w 0x9428f8247085a 0xd9c26b80830b0e 0x8a40d581ef0f46 0x1cbc2e3800302b2) (w 0x283c48f85f30e62 0x20520acc7e10fee 0x5642b185f91382 0x230c379812101ee))) (q (q (w 0xa6c3308663109a 0x140798359087e 0x88c41c41598a82 0x48407b8021044a) (w 0x1bcc4b8893d141e 0x19843318665109a 0x1ccc14d84a9035e 0x7be2a087e50ff6)) (q (w 0x5640f7839d082d 0x133c35f4159807a 0x27041a487750006 0x1dcc1ce830a83df) (w 0x5643b5877103de 0x150400280f306b2 0x56426c803c82b3 0x4240dd81bc807b))))))) (q (q (q (q (q (q (w 0x3c1c286e702b3 0x20842a189d90f52 0x1e44114827d1382 0x27041b188208377) (w 0x1e442e3814b059e 0x25ac0768986837b 0x128c41083c90a86 0x20f451789c105ba)) (q (w 0x19140a8841b0c92 0x6f440b884f098e 0x1e440dd87bf0442 0xf43c840ed8b8e) (w 0xb76424829883df 0x35427d804f11ed 0x20c416e82250446 0x6bc254893d1452))) (q (q (w 0x9340b288ce8617 0x36e06b864501b6 0x213442989710615 0x59614e86610cca) (w 0x3b440e816703de 0xf43bb87ed0e72 0x1d845088442807b 0x1dd2076c5c50e6a)) (q (w 0x3b43af89c1059a 0x1401385c50bd2 0x95c31641ef807a 0x4406e8167109e) (w 0x167426f85d70c56 0x19b41fc828b141a 0xb3600280f3004e 0x16dc334841b0c15)))) (q (q (q (w 0x59c1ce84b5053a 0xb3440d86ef082f 0xf241458a0d0b3a 0x3cc013866d07f2) (w 0x105c2e942cd800a 0xf2400280270f1a 0x140138486882f 0x16dc1ce87f2885b)) (q (w 0x1824359850909e2 0x59c2f286670cd2 0x105c255842d0dae 0xfe426280f3059a) (w 0x19b42ce8a0d0792 0xf400280270516 0x5060a08294859b 0xf40f785c30599))) (q (q (w 0x25c4185875e807b 0x1984332884d10a6 0x18943878767053a 0xe4a01ec1ef007a) (w 0xa720f7c351086e 0x16c050416382c6 0x9fc51e8986859b 0x14942154393907a)) (q (w 0x58c0a38662882f 0x1e440a3c3e7053a 0x57405c8146885b 0x56c517443f807a) (w 0x10fe01e843f0887 0x124611080d70611 0x1674231827f0281 0x1a9410d863505ae))))) (q (q (q (q (w 0xe9c0a584af11f6 0x16720a0c5c70866 0x9fc35285bb0b2e 0x12442e780030836) (w 0x3cc05c815d01ae 0xd0c00280270b8e 0x1f840b2878a8297 0x5040a581658e5e)) (q (w 0x9c079803d02ba 0xa0a5c005087e 0x124428c860f0726 0x2e406b8309080a) (w 0x241210dc005004e 0x20f4184c0b90a82 0x158c0b143938c1e 0xd640ad83490006))) (q (q (w 0x3cc1ca843902ca 0x5740a58399000a 0x9c0a0415b807a 0xf40ae816502b6) (w 0x14079814b0732 0x56e1ef893e8297 0xa242ce8a0d0dad 0x227414e41638f4a)) (q (w 0x29d21efc3db02cb 0x198402685230446 0x179414182dd129a 0x12a40d783db02d2) (w 0x10b440087ed103a 0x1360ae80b9028e 0x1e340b184871035 0x106c21b83df02c7)))) (q (q (q (w 0x9c2e18a4d04ae 0xf40ae8359009a 0x1360a5800501e6 0xb7433080eb0549) (w 0x1e3425481af0532 0xf40ae804d073a 0x106c0b2404d8296 0x86a075c5c3149a)) (q (w 0x14409881d0a0a 0x250449f421b9426 0xf6c075815d102e 0x1407983590436) (w 0x52c0268a13028e 0xf601e815d0172 0x1bcc124851f0bf1 0x1363308663109a))) (q (q (w 0x222075ca150d85 0x20f4188824d036a 0x1a6c11282230ca2 0x259c26385cf0d42) (w 0x22606b83990686 0x34c15b8a0f08a5 0x224423f85db0de6 0x133c0758663009a)) (q (w 0x1fc4402873d0536 0x14a2075c03d000a 0x167c24784e307e2 0x9c144859d028f) (w 0x27643d580eb104a 0x3cc4b0882308d2 0x208a075c005007a 0x1e4c075854312c2)))))) (q (q (q (q (q (w 0x1407984af0946 0x6bc18240eb807a 0x19ec33982d10952 0x1bcc0908a0f01ee) (w 0x1984331884d10a6 0x14142a087930536 0x143f8880501d6 0x3ae1c18441007a)) (q (w 0x1e4c07584d91031 0xc2a075c03d000a 0x214c42687f10e7a 0xa7433289710cc2) (w 0x3ac40f879302ce 0x261a01ec005007a 0x106431440eb9406 0x824007803b06a6))) (q (q (w 0x8a43af877b013e 0x4863bd82970342 0x52e3af81c10ef5 0x2ec33081a90a9d) (w 0xcc42df80808353 0xa4414980150836 0xd5c3ce86ab0112 0xd643d187170f32)) (q (w 0x9c41398541000a 0x110401e82670006 0x117c1e4873a836b 0xa8c20d864902a2) (w 0xe6406b80891452 0x6ac003869f0cbe 0x2fc06281b5001e 0x62412080b10762)))) (q (q (q (w 0x7f40a585c71252 0x150413882731382 0x99c001822904c2 0x5b43264007807a) (w 0x35c20d8a290b6e 0x1c3c3b587710112 0x90405880070ece 0x7f426789290312)) (q (w 0xd240a589c10946 0x9841ac85c7145e 0x15e413882730a82 0xc114800501e6) (w 0x482003c03d04ce 0x2802044c0f30af2 0x28a44dd88ed105e 0xd7c42881af0952))) (q (q (w 0x214c41e85e712e2 0x19843318665109a 0xe741ec816910de 0x1e643ce81670243) (w 0x5b601e827111fe 0x4241a981e10c51 0x269c00e82770357 0x8a41c2800f0af2)) (q (w 0x6ae00781aa836b 0x2534331851f14a5 0x6ac36884cf10de 0x150401e826104ae) (w 0x59c007800501e6 0xabc16f41c187b2 0x2c413b85530356 0xccc1b089bb056a))))) (q (q (q (q (w 0xd7c458844f10a2 0x213441e85e70d66 0x198433186650cd2 0xf640e0816910de) (w 0xe140da8167073a 0x9cc2a08261001e 0x140798579007a 0x5b6114816d0752)) (q (w 0x1d9c3b586250241 0xf4139816d0ee6 0x9cc13083590112 0x99c001800504e2) (w 0x2322044c007007a 0x155c17182cf070e 0xd540dc831505c2 0x38404b8091015e))) (q (q (w 0xa4c1b381670252 0x1e2c1c281090076 0xa5c104832b0f1a 0x1c543af877b013e) (w 0x9cc130800506b2 0x99c001822904e2 0x1c0448a13007a 0x108c05a81a88077)) (q (w 0x5a434e80eb10de 0x2460b383d901ae 0x23fc3d187990f3a 0x284c01e82710a82) (w 0x6242e68864816b 0x9cc2a089a71272 0xf405a800f04e2 0x161428d82f481d7)))) (q (q (q (w 0x62440a84cf0243 0x1b74058867f04ee 0x113c42880db1376 0x179c35989a506be) (w 0x1a6441e830f0de6 0x198c3328669109a 0xf640b4886f0cc2 0x3c1c280eb02ce)) (q (w 0x8a42a0803d04c2 0x1dc205ac0b51426 0x1dcc3b3876b0122 0xf41398541016a) (w 0x1c044803b1426 0x1e01e82670006 0xee0dd84430eed 0x71c111804f1401))) (q (q (w 0x12a44a68a29105e 0x25c41af8089835e 0x199442688530bce 0xe743c8886f0cc2) (w 0x200401d881d02ce 0x215440e403b8fda 0x27d2048c791037a 0x150c16085d50ab6)) (q (w 0x4ec2e389c11042 0x213420d86070cc2 0xd0c32284c70c9a 0x8843c88091102e) (w 0x1c079803b0006 0x10dc1c64007800a 0x8e4226403b86a2 0x106c0b18167073a))))))))) (q (q (q (q (q (q (q (q (w 0x186c2eb85b709be 0x167450880f30452 0x167c1fc80f90792 0x14013803d04c2) (w 0x2932048c0070b86 0x19a4359844d0836 0x1b5c0b3839d053e 0xd64048800304c6)) (q (w 0x16741e48a1101e6 0x170c2cf83f901f2 0x14013803d04c2 0x138c2eb4091800e) (w 0x28444e083f1001a 0x8a42e1859d0b3e 0xee431a85b6816b 0x187414880b50822))) (q (q (w 0x284407983590452 0x9842e1859d0b3e 0x140038027007a 0xbb42db40b58122) (w 0x189425583b9053e 0x3b43af87750cb2 0x98c13288c109c6 0x28440798003039a)) (q (w 0x170c2ce84c50b3e 0x1c013803d04c2 0x1e05a8091000a 0xa4412c82170b81) (w 0x4bc046812a8123 0x36e1f58496816b 0xf5c1e5835d064d 0x9cc133876281d7)))) (q (q (q (w 0x142c444825c81db 0x200c1d940f98212 0x2bc09f817700e6 0x4a441180f90a66) (w 0x4240ac82770312 0xe1436580bf0cfe 0x150413887ab001e 0xf41308359104a)) (q (w 0x1408a82290e7e 0x20140444073800e 0x1984429884d0fe2 0x19942f3835f12e2) (w 0x2be3c98089853e 0x1c40f8167073a 0x1cc0138155000a 0x51c36c4073800a))) (q (q (w 0x1eac47982610b92 0x1de4139882504de 0x14003803d00e6 0xe740ae80ae81f3) (w 0x1cc3bc80f9103e 0x222039c007000a 0xcbc282839d02ce 0x99c4128793004e)) (q (w 0x1c01e80730f82 0x11ac3c7403d800a 0x6240d1830f0de6 0xa843eb834f0cc6) (w 0xeb413884a31442 0x1dec26b85c701a2 0xf43c487910f1a 0x177c3c540738b4a))))) (q (q (q (q (w 0xffc14e85b10cc2 0x1e243c680c90442 0x1cc00181f5007a 0x32416d838080e7) (w 0xeb42e384650ab2 0x3cc3c4878d07fe 0x169401e807302a2 0xa440f1825c80e7)) (q (w 0xd3c39381090fd2 0x9f42bc81a3033a 0x1e2a044c7d70452 0xf2428f85b10c8a) (w 0x136c29f858b0b0e 0x169407980890f1e 0x8b415640898192 0xb242ba874d0456))) (q (q (w 0x16c41be83f70596 0x1c543c583a30696 0x2be06485a501e6 0x161c1e4853f0551) (w 0x136c3c740f98b16 0x158c32280af01f2 0x32404480030442 0x198c42686f30f12)) (q (w 0x59c138829d0cc2 0x1cc3bd8791007a 0x19b4205878880e7 0xf4039856d0b86) (w 0x1bcc2f5858680e7 0xa743308663109a 0x162a094ca0b0113 0x4be26b85e510ae)))) (q (q (q (w 0x39c12182cd0235 0xb3c1e7844d093e 0xb6444c88ab0836 0xd2c25180cf01aa) (w 0x14c24e85ec81cf 0x3c4223811b00b6 0x246c0ae826f01de 0x198442684a50a22)) (q (w 0x19942f386630c42 0x1794333860909a6 0x734427405384de 0x35c094405b8006) (w 0x128c34584330f16 0x1e342e380d1075a 0x1bcc304858b07c2 0x19843318667109a))) (q (q (w 0xf43c484d71102 0x1dec137815d0b4a 0x502068c0730ebe 0x3be2b685a501e6) (w 0x28415a851908fd 0x14c05880b706fa 0x134c234891b01ce 0x182435982570f1e)) (q (w 0x21344298621061e 0x198433186670cd2 0x128c077878d0bca 0x1e141d1834b11d2) (w 0xf43c487130f02 0x9bc0ae85a501e6 0x186c2db40538b86 0x18741fa82930876)))))) (q (q (q (q (q (w 0x9fc11489f70b3e 0x170c2b685a501e6 0x1e44029878b00b6 0x1d7c3bd815d01a2) (w 0x14e039803d0f12 0x16e13783e1025d 0x1ce46f885711b5 0x2032050c2c9092d)) (q (w 0xf43c440b7899e 0x97c0ed850281a3 0x11e2073c57909fa 0x21dc07382930be2) (w 0x105401d83bf0e6e 0xdf44538315058a 0x3cc1d185fb0b62 0x39e2bc834b0b4a))) (q (q (w 0x3be14082310c95 0x4a6114819b04ed 0x32451080ef013d 0x140a09dc1e9022a) (w 0x10cc2db8091097a 0x15e42d280f30b8e 0x37c01d40918452 0x77430981110526)) (q (w 0x9ec2bc80c30f36 0x4ec04880e70452 0xe8c1a5853d0252 0x15e438a85a501e6) (w 0x602048c22904f6 0x1f5c061879b10ee 0x9ec0d082770252 0x52c07740df8452)))) (q (q (q (w 0x7a408a80c9013e 0x1cb4044409f84f6 0x27c3af815d04e6 0x35c06f878f0a7e) (w 0x3cc02980910f16 0x1e4438a80d10b4a 0x132410540918af2 0xf842c5824709aa)) (q (w 0x1d7c129825501fe 0x2bc42686530de6 0x59c14e86610cc6 0x14c0f489c10f1a) (w 0x158c13387810f0a 0x88406883830f22 0x1e3204fc0910006 0xa743af81671442))) (q (q (w 0x17e437e866b10d2 0x158c133809f0f1e 0xe8c3c880910006 0x228a04fc0d10696) (w 0x7a41d688d70dea 0x16b43c540af8192 0x39e0488003013e 0x1e3407380af0ebd)) (q (w 0x191442686610bca 0x99c06880530442 0x1e2c3c880910006 0x160c2ce4091813e) (w 0x174a04fc28d0b52 0x16742cf84e307ea 0xa242e1856d1422 0xf402980910f12))))) (q (q (q (q (w 0x2be2bb83c680a7 0x1dfa068c8b50bad 0x39e3e887970322 0x1e5a094c4db08d5) (w 0x30c49c413b800a 0x30606080ee8283 0x13e425481af10bd 0x1672077c853109a)) (q (w 0xe8c4d1414791a6 0x5562b9859e8297 0x151c3e680d701dd 0x85412d40ef81e6) (w 0x14c423981e503c6 0x58e0cb897a82b3 0x168c2cf8571084d 0xbc19f895e82d3))) (q (q (w 0xa242ce416d875e 0xf43ae41818ada 0x24fa0cdc0051022 0x13cc24d419d8172) (w 0x94c0d387da8347 0x88432b8651048e 0x34c11188f68353 0x20bc415883101aa)) (q (w 0x214c4b88a29048e 0x12a43308665109a 0x96425f85b881a7 0x1bcc4cd41ab8af2) (w 0xe320dac541107a 0x1f342a383410752 0x6e406780f08373 0x1a5420d860f0172)))) (q (q (q (w 0xc240af839d0d5e 0xf9c2a081b50856 0x17a0dcc0b9073a 0x187c082800109ae) (w 0xc1c2af86830bea 0x162c2c48139010e 0x13fc08d89b301ee 0x1a5c34886230dee)) (q (w 0x1abc22886950372 0x15043e387c3036a 0x57c1ce83e70172 0x157c26585848003) (w 0x135c13a858a80bf 0x3de2bd8786810f 0x96a082c27d0ec9 0x8ac470411b814a))) (q (q (w 0x1d9413680008273 0x6e61c9819c836b 0x7a0adc15b0f99 0x194412541bb8d62) (w 0x146421541bd8a4e 0x183c426883d0496 0xd0c06b819d0c1a 0x706271891c833b)) (q (w 0x6f623481af0379 0x76e27484e100d5 0x137c11f84490701 0x78e161890911aa) (w 0x14dc23984491075 0x12820f1c4ad03c6 0x1e4a0d6c4fb035a 0xc3424141e580a6))))))) (q (q (q (q (q (q (w 0x175a0f8c4dd03e2 0x7d628a837b0a5a 0x6415682b106f1 0x7f617f801b0022) (w 0x10a104c23d00a9 0x1e5a105c53708ee 0x57449542158382 0x1fd43c9875d0ef2)) (q (w 0x61a02ac7d500aa 0x1e410c85a70476 0xd3c29d88ef052a 0xff41c082c506f6) (w 0x12ec2cf827f0756 0x12d42db84350b72 0xafc29d81f5106e 0xeac1bd852d0702))) (q (q (w 0x82402a85c507fa 0xafc3134055832e 0x28c4ee41f5858a 0x15d42c785b88413) (w 0x8662b68902842f 0x127a043c3e1010d 0x178210dc1af0952 0x64409442258782)) (q (w 0xac2094c6f3061e 0x36e29b834f01b6 0x5f2118c3eb1269 0x198c14d417d895a) (w 0x8e613881298252 0x36a032c065018d 0x6ea063c34d06e2 0x16042c940db8d22)))) (q (q (q (w 0x90e1ed86328377 0x1612123c4d70a21 0x4ba124c561079a 0x1eea097c2710792) (w 0x48212ac3d9099e 0x1d42090c6fb0d82 0xd9212fc1a108e6 0x1144f4426387a2)) (q (w 0xf438f42838092 0xeb40c1c6e90306 0x5741398088851b 0x35c2a686db052b) (w 0xc3728939000e 0x24a435f86ab0312 0x1b74267853f07ba 0x2c00286cb0506))) (q (q (w 0x1e0d780150026 0x15445f803d0dc9 0x1dc03780070dce 0x1ad44af86d100f2) (w 0x1436585c701e6 0x2c00a80130dc6 0x540058013051a 0x2c0098182800f)) (q (w 0x59c3724055802a 0x2c0098007003a 0xe8c3a5406f802a 0x34a022c049008a) (w 0xe443780f5009e 0x1b941cd80d70e46 0x1bc0d780450dba 0x154003801d0d6a))))) (q (q (q (q (w 0x1b8c00980150016 0x1e00a800b0026 0x862005c14d071d 0x1ba42d389ff046e) (w 0xac415986e3007a 0x3cc2fe4013800e 0x9fc0aa4015800e 0xbec0ea80148073)) (q (w 0x8d436582ef05f2 0xe8c0054015800e 0x5740e780148017 0xdf4058854d0db6) (w 0x2c36e80d7055a 0xf4374800501e6 0xebc00382af0562 0x248a022c03d0dd2))) (q (q (w 0x28e41be80150792 0xac41568045072a 0x1b2c048803d0dd2 0x560038581000a) (w 0x5429f802f0da1 0x56157803d0dd2 0x2c0fd85ad0db9 0xbec15780dd0026)) (q (w 0x27fc079803d0dd2 0xacc15880150dce 0x4e00380050d96 0xb4423840158dca) (w 0x1260038080808b 0x84a02ac0070671 0x1c1b3406f800e 0x1e6003838a80ef)))) (q (q (q (w 0x43a040c00705dd 0x1c15840d3800e 0x3d600382fa81bb 0xab2087c00705f1) (w 0x1c15e414d800e 0x60e003879a82ab 0xb1a03ec00700f9 0x1c38641cf800e)) (q (w 0x4c6003813083ab 0xda06fc00701bd 0x1c0fa4037800e 0x1e00380c683eb) (w 0x5c0ee800f0221 0x6bc28b893c802f 0x7ee26f88dc818f 0x1d5a109c5010085))) (q (q (w 0xfd411bc80b007a 0x864508859d0dae 0x40440f81e90512 0x1f3c0028505103a) (w 0x8de11b87ce8507 0xa146c28b0b79 0x16741fa800d0dd6 0x1e9408082191422)) (q (w 0x189440f878d0506 0x8dc3ab881d051a 0xa5e3e780050a0a 0xa3431286eb0f19) (w 0x142828757103a 0xa5c13f80030f9e 0x207414187a5046e 0xf40b6880a846f)))))) (q (q (q (q (q (w 0x1428282370eae 0x22dc3da42378f9e 0x12b4161837d047e 0xb4c01742838696) (w 0x1b2141c3af0506 0x1ec404c804d0392 0x1994379897107aa 0x1894139829d0cc6)) (q (w 0x1fec0bd84ef0ee6 0x8dc29f87330fca 0xf24015406d8956 0x3040ea87730c4a) (w 0x24e40cf801d069e 0x1afc001806d0f6a 0x8dc26787cf0a7e 0x1e9447f8128803b))) (q (q (w 0x1e343e784ab003a 0x206c11b8581075e 0x724486401d8506 0x1bcc4b8847f0e52) (w 0x198c33283e9061e 0x133c29f8881139e 0xf43e7402b84e6 0x1aea00ec01d1016)) (q (w 0x1b62ae84a909ae 0x176200ec01d0ead 0x2664be81c7009e 0x30605a80550255) (w 0x196a094c0cb083d 0x4ae506859f09c6 0x84a11bc3b10039 0x84e299856f0ae2)))) (q (q (q (w 0x72141c3ab0039 0x172400e42978b8e 0xa961d3801c8533 0x72154c5c50039) (w 0x5c400e42ad87fa 0xabe1ff801c82e3 0x72158c33b0039 0x100c00e42b38802)) (q (w 0xafe1fd801c857b 0x72163c4330039 0x115c00e42c98862 0xb3622a801c8597) (w 0x7216dc4590039 0xfbc00e42dd873e 0xb8e1f8801c85c3 0x72176c3f30039))) (q (q (w 0x5bc00e42ef885e 0xbe622d801c82df 0x7217dc45f0039 0x117400e42ff88c2) (w 0x76231801c860f 0x10ea185c4410825 0x110421e430d8882 0x5d622081748623)) (q (w 0x1042193c441081d 0x110420a432b8882 0x5de2208176865f 0x17a109c2830425) (w 0x9c42f2405f8a7e 0x6b625481ac8663 0x167a090c4cf0241 0x84e1098339855a))))) (q (q (q (q (w 0x143a19dc2c70b6d 0xc9419181af14ba 0xc8e3c284a90652 0x25e17d809705f1) (w 0xf1c064813d02e5 0xb8417d837b012e 0x1e5a04bc577069a 0x225209ec745007a)) (q (w 0x8840b9c2530ca6 0x16843ad82670ac6 0x25240e581270ed2 0x1d741438201040e) (w 0x3c3a38199000a 0xf406280bf0dca 0x2bc21b875485f7 0x1d64160801b0686))) (q (q (w 0x61c4cb853708ee 0x7cc08f80690bde 0x158c2a082210e86 0x5ca08fc00f0e8e) (w 0x158c13382210396 0x814093811e82e7 0x1d1c002875d02e6 0x19b208fc03d001e)) (q (w 0x1d6c2b685c30012 0x143ae8287023e 0xf4372822b0332 0x47e17d80c5017e) (w 0x1afa0b9c1d90091 0x3c3a38541098a 0xf406280bf0dca 0x2410c411f823e)))) (q (q (q (w 0x1d740cc811f0eb6 0x31401e80050dca 0x47e09e8287017e 0x5ce038809502e5) (w 0x6ec48383a5020e 0x5a42d0856f0ae2 0x3c0cc82870012 0x6ee05f80c50dc6)) (q (w 0x83c10280630439 0x73a031c64103be 0x1f4c26787d10332 0x2fc06286e30376) (w 0x41c00d41bb898a 0x41e23a84c108ee 0x58a0ddc3590375 0x240b482990852))) (q (q (w 0x1eb40cc8749050e 0x2fc06286e3001e 0x81c0b9820482c7 0xf1429e41698246) (w 0x35c0de41738786 0xd0c3bf87490442 0x58c3e985630a86 0x1b8c00787ad0fa2)) (q (w 0x18520b1c0bf018a 0x5bc0b8804903b2 0x7ce2a083208397 0x3ca0e5c1230395) (w 0x4d2103c7ad01fa 0x88406b824b01fa 0x4b40fc8187034e 0xbb40e5820702e6)))))))) (q (q (q (q (q (q (w 0x1f4c2a0856303e6 0x58c23a8513039e 0xa1c08a80b10686 0x1eb411581990e92) (w 0x2fc06286e3001e 0x1eb209ac1bb0efe 0x26743ea800f01fa 0x2fc06286e30456)) (q (w 0x160401141638f9a 0xf1c27681948047 0x58c29884750982 0x3143718199050e) (w 0xd4417e82f1017e 0x8c3e682ef05da 0x314371800f05da 0x8a0b1c77f017e))) (q (q (w 0x1252004c00f0012 0xd6c3e88475095a 0x1f640e881e70ba2 0x192430786bd1362) (w 0x161439d82b50dee 0xf640f98347136e 0x243e985410ac6 0x2c41ac8163073a)) (q (w 0x5ec3e187490e3a 0x1b8c00787ad0332 0x6ec3bf80bf018a 0x278a011c323026a) (w 0x1bec23a84950aae 0x26dc2c284ed056a 0x158c1ec854702d2 0x1eb405887d30a82)))) (q (q (q (w 0x58e1ce8151001e 0x2542a3805d03fd 0x15c41e3814302ee 0xbf4178874902c6) (w 0x474091812506a2 0xf1c29881ca80bb 0x49408e805d05de 0x4d43e683510046)) (q (w 0x1b8c1158199050e 0x8e0dd80bf018a 0x16e202ec0fd0fa9 0x14c402e85c10596) (w 0x1e403781cb0a56 0x5c402481d903fe 0x8ac0cc828702de 0x314371800f0f5a))) (q (q (w 0x126091877f017e 0x1f341d480ef13c5 0xd041a186f10df6 0x158c1ec81f30b0a) (w 0x5a40e087d30a82 0x1dfc00787ad0162 0xa1c024839d02a2 0x31437181990e92)) (q (w 0x12601181bb017e 0x11dc0ff85ef030d 0x49c15e806b03be 0x1c4089812c80bb) (w 0x1c611082c080df 0x11dc25c853d0682 0x76c3e8800f0f5a 0xbfc2aa8306812b))))) (q (q (q (q (w 0xc7c189812d044a 0x1dfc00780950036 0xe94034806e812b 0x1a600782870036) (w 0x1a40ef80630401 0x1741038095020e 0x1eb42b185410456 0xd6400487d30046)) (q (w 0x664007877f0092 0xa1c05f80c50dc6 0x1f441ad85d080bb 0x74411886bd03ce) (w 0xad437b89b10fb2 0x16141a386490c1e 0xf640f9873b136e 0x15042b1805d073a))) (q (q (w 0x8c02480090fa6 0x1c7405883590376 0x6640bd87c30e92 0x314371800f0f5a) (w 0x47c191877f017e 0x4400a4009827a 0x1ac00c801b0023 0x8e07e877e8037)) (q (w 0xc2a88049800a 0xc8c416405d8ae6 0x1a619188ca80c7 0x19f2037c3230bb1) (w 0xc8c2fb40958646 0x41e191891e817f 0x42a089c32305d5 0xc8c113410b8646)))) (q (q (q (w 0x47e19188a8823b 0x19da091c3230c85 0xc8c50041258646 0x4b619182aa824f) (w 0x3aa09ac3231071 0xc8c01540eb8646 0x26619180988057 0x2520a1c23712bd)) (q (w 0x1dfa04ac2bb0ce2 0xb842944163800a 0xb844134169857e 0xf04188416f869a) (w 0xb8c159801a82e3 0x15f408680c082e7 0x4361c286e88183 0x8a42a680c1051e))) (q (q (w 0x1b62007c00f0502 0x16ea0bbc80f0986 0x18120bdc549058e 0x2941e941878202) (w 0x1fa0cac70304ee 0x1d4c05b82f510b6 0x90429e818908ce 0x1dbc1e980a5015a)) (q (w 0x9ec084810c815b 0x138c05e410d8452 0x69e407859d141a 0x1e243e5810d0159) (w 0x203411480170a8a 0x15e41e081a700a2 0x2042056c19504f6 0x15cc0d3410d8b96)))))) (q (q (q (q (q (w 0x4320cac27b101e 0x1440840ad815a 0x6ee2a68988834f 0xe542c5895f016d) (w 0xf8433181650de6 0x1dbc46d827302c2 0x77403b85b50376 0x4342bc825d0eda)) (q (w 0x1f2c20d822904f6 0xee44a34165815a 0x93c0f4880f032a 0x17340f241cb84f6) (w 0x203402887530312 0xc2c18d87031292 0x16043e583b9064e 0x15e43b680790b4a))) (q (q (w 0x72c086816504f6 0x3c0ba41d9815a 0x5960e5816503b2 0x13440681a10659) (w 0x2343a980d7053a 0x15405e880900f2 0x15e416482c70eda 0x8a413d80ad03c2)) (q (w 0x3c3b7827302a2 0x72c3e58165059a 0x1d4a007c7cb034e 0xa6c330884d1456) (w 0x6ec3b7878904e6 0x1db400b880900ee 0x4342bc82c9058e 0x1f2c0e58165001e)))) (q (q (q (w 0x3e114827b015a 0xa6c26784ab13f9 0x42401481ba809b 0x9cc36f876f0cd6) (w 0x9ec05b804d0a12 0x34a014c80d0956 0x6540bb821903ee 0x6643748029101e)) (q (w 0x13c42d2819f0342 0x15e42dd80770b6e 0x9ec3e58789001e 0x27f443740298a8a) (w 0x5dc10c84c505c6 0x13c42d2880f032a 0x1d4c00785790b6e 0x1562a2827b0f96))) (q (q (w 0x12ac02a82730099 0x3c2bc85b709e2 0x1dbc2a287cb0f12 0x8a401482410bba) (w 0x35c3f3404d84f6 0x2c429083950546 0x9042ee876f02ba 0x156114827b0ea6)) (q (w 0x214c02a84a31061 0x9cc14e8661109a 0x1344068187101e 0x1d4c2ee876f02ba) (w 0x1f2c27880290482 0x9ec2a287890b6e 0x15e42d2800f0452 0x13b2007c7cb034e))))) (q (q (q (w 0x16da014c2f105fa 0x99c266404d8a06 0x3c3db82210f96 0x253c3c440558f12) (w 0x57c00787b70f96 0xa242cf82e30ea6 0x2f42b8809f0ede 0x15440784eb09c6)) (q (w 0x60402a880e801f 0xe22007c10d001e 0x99c2b54055858e 0x3c32387a080f3) (w 0x203400787a109a6 0x9fc2ce408d8f12 0x49a056c05d013f 0x214c4b8824d0042))) (w 0x88c3308665109a 0x253443780830a46 0x59c25481af00ee 0x43))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782510914148618087931929),(1,1523770),(2,1040449),(3,69218862436267560658968708),(4,86321662697516),(5,9076766475297066893458),(6,5071189253408354293524805956501660),(7,140751716851796),(8,8634058123375895789633),(9,729663412841750553),(10,89070240825409),(11,75565907353110007013286051),(12,128657491853459),(13,15705260236),(14,9445732883617782431840),(15,106390158035981836828803097),(16,631407153142949707761118945305),(17,8523350075),(18,6085386449600359395946432357957648),(19,139105066270805),(20,138554371768539),(21,170158465473180467244431175441680603258905),(23,15369674950),(24,17181769943),(25,9445872497403911209004),(27,108312969625746),(28,140754468700347),(29,9408947483511224983702),(30,5704785945),(31,196819561496583),(32,117108861214744),(33,8634067138275356352722),(34,13209336987434938056739),(35,6778363945),(36,1040443),(38,77380661420849021530652846),(40,125358553669749),(41,140192094945305),(42,77078097771412606093410400),(43,1157564196750581801),(44,90673421238057828436123665),(45,4612122903328390881305),(46,16980599013),(47,1711436585059000412),(48,10470023196),(49,19948973277232295430979588),(50,66498779238551853317988485),(51,69825498636313),(52,3652860692343604428804),(53,128657491853376),(54,69827377340457),(55,1783450743219552262),(56,4501528027072746184745),(57,4612208489314839388189),(58,196821105025065),(59,140200551866512),(60,68723839295529),(61,572024230133874729),(62,1031443076219371668),(63,1441220604597608473),(64,112710814679172),(66,13135131182973301071908),(67,1711436584387452957),(68,37783211994006760236253206),(69,20804231209),(70,140752790913108),(72,1148556447806980121),(74,32039855012065095621033988),(75,77380661294733387349270624),(76,402911603737089282573536062488709102190598),(78,28186763386),(79,1153060609606910139),(80,71335257464938191491080356),(85,591806370107132173578044407959),(86,1153060608667328699),(87,9408839397670125191322),(90,8117414155484147122321),(91,1026937271662518356),(95,1751925545827958790),(96,66499000599488435621961876),(99,3355779108),(104,75566940505898769697882275),(105,8154447272264659714180),(108,76473265985269511482540165),(109,103065612032041606598361113),(110,116009349562500),(111,9224480048271486050477),(112,14362591383),(114,103916399198252),(115,125355868815397),(117,3969690553638714943402758307590014266570227716),(118,837755300987019325),(119,1860122440085348377),(121,2023550),(122,129203489095812),(123,1130529414847176891),(124,7707880214426309588247161948782652),(125,703177749821822150881258446868),(126,8523309097),(128,140754468954238),(129,14020088513048594620445),(130,103916398706716),(131,1751958535203815490),(133,973128469113632278444939690020),(134,17047388244),(135,120407396073604),(136,619035913036677177452637946002),(137,1824016129241743426),(139,436884901942599705),(141,75564874335441879278198931),(142,4605269960567587193850556039166883531438735364),(143,262470491963644309505084358662),(144,129359674907256837367996452),(145,93694186215554013735288836),(146,7261375016351628054584509337829382),(148,117110539133061),(149,5192925808548567131842517453348990),(150,30529029805961730265759748),(151,8154023883863719518233),(152,8117540287063797285021),(153,125908847091925),(154,262470491963644302907209203716),(155,130307430572194),(156,103365704179860),(157,11543765036),(158,11543420972),(160,959369536578289811),(161,140753999011936),(162,141304291885153),(163,9335178530958865072192),(165,120960709206212),(166,108312768168068),(169,12987070831176964055057),(170,9224480020230516654212),(171,141304223744064),(172,567045151469744803127403757722),(173,4340722886590417388353963061092372),(177,1040424),(180,9371999953267587006560),(181,170426852646931),(182,17181745365),(183,1031444725688344672),(184,1144036911503073377),(185,139103926198368),(188,8377244298097395597140238621098022),(189,9445881521097653338208),(190,125908376912020),(192,1153061709319864493),(193,9224480039473044013205),(195,1153060608197107838),(203,16980598910),(205,17047388225),(206,3579060210199028801561),(209,196819762872390),(210,1878069772278341692),(212,1072124384897727114808887050299),(213,77380661402803833608298674),(214,196817279377449),(216,102762974726248130400165907),(217,1135033004541321240),(218,47152719087884862596014105),(219,76473302901284455144849452),(220,4612122915425703141401),(222,36876517597779936141451286),(223,495451490052579369),(224,1139541012483776576),(226,89464347758918368374235141),(228,10920940921525389959173),(230,837764099160416317),(231,129757741351058),(232,84628386437713650757304337),(234,990910679573217442),(237,1067479020399337536),(241,1139536614303375424),(242,69273594953753),(247,77078245480475933974126790),(248,881503981245039526145455136804),(250,128657491927237),(253,9445881522748263276764),(254,8634067138275356352716),(257,3514709),(260,10805764245),(261,8375812721243422630051),(264,15200513451097743081492),(265,1153060607123488864),(266,1139541012482883628),(267,77380661402828574096343218),(268,140204712886460),(269,196819158614057),(280,8449590678241492107427),(283,1777760),(284,4612154448318334083113),(289,106389051190801168848887833),(290,9298212976966775767068),(291,1657393389329055789),(292,14020088509751603503195),(296,9076770979996205891733),(298,940937193163697187725156982804),(299,17181745367),(303,129207985799341),(305,102763306875729497698246676),(308,2576128492272046993798200480104454),(315,125906632155284),(316,196819359940649),(321,14564368480),(322,4686022497655688306756),(326,1153060607123234942),(327,66498963701488990584733843),(330,37783211994006758155821078),(331,17249067104),(332,17249050720),(337,3246919708542524112916),(338,14564384864),(340,141304359002208),(342,139103053717600),(343,121510330343520),(344,14027432032),(345,139103053652064),(349,1459212463857246212),(351,121510330736736),(355,140202699579488),(356,140202699612256),(360,21878194247),(361,1753287),(364,9076847545038497530006),(365,141302076940384),(366,119311441764448),(368,121510733455456),(369,139103053766752),(379,129757741809877),(380,9445732885817342951520),(383,9445732885816805687392),(386,1612459097880838182),(388,12544348967910376710169),(390,1004422578033639521),(391,3416421),(405,8154442781860312612961),(407,9298154428527721807969),(408,11806479210458210738201),(412,9445872513898264363104),(413,77380661420849021799030880),(414,14020088505352818630716),(415,2023623),(433,55530035232809),(436,102765963355508643740688466),(437,19864559652),(447,1067470223769706644),(450,846774598091645061),(456,1612358492566896681),(474,103916398542876),(475,116559172567189),(489,122606016749714),(494,563005481778749478),(498,8744815141316982169778),(501,1067479020399337635),(502,1441205211435065373),(516,8154420250116200046739),(518,1139539363417530432),(523,102762974748764476987908121),(531,1139541012483776675),(546,8707894648615906992292),(548,1139539363417989184),(549,945892580172120557804403253336),(574,2941281),(576,631423777312360461390694465683),(577,13134568226422339960868),(580,1441205211434950685),(581,16040935615),(595,140204577882170),(601,128452869835063674763231274),(607,1958059),(608,15302680747),(609,1157541660923494484),(614,35738154844201),(631,117109599527069),(634,140204713033918),(635,4686036000207494881318),(641,16040935598),(646,1031441426414936227),(656,140753059381374),(679,27716272150),(690,1062952328209211555),(691,210015244525659),(709,1711436585126035516),(712,3547417),(714,1153060607526346940),(716,1657385142992019501),(725,13134644787616005259300),(726,391848905668796441),(727,1333121018059104294),(728,120960709206164),(729,77682892722613247452635286),(742,563013731874054180),(744,14499438098204019703812),(746,196819964174377),(747,9224480051020600803506),(749,107598235323386772274356229),(750,842268248611397716),(753,3481897),(754,1441205211435073561),(764,1711436586065633340),(767,990910679572709509),(768,9445881522747860492493),(769,15385134060406556999730),(772,3481969),(776,35893476559417857741561012497716887612),(779,13171538285660035973212),(781,633901773896685379813031510194),(784,3416349),(785,3547421),(788,75566940577966259743113378),(796,3547433),(797,3186987),(802,170430141186073),(803,59380406263849),(807,9224480046622352752787),(808,3547447),(810,3416379),(814,77380661420849021530652863),(826,3252551),(828,37783433390985883588984877),(831,95118762942611),(834,9372085528807870210174),(836,76473782453573927482794147),(840,3449173),(844,3383639),(849,102762716471831098466869268),(857,3514721),(862,3449189),(863,563013732344012859),(868,3449191),(869,1144003375592931454),(880,309521886338929343361746174002),(881,89070240825408),(885,292766414392336416),(886,13134604256868827963428),(887,1053967671761666148),(889,3416445),(895,210015244730462),(908,1157564207824863405),(909,128657491853336),(912,1130522268021661844),(922,139100904849436),(925,126035128867282862048190484),(935,21542428713),(948,140204578537635),(958,25390246427773483714920452),(961,8560320698771720806533),(985,959364588775964829),(996,8449455560355388473408),(1003,117110539059357),(1007,2398346977998228660249),(1009,2398342466702019895321),(1013,1026867448579989545),(1015,139100905013276),(1022,1157546064809181332),(1023,1139545960823275707),(1043,1031445275444158674),(1044,106389051204313617468227613),(1045,196819561496623),(1047,20804558886),(1049,170431751798831),(1054,3416405),(1057,3481957),(1061,128658163130533),(1062,3383607),(1063,3210026235790549581849),(1065,3383655),(1073,106389051217826065685323808),(1080,1612349146718289961),(1081,1657454969026887784),(1083,9224480046622621474994),(1084,102763306790159455309414420),(1086,69827175981078),(1087,9076798002144061595798),(1091,1269911),(1093,20804755497),(1096,107598678076773038303813667),(1103,1139539363417530392),(1106,226503757889568),(1109,911156513748529143291366850566),(1111,1031427680707567764),(1115,1044961020786016419),(1118,1157541660923265108),(1120,9445872513899338105005),(1121,3416365),(1122,35738087694377),(1123,9408839395470833500310),(1126,3579091736499086139417),(1130,1044961022799683748),(1133,1441220606745387037),(1137,139099832082580),(1138,129757741859029),(1141,7969952814327913545876),(1155,139105066909760),(1161,12617996333166656921622),(1164,631423777755086811763161129138),(1165,1657384043480358929),(1169,4612208486566060318761),(1170,990912329042010308),(1171,1040408),(1172,522476937181208612),(1174,37783433390988081605607456),(1175,4612140935320428830745),(1176,162734499242020),(1179,25569009724),(1180,102815948374164),(1182,20804157481),(1183,10330613578271906013204),(1185,1044961022799282309),(1186,1130524467179200717),(1191,35738087661600),(1192,572025878931537958),(1193,1333122667326545955),(1195,2941225),(1196,10920940890739064381445),(1197,572025878931537961),(1199,140753999012056),(1201,7221379649562506678158901750562836),(1204,19931865120),(1207,1031427680707649684),(1208,3449129),(1209,1157563108783071396),(1210,292766965087674400),(1216,25994524856629262324645892),(1218,9076793500193768792262),(1219,102762974726247580644352020),(1221,990910679572963476),(1222,8154447273364238590130),(1224,9445881518899032973502),(1225,141295700672576),(1226,4685950429615417294919),(1232,196821105025062),(1237,7969952809928256290949),(1240,170428261982233),(1241,1711436583582261277),(1245,102763306790157805840179220),(1250,4686022493257172000855),(1253,2892057),(1255,37783211994021603979001888),(1257,1022435876964696212),(1260,63778452774953),(1261,84628054184646193965113349),(1264,107601666485343975495213154),(1265,583965419778733641544080756008708475133972),(1267,1031443076219551892),(1271,117112082825364),(1278,176478999117928),(1282,972894631594852445),(1283,170430141087769),(1284,127558718496931),(1286,1153060609606656188),(1287,1711436585663029308),(1288,140204712763580),(1292,1112507869512106132),(1294,11074142345),(1300,20804083734),(1301,170430141112345),(1302,14020921680629395324969),(1305,1144012722515509374),(1306,1603345246266892324),(1307,195721459179556),(1309,1157519670690938924),(1314,12483272827),(1316,197369720045672),(1317,702630265642000443),(1320,9445872513899741094076),(1322,1112518865903722660),(1323,4685909891720541519897),(1329,1711498158918041660),(1331,1867881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f4407805b0edd 0x8a401081ab04fe 0x1e843ee88c50f6e 0x3cc3c48811001e) (w 0x50c3a987cb000a 0x1f2c046800501e6 0x106c19982f8801f 0x8627c86ff0a0e)) (q (w 0xb1c02dc2a50711 0x15dc4c281ee8107 0x2f6156859a811b 0x28ca027c04f038d) (w 0x97c1bb896f0272 0xa2406c85a10d0a 0x3660d0805d09ce 0x194098834f0d95))) (q (q (w 0x196143828309de 0x192093c1670eb9 0x66c0ae8779055e 0x1960a881270eba) (w 0x1672093c1930389 0x4d2095c1010256 0x146c23f85db056e 0x17e02f88910b0a)) (q (w 0x1bc03186750089 0x193a022c0d701aa 0x9fc3d6406f845a 0x29e053811a8263) (w 0x372082c1050f59 0x9a08dc34f058a 0xd3c06e4027800a 0xd2c2a4805482a3)))) (q (q (q (w 0xee4186405585ba 0x20644d0881482cb 0x20419781fc82eb 0x1dda0bbc0f5021e) (w 0x4dc29e41958e6a 0x4ee09d8a3a834f 0x820ddc3f51249 0x1b241e486d50e0a)) (q (w 0x157403a895110a6 0x860d784cf0956 0x7162db814f02c9 0x1e9a0e5c34b0105) (w 0xa5c09e87a102da 0x7663cb80050f56 0x1e542d885ad0f45 0xce413f823d0e6a))) (q (q (w 0x1eac14b8101055a 0x143a2813d0f42 0x62449441df8f2e 0x1d840f3c7d703c3) (w 0x1afc06b8003052a 0x1dec29f813d0f42 0x76426787970e8a 0x2d20f7c1df0f52)) (q (w 0xed403b82af0192 0x221c14a817b0ec2 0xc1c68579019e 0x1e8c35f82c70696) (w 0xa0c07984cf03de 0xa5c3a2813d0f42 0x14fc3cb80050f56 0x2d60ec81df0f52))))) (q (q (q (q (w 0x17920bdc4df036d 0x1e540e681b78e9e 0x16741fa817b001a 0x1eac05a82191422) (w 0x1e84146877b0202 0x1e5c0028745027a 0x2d2006c5810276 0x1d143cb877b022e)) (q (w 0x160400680e50f2a 0x3962ae89c4801b 0x86a09dc4a90721 0xbc47282cf08ce) (w 0x162c26284cf0f4e 0x198433188530de6 0x1ea413983e100fe 0x4f43d080b5001a))) (q (q (w 0x5ee3a287970ef6 0xebc0be823b00f9 0x1d840e6c0c900fb 0x76609e87a102f6) (w 0x133c49781e70005 0x1d840ec87a70a7e 0x4f43d0877b02f6 0x2d400687a90f2e)) (q (w 0x1742cf400d8e8a 0x4f61f186a2816b 0x16dc2dc814f0619 0x11d4117853c82f7) (w 0x77e154860083b3 0x5ba0b8c14902e1 0xb741bd416f8506 0x52418641e78696)))) (q (q (q (w 0xb14065837c8293 0x15cc02e87bc83df 0x7de2b78a5083e7 0x6a2021c3af0085) (w 0xd1409a41a98ad2 0xce20fcc361068e 0x13dc01041ff84fe 0x92402f4201835e)) (q (w 0x20f418786f30362 0x114514405f87b2 0x18c4415804f024e 0x12a40d786490d8e) (w 0x29242ea404588d2 0x83e49b858a840f 0xa6c28f81a50cc5 0x75c01241a5899a))) (q (q (w 0x21343798a2c804b 0xc1210dc6610cc6 0x161210ec84d10a6 0x3c2112c3d90a82) (w 0x57c05c82431396 0x204087832e81e3 0x205429f80728103 0x59c4278771102e)) (q (w 0x99c1328244844f 0x8ee113875a845f 0xcbc17e83bd0c51 0x2041a7837d062a) (w 0x1d6429f89228103 0x1e4a122c75b0e86 0x1984426893d0122 0x9140b38221053a)))))) (q (q (q (q (q (w 0x8840634245800a 0x31e12282670f22 0x133c2b1853f0c2d 0x1dfc3e884ab0b56) (w 0x102400180c70fa6 0x5441be82b5029a 0x8cc2a585550102 0x67c0cc81a1047e)) (q (w 0x22aa0a6c3c90312 0x2c408c80fb01fe 0x9b40af831513de 0x1f0c38e8765065e) (w 0x182437e86230956 0xf2429f85850df2 0x1d243e984cf0ac6 0x1b8c2aa81ee81ff))) (q (q (w 0x9e208cc4ef0cfe 0x24fc3e6808d059e 0x1842046c7490162 0x3fc1d7808d08d2) (w 0x53408c876504da 0x214c25581450a8a 0x161437e85910de2 0x133c2b183c90a7e)) (q (w 0x2cc096408d8fa6 0x88449f86e11052 0xe6c0af830113b6 0x1f343b2832f04c2) (w 0xd341b787b30482 0x23429d83410696 0x1bf437d85910d66 0xf2429f84cf0b0a)))) (q (q (q (w 0x158c3a4871d029a 0x76c222408d8fa6 0x30c0e740ff869a 0x43a08cc1db02fa) (w 0x12b406188d508ea 0x4641d781ef02fa 0x53404687d101fe 0x7740698016811b)) (q (w 0x24e409485790306 0x1dfa07fc22904f6 0x151407f8003011a 0x1d0a046c14d028a) (w 0x1d0a048c08d0122 0x1e43ad405380a6 0x1407980ff0006 0x43e048814d011a))) (q (q (w 0xfb208cc6f314c5 0x43a096c2670436 0x3fc0018091022e 0x23400280f3029a) (w 0xc6c18e8204811b 0x5dc0ee80d3065e 0x24e4094814106ea 0x24dc2c4409184f6)) (q (w 0x1732069c2670ac6 0x3fc006410f8a7e 0x34c0c481910006 0x5b43ac853f021e) (w 0x1d74079875b0792 0x392069c743000a 0x17446040e5899e 0x43e255820681ff))))) (q (q (q (q (w 0x5364268a2b102d 0x86427a81c50671 0x281c40c417d8b86 0x3cc0d7828902fa) (w 0x65c023800d02fb 0x13c40d789a1109a 0x26020e2c8530baa 0x5ac4948193031a)) (q (w 0x127c153803f109a 0x6bc42984ab08d2 0x28a406b853f099e 0xf4007403f909a) (w 0x340be87cd031b 0x2134023856d0b86 0x6bc4d0847b02ea 0x5d642985d509e2))) (q (q (w 0x35c0ba803f102d 0x18c27d850882eb 0x13c29f84cf1122 0x13e0d784ab024e) (w 0x71c074829f0f99 0x18bc0d786610956 0x1f32031c0d702ea 0x3a62a380f3000a)) (q (w 0x1f42093c03d0eb1 0x20340bac759007a 0x64e046800c82fb 0x81e41180050fa1) (w 0x6b2119c9270eb9 0x4942378269132a 0xcdc19a8421084a 0x236a092c4a909f2)))) (q (q (q (w 0x91613983e10436 0x9cc267853f139d 0x1425685208493 0x93c04682f6849f) (w 0x1314002875d0b02 0x21c00683e10b16 0x58415086630de6 0x1262046c74904e6)) (q (w 0x68413b84ad06d2 0x26cc08180030a3a 0x162c262883d0a82 0x1bcc043800d07c2) (w 0x9cc0b082a10cc6 0x1d4c1d7808c8207 0x32046c7490206 0x684006410384be))) (q (q (w 0xb8c159871a8343 0x150c4ec8742849f 0xa6411b895f0eb2 0x97e3a4800501e6) (w 0x2f426286470e85 0xa6412f87530202 0x9a63ac8749000a 0x7ec24681bb0e35)) (q (w 0x2f4290826903be 0x97c3a982ad0506 0x1d2400281010eba 0x138c12740bd8532) (w 0xa640c082890432 0x343a480050eba 0xa2400640bd817a 0x77e2e182328377))))))) (q (q (q (q (q (q (w 0x12fc48c81490b81 0x9720a4c25b04b2 0x7ee11487ff0982 0x1bba119c22b115d) (w 0x28342ce898d07ca 0x93e13f82290072 0x702118c2310019 0xa240c0859f05c6)) (q (w 0x16340f581c28383 0x195437985e304a6 0x6bc49e86490c9a 0x7ae13585630442) (w 0xb742a482c70719 0x94e3e587cd0696 0x3207fc0ff0019 0x35c16842598aca))) (q (q (w 0x19cc417824d093e 0x5ac0c7818b0ba2 0x152419d416b835e 0x63e143800c8317) (w 0x320cfc19f0019 0x9ec00641998332 0x97e274800c84b7 0x32102c2050019)) (q (w 0x138c00641dd83ba 0x9ae471800c84d3 0x3213dc9390019 0x19fc00642818e32) (w 0xa26286800c850f 0x3214ac4ef0019 0x109c006429d87d6 0xaa64b7800c854f)))) (q (q (q (w 0x3213bc2770019 0x37c00642ab870a 0xace204800c81bf 0x32073c1e901cd) (w 0x50400641398272 0xaf6344800c8283 0x320acc1e902b1 0x1c00641db83b6)) (q (w 0x5e00b800c800f 0x32094c1290019 0xa3c00640d981b2 0x4ae095800c83d3) (w 0x320c3c1870019 0x194006428f8bba 0x6060c0800c80cb 0x32048c0910019))) (q (q (w 0x6bc0ce400d8382 0xb060d089728383 0xb0410384cf021d 0xc6c1bc42c189f2) (w 0x5bc27642cb862e 0xb0425c82cb00d6 0xa0c00285330efe 0x96c0ee82048583)) (q (w 0x7f42bf83170632 0x7f6299837903aa 0xb0600282c10f95 0x1e4c07b80790f81) (w 0x40c0b440f79326 0x17e441180f706f2 0x1fc14186630de6 0x264c3ae881104e6))))) (q (q (q (q (w 0x156c29982c10ef2 0x324141837a81ef 0xdc1204169855e 0xa5429d834f0702) (w 0x63c0b482af0192 0x66401b41698506 0xa7614e84928597 0x14ec29b81a90fa9)) (q (w 0x1d7442788188353 0x6a4166c00500ca 0x81c2fc81a98dfa 0x154c2b1811b053a) (w 0x90413d82610006 0x14dc14183810596 0xd2c1a7834d0a76 0x158c0d485868237))) (q (q (w 0x77408841a98332 0x133c0d441dd84b6 0x99c525429d8a7e 0x81c0ee8003053a) (w 0x60c1b881990462 0xd3c1a6853b02d2 0x6a400142318696 0x14ec09c81dd04c2)) (q (w 0xb34045877e8353 0x9842c586f1109a 0x67c09482410006 0x133c29f81a902a2) (w 0xdb42eb8103040e 0x8c408d83c9057e 0x14ec1a6834f0696 0x1e43c9408b82d2)))) (q (q (q (w 0x40e14c8005104a 0x40c011c0230fa9 0x46e1ac819a8207 0x81c23384ab0055) (w 0x3dc04580df0a7a 0x20440b487790eba 0x20943f880650452 0x143c980f30532)) (q (w 0x3de08d81030006 0x1bc408dc85300e9 0x133c0eec5850353 0xf9c2a0855d0efe) (w 0x2a43c180dc8463 0x15f40ed40dd8a6e 0x2720edc53d0926 0x12a427c88710d92))) (q (q (w 0x81c06e81db08ce 0x8fc3b283b70462 0x15743bf82290012 0x7a204ec3590faa) (w 0xf241f387650182 0x67c26786e303ba 0x9dc13d8139040e 0x15042a9854b013a)) (q (w 0xc3bf825b0452 0x1f4c3ea855d0206 0x1dfa04ec29901ee 0xad414240c18352) (w 0x3042c283c906f2 0x37c10384cf0a7e 0xa0c2a582c10116 0x1f4c2ae809d0f96)))))) (q (q (q (q (q (w 0x40c00180f70faa 0x84103408b8532 0x1dfc3ea808b12be 0x6ec10940218506) (w 0x22c01087d3013b 0x15bc13481468043 0x3060dd803302e6 0x8dc100895f040d)) (q (w 0x1f5406087d30efe 0x8601087cb0116 0x8407480d710f9 0x1dfc06087d30aba) (w 0x8604587d50e92 0x11a4015809d1049 0x1fc4032895f040e 0xd643ae879301e6))) (q (q (w 0x148425181690ef2 0x14045819b0506 0x17340ba40218042 0x15043a181890342) (w 0x9cc107402b8eb6 0x9ec004874107ce 0x1d2426786bf0006 0xae015875b0a82)) (q (w 0x1d0414d83e70435 0x1e400182770012 0x1d2401587590366 0x20a015c75b0e86) (w 0x13c416785b70a66 0xa5c2a285d504f2 0x13c1264083858e 0x194431c86d5061e)))) (q (q (q (w 0x20c36786c710a6 0x15144af4083835e 0x22e1528021052e 0x5d2027c04f0495) (w 0x1f0c010808b0106 0x6f2041c03d0efe 0x27610f8229148a 0x1ae2060c03f0d19)) (q (w 0x62451b80dd807e 0xc243b280090482 0x257c0ba809d0182 0x1f341a180d7046e) (w 0x1f4c3bf85410106 0xa5c2a2802b007a 0x158c038402b8042 0x14cc1a680170006))) (q (q (w 0x342038c53f0682 0xde417082bf0ed2 0x32c06186e300e2 0x62415a88eb046a) (w 0x128c2a28a3708fe 0x169414b82830a42 0x133c29f877f0042 0x1dfc3a480dd08d2)) (q (w 0x20e4af87d080e3 0x8414b854500e2 0x67c0a840718506 0x16341a08a04813b) (w 0x8842b1826d0c06 0x3c03887d28183 0x1c601082970056 0x57429f84cf1259))))) (q (q (q (q (w 0x158c3aa8771102a 0x205413981a481a3 0x140a06ec78b0ee2 0xd2c0c588c70156) (w 0xa4c14880dd058e 0x8a42bc80df0356 0x3c14181690a8a 0x1c401082970056)) (q (w 0x231c10489ee8157 0xd2c16b82d5003a 0x151406881cb058e 0x169414b82830a42) (w 0x22c03c878a803b 0x2ac00180ed003a 0xa5c015800f02d2 0x14a00ec0710042))) (q (q (w 0x1c4010808b80f2 0x19142fc87588157 0x1984331884d0de6 0x25a068c2210536) (w 0x35c3ac40978592 0x21341878a29146e 0x3761b5862f0c62 0x5c0c182410312)) (q (w 0xc114857901be 0x14c2a2801d0156 0x3c141809700e2 0x7601082970056) (w 0x1541b5814d0c5d 0xdf412082d50312 0x4a400b818302a2 0x169429085450452)))) (q (q (q (w 0xa0c04b807100a6 0x8414b802b001e 0x25d202ac01d0eb6 0x154001809784ca) (w 0x5a43bb815d00a6 0x8414b802b001e 0x156038801d0eb6 0x57402a8097094d)) (q (w 0x14c00e875b0eee 0xac007816900e2 0x3200ec021052e 0x40419c80bd031a) (w 0x8414b85a5003a 0x8842668052801b 0x34130825b0006 0xfc378401d8042))) (q (q (w 0x257c3e884cf0b1a 0x1dfc2a082970a8a 0x1d942b183e7046e 0x3c00e87490fa6) (w 0x6ec1308021052e 0x3412d8003031e 0x33c06b8252803b 0x133c4f080c08057)) (q (w 0x1bcc187853f08d2 0x92c3248083007f 0x1dfc110802b035e 0xd643a487d30eca) (w 0xa0c29084a30a8a 0x22c015c5a5052e 0x6ec0c7825b0006 0x156010801d001a)))))))) (q (q (q (q (q (q (q (w 0x14c02a87df0eb5 0x63c12d80030056 0x7400682610376 0x1e40ca40558042) (w 0xc015805300aa 0x340dd818f04b6 0x17fa006c021003a 0x14ec29981510306)) (q (w 0x213a00ec3af03aa 0x14dc3fe402184ce 0x15603c80028057 0x1543bb82650475) (w 0x23c10240558006 0x44403b802904b2 0x8f402980550292 0x11d40cc80c90186))) (q (q (w 0x64c0158183030a 0x14079800d0b86 0x221c05740298a62 0x14dc10584370076) (w 0x60c014803b8746 0x342e181930056 0xa6298800501e6 0x60410c83f5054d)) (q (w 0xa441e9804c8057 0x3402a814904ba 0x11dc23a80c90186 0x8f40158053030a) (w 0x14c400280f30306 0x874452404d8052 0x59c001822f035e 0x299c0698091059e)))) (q (q (q (w 0xac026803b0016 0x11d423b823d00a6 0x30c06481830332 0x14dc2988359001a) (w 0x2e00280f30052 0xcbc06382b30005 0x53c18685b10792 0x85c07a84bd0b6e)) (q (w 0x6240cf82f305fa 0xaa409c82411096 0xa429b8531001a 0xae005800501e6) (w 0xc5419782d51309 0x16c41d189d30ab2 0x89c3a1404d81e6 0x4b2038c00300aa))) (q (q (w 0xbc038407787c2 0x134169825b04c2 0xa4005802b031e 0x4da015c00d000a) (w 0xac0c0818704d6 0x2e00280290016 0x28441fa82690bad 0x15b42e181810432)) (q (w 0x120400a40298376 0xcbc14a82ab02a2 0x3cc014800b001a 0x15dc43b402b800a) (w 0xcbc0c7802a809b 0x134014800d0636 0xae00280f30016 0x175c1a584b502f5))))) (q (q (q (q (w 0x6400840798a7a 0x4603c85750ed2 0x98412d818f00e1 0xac18b814b04be) (w 0xa4005804d0022 0x1e6006800501e6 0x20e09c809d0481 0x22e02980c900a9)) (q (w 0x14cc0418183002e 0xac18b814b04be 0xa4005804d0022 0x1e4006800501e6) (w 0xdfc2bc808a80f3 0xc5c0a580790a7a 0x34015801104be 0x3cc005804d0052))) (q (q (w 0x45c0694011800a 0xc0068055128a 0x1da414480c90af2 0x30c065801500a6) (w 0x641d787208057 0x4e4120819f002a 0x15d402680290056 0x14079800b0a7a)) (q (w 0xcbc18a837c8033 0x1c2015c5b10746 0xac130853d0af2 0x2c0268019031e) (w 0x3400280f30052 0x1c60d080a08057 0x64038823d0055 0x2c026853d0aea)))) (q (q (q (w 0x46008800501e6 0x96c094801702a1 0x32404140198a66 0x257c02a402b831e) (w 0x64029802b075e 0xa400680110696 0x14079800b009a 0xb4c01780548023)) (q (w 0x140798029001a 0x15d40fa405580a6 0x1341a5814b0a7a 0x15e400c853c80e3) (w 0x64c038805480f3 0x1e400680290022 0x14079800b009a 0x32401587fc8017))) (q (q (w 0x3cc01481930016 0x2e008800d000a 0x14ec00a83af03dd 0x2c008c22b045a) (w 0x32c0cf89aa8017 0x6244b4836a8057 0x9ac009822d0482 0xac3c981df00ca)) (q (w 0x14005812b075e 0x714330404d8376 0x221c0b8829f071a 0x344a7800303f6) (w 0x1e4c0ef806501e6 0x81c09583af032e 0x2c00281bb01b2 0xd341b782bc80ab)))))) (q (q (q (q (q (w 0x13406186cb00aa 0x6ec1d781970056 0xa026c00b000a 0xd2c00c88190042) (w 0x2094032853b069a 0x2c002875d009a 0x1d740db800c8033 0x13441282670f26)) (q (w 0x20202ac0050016 0x4c0ea80c30566 0x13407981a10332 0x2c002875d001a) (w 0x7f2032c1290032 0x24436580170af6 0x4a403287d70282 0x13400680550006))) (q (q (w 0x1b2a00bc00b000a 0x14115822d03de 0xaa4162808080ab 0xef429e818313a6) (w 0x15400b81d507ee 0x3cc005804d0032 0x1de200bc00d000a 0x209400b8295048a)) (q (w 0x143c9800d009a 0x1e4a00bc3af0016 0x341f08005025a 0x96c0c780030ef2) (w 0x2c0268825002e 0xc011800b800a 0x7c4e5893e802f 0xb54128401982be)))) (q (q (q (w 0x3a42ac834b06f2 0x5141d780190f9a 0x1f543a487d307c2 0x9ec04887650162) (w 0x2c00680170fae 0x16c41e4895a802f 0x3943e6401f847e 0x1f4c103877f003e)) (q (w 0x684005800d0faa 0x15540154017802e 0x6ec20389070b3a 0x2c00b83f5042a) (w 0x28a41c68062803f 0x7ec328888702e2 0x3f403a80030d9e 0x58c006874902a2))) (q (q (w 0x78c103854b0faa 0x101c483859d0aaa 0x2c1fa82150376 0x14f200fc01f002e) (w 0x9ac115847706de 0x241c2ce854b003e 0xfd42038449042a 0x7e00b81bb0016)) (q (w 0x8e17e856f0579 0x8c15e85330085 0x131427c810e8047 0x58c01185710b42) (w 0xcc14082070faa 0x2c00b81bb003e 0x14cc0c180828047 0x152c2aa802303aa))))) (q (q (q (q (w 0x2c0dd801f0066 0x8d44c54023802e 0x7c01985550046 0x5e00580170376) (w 0x1612003c007104d 0x183c42686f31116 0x1c200fc3e10c1a 0x7c49f87cd0076)) (q (w 0x1c3e8853f099e 0x1f4c11f87650efe 0x8d41d781770e92 0x2c406580c30192) (w 0x8642a2800b001a 0x4e400e4007802e 0x1e00380170a8a 0x1f4c2d5830f0089))) (q (q (w 0x1f4411684ab0052 0x15140c481a1006e 0x1c743e18749056a 0x112200ec00b002e) (w 0x7e2e1818104d2 0x904116802b0dc5 0x2c1b9877f003a 0x7a00ec139000e)) (q (w 0x27ba00fc0170016 0x27ba011c01d0a76 0x7600e80230106 0x257c3e8803f0089) (w 0xc290877f0946 0x1d9404881930fa6 0x1f0c38e823f003e 0x7406483750e92)))) (q (q (q (w 0x1694005800d000e 0x8f4003c0170a8a 0x8840d7804e802f 0x21343bf87c30e92) (w 0x1af437e86390de2 0x17e437c86090dee 0x158c00b807d0fa2 0x1f4c130825b0006)) (q (w 0x1e00580070376 0x63c3e980010ec9 0x250a005c2610376 0x1b8c00bc539095a) (w 0x4e4120801d845a 0x1d2400387cb0016 0x33c108401f801a 0x6743e682d902f2))) (q (q (w 0x2e40af8469035e 0x85420683b90eca 0x154c019859d04d2 0x8e255839d0aae) (w 0x1d9405c803102b5 0x16741e48269081a 0x15c014c5430066 0xae110877f0046)) (q (w 0x133c02f86491279 0x150c255802b0fa6 0x14d429d801f02ea 0xc11082410a5e) (w 0xe7438e87c304f6 0x1c3e5800b0efe 0x48a00fc00d0e92 0x9542c280bb0a3e))))))) (q (q (q (q (q (q (w 0x133c02f864907b2 0x150c255839d0f86 0x1af451a402b8e3a 0x80c267802b0dee) (w 0x1dfc09086b302a6 0x5d40c4854307b2 0x1c3e5801f0342 0x1d2015c00d0e92)) (q (w 0x2ec4b140378d92 0x11b40fc403b8572 0x258c24284d101d6 0xfe2a186ed0906) (w 0xd8a021c5670269 0x1f2c3398a5705a2 0x42c1e5844a809b 0x10c4488223009a))) (q (q (w 0x1ac4382803f056e 0x1f0c376803b006e 0x150c0c4839d0e3a 0x1ae201bc4ab0f96) (w 0x26c3ea80370236 0x1d9420b8022806f 0x85420680290776 0x60410c856d04d2)) (q (w 0x2c01b85450b86 0x5d42a1800d0e92 0x8e00387cb0342 0x15b426280850051) (w 0x1d2400585c30302 0x1c3e58543001a 0xa403a87d48053 0x1a3434988531086)))) (q (q (q (w 0x1b8c01587d30046 0x6240d0819f02ea 0x2c09c877f003e 0x1c00687490f96) (w 0x8e003819a803f 0xf400680730e81 0x1d6c12d8003031e 0xa62a1803d0376)) (q (w 0x13c4015c9fd053d 0xee43a085b702c2 0x9a4255871b113e 0x864508859d098a) (w 0x343ad802703be 0x8c01e800501e6 0x58412440238052 0xc0f0827a804f))) (q (q (w 0x150c26786bf0053 0xf43a140238046 0x8e00f8023006f 0x343a9892f0051) (w 0x11ec26180b700a2 0x1e240028007001e 0x8e00f80070046 0x1d02014c0070f11)) (q (w 0xa201dc75b011a 0x1dba014c01f006e 0xec01e880f00ee 0xaa400b8014806f) (w 0xdc0c782870272 0xa400f8007001a 0x3fa00ac27b0006 0x66c00a81bb0b86))))) (q (q (q (q (w 0x5f40d0801f000e 0x92200ac023000e 0x1f2c00284c307c2 0xf40da401782be) (w 0x8e06d8986803f 0xccc09d847d0485 0xb417282e9059e 0x1282014c39d006a)) (q (w 0x12a40d782cf0d9a 0x2a41c789e309f2 0x1f3401486e30146 0x1d941ed815f0032) (w 0x1d24004839d076e 0x66c3ea810d0efe 0x152c00a80b1001a 0x6600385550aa6))) (q (q (w 0x28c05485b3014d 0x98c08f40378af2 0x6b40d181d1027a 0x214c2c8883d0e76) (w 0x1ab435b86af01aa 0xccc254824301e2 0xb417282e9059e 0x1f3401b80cd006a)) (q (w 0x150400f81b90006 0x1c743e9876507b2 0x241ce877f0f86 0x8f4058800d007a) (w 0x1c2aa8553002a 0x126200fc0190b86 0x1fc40686630232 0x1dbc00b83e104e6)))) (q (q (q (w 0x5e3e58035018a 0x33409680370005 0x170c407811507c2 0x253c001402d8f96) (w 0x8f4016876f051e 0x5c3e581670aaa 0x170c00f880f0f12 0x5411f85530032)) (q (w 0xa8a00bc00d000e 0x5c404839b01ae 0x3400f87cb02ce 0x5e00380150162) (w 0x1d0401d80270eb1 0x1d243ad800907b2 0x642e180170ea6 0x5e00a8007001a))) (q (q (w 0x49a00cc3d9004d 0x5400480190076 0x1c00b800f007a 0x1d0200cc581001a) (w 0x1c00b800f007a 0x3c00a80090032 0xaa00cc007002e 0x16dc27887430956)) (q (w 0x9a43ac871b0772 0x28442b68219098a 0x6040b081bb01fe 0x240cd87410eb6) (w 0x5c007803d002a 0x3400280f3000e 0xee432e40198032 0x283419580f31322)))))) (q (q (q (q (q (w 0xcc3ea80150012 0x3c005859d04d2 0x5c0068749000e 0x8d40d3401f8032) (w 0xeec00f802301d2 0x2c4506859d0656 0x1d940af83db076e 0x150c01980150012)) (q (w 0x1d2400580ff0fa2 0x5c0078019001a 0x124001400b800e 0x5c00581010ae6) (w 0x133c02f80448017 0x95c01887d10946 0x15043bf81b90f9a 0x1d941ce800b0fa6))) (q (q (w 0x643a487c30e3a 0x3c00a800d0012 0x203a003c007002e 0x1de2004c75b007a) (w 0x5b43ba400b80c2 0x1c3af85c3008e 0xb4c097814a801b 0x5b401782c3052e)) (q (w 0x343bb83dd0eea 0x1c3b2803d0ede 0x2c3a0875f035e 0x3620e88628017) (w 0x30c06580130081 0xf3c07d81d68027 0x25431d80bf0166 0x5fc258866f0efa)))) (q (q (q (w 0x7b402c82bb041a 0x7c424185af0b32 0x64425584d30392 0x230c310826f007a) (w 0x19944b88663061e 0x5624486670c12 0xb0c009823f116d 0x81c00bc4ad00fa)) (q (w 0x1c3f8873d002a 0x563ea87930336 0x2c0e680471045 0x1e4c3ea819b002a) (w 0x1f8c0014015800e 0x65c0ff828d0016 0x6600387930532 0x66c00c82391049))) (q (q (w 0x1e4c2558007002a 0x5c0cd40158faa 0x1d7400a88230faa 0x5e157800a802b) (w 0x143a00cc4d50679 0x1be44298609024a 0x1ec25484f90de2 0x7e2ae84d7044a)) (q (w 0x279a011c3d90b15 0x52013c34b0742 0xae3bf800500a6 0x382016c0c90015) (w 0xbe09f820903ce 0x2a004c0090fa5 0xfe4005403184e6 0xd610c82068067))))) (q (q (q (q (w 0x1d4a01bc2c70029 0x9201dc6630662 0x142448d89531066 0x19944b88661109a) (w 0x12a42f286670c12 0x41c08985f30c7e 0x1afc2c38a0f0a3e 0xf3400c80871186)) (q (w 0x1f7426b86f30b16 0x9c43c4803b0ea6 0x246c4ac81228033 0x135c00c85190952) (w 0x25c4330884d0fba 0x179433386090cca 0x6613887890ea6 0x1400c84c3001d))) (q (q (w 0x22f40074019800e 0x2a007c0050032 0xc42c5401984fa 0x1f2a012c3c9055e) (w 0x15cc0ff4031801e 0xfe00281e48077 0x32020c18502b1 0xf4000400d872e)) (q (w 0x10e1d0887e8003 0x52022c5790029 0x170c00a40498a92 0x13e1498014809b) (w 0x52028c2970029 0x16dc00a40538b76 0x156084800a802b 0x2a02bc28b0015)))) (q (q (q (w 0x31400540598816 0x17e08a80cc8017 0xcaa030c115065d 0xcc0354063822a) (w 0x1fbc05a8a0d03ee 0xdc02d403380ba 0x122c029405b81e6 0x1fac3bf4053802a)) (q (w 0x1c079899312be 0x21cc1734065846e 0x71c0c4804b14aa 0x3bc31786d50386) (w 0x1f44256895f067e 0x8dc3a481af037e 0x12a4003806509f2 0xa6403687d28097))) (q (q (w 0x1dfc03280070096 0x106020825c8097 0x156114806f00aa 0x137c0ec835100d5) (w 0x2c0e7815509ca 0x1c02a87c9047e 0x10403740658452 0xd64014805f014a)) (q (w 0x278c31b40298452 0x1f240c483530386 0x57c05c80290482 0x8a4256806507b6) (w 0x1f4c3d681f30fa2 0x7c07e81af037e 0x3a41d4877f0952 0x1f0c38e80670f9a))))))))) (q (q (q (q (q (q (w 0x13e43a4839d000e 0x3f409840298096 0x1c743bf801f0fa6 0xa402580070f86) (w 0x1d24466804a803f 0x12d4031859a8053 0x5402982f305fa 0x55c02b80290836)) (q (w 0x3cc0258359032e 0x13cc2594029803e 0x10608e806903a6 0xc0c33c84a90efd) (w 0xf641ce83610ac6 0x8c37b86910a82 0x17e3e6834309ae 0x3420e80e31225))) (q (q (w 0xd8405d805f0082 0x1acc2b189bb0362 0x1bec08286990d22 0x437886f70df2) (w 0x150426b83d90046 0x1c38e80290fa6 0x9843a4804b073a 0x1faa006c7cd0686)) (q (w 0xa63bf800704ae 0x13ec4d881af0131 0x1a4430481b10a12 0x1be4082884d0c72) (w 0x437886fd0dee 0x150426b83d90046 0x12a401481570fa6 0x1c74130800d0efe)))) (q (q (q (w 0x12c1ce80070f86 0x7aa006c01f0e92 0xd040ec40238952 0x2c400588790dc6) (w 0x8a402280550f92 0xf641ce80230f5a 0x2e2a089d90fa2 0x214c31c816b0385)) (q (w 0x12a43468697109a 0x9d40004041835e 0x1c74020800a8003 0x1d2402580010f86) (w 0x1f4c003800d01e6 0x2872000c01f02ae 0xb7c17282410126 0xad43d685550452))) (q (q (w 0xd8425680b10046 0x276402087d1130e 0x43e682d30686 0x55c3e9854107b2) (w 0x12c1ce87c30e3a 0x1c006801f0e92 0x6bc2a7862e8003 0x904119801c8017)) (q (w 0x2c40208986803b 0x1f4c00e854107b2 0x70c0c480e70066 0x7040d780d70016) (w 0x12a400080290f9a 0x12c00387c30e3a 0x63bf800d0e92 0xe0450c82db12bd))))) (q (q (q (q (w 0x1ac23988d5047e 0x12b416183af0562 0x2e000803102de 0x8fc03584730929) (w 0xb4c0998027057e 0xebc0b7800b05be 0x12b400080310586 0x11d40c189d28017)) (q (w 0xb0c29585310a72 0x360008031075e 0xdf41dd831b00c1 0x239446a823f0702) (w 0xb0c256800b001a 0x401883af03c6 0x40b680308017 0x11c3e8400d82ae))) (q (q (w 0x363bf8007001a 0x39c03a89571261 0x1f44003800d0056 0x341d781e2801b) (w 0xb2006c0010062 0x4018807d0016 0x2e1a5805a8003 0x43e8853f13b1)) (q (w 0x1dfc003800d0fa6 0x12401b80428003 0x3e01e800e801b 0x4601e80110061) (w 0x760b386eb007d 0x1d6200fc02d02f9 0x8407c40238022 0x59c19886630de6)))) (q (q (q (w 0x9c43ac817d003e 0x862b1800709ae 0x5c0f380d11029 0x5f400f85630042) (w 0x2052010c00704e2 0x5f400b81e701ba 0xdaa00bc1890f1e 0x5c198866512e2)) (q (w 0xc00c82410312 0x1d64011801f0042 0xd200bc0070f1e 0x5c410805700b2) (w 0x1464044401782fa 0x213441084d70c8a 0x9bc0ae82a10cc2 0x186c00a401981ae))) (q (q (w 0xe42ca804f02ca 0x6413f803b049e 0xe0c008817d01e6 0x1d642d68003008a) (w 0x560028017000e 0x13402880871041 0xccc01782fe8033 0x91c0068025006e)) (q (w 0xbfa00fc4d7010e 0xdc156802f05ae 0xd2005c00d0016 0x7c41085b1047a) (w 0x20541d185210946 0x199c3048019002a 0x57415086630de6 0x140be826f0eb2)))))) (q (q (q (w 0x27a006c007002e 0x7400d8003096e 0x2c00683f5080e 0x7c41081970a7a) (w 0xd2c1d185210946 0x182400c8015102a 0xa8433186670de6 0x1d640be801102ba)) (q (w 0x14079801704de 0x1a005c7d1000e 0x2e015800b008e 0x2006c3b900a5) (w 0x12b40054005800a 0x56272800a8023 0x2a00bc4df0015 0x1740054019815a))) (q (q (w 0x7603e800a8037 0x2a00fca090015 0x5c2eb400b8286 0x83a00ac01b002a) (w 0x2413883d909ae 0x2600380010062 0x4a006c2fd0019 0x400e8011003e)) (q (w 0xe400680148023 0x231400182290032 0x1c00d804d0e86 0x44007800501e6) (w 0x600880090002 0x407980510015 0xa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h24 h27 h31 h51 h56 h64 h90 h92 h100 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462741 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1124,Z2369,Z3390⟩,⟨(R u71 (R Z333 u69 69) 71),Z1534,Z2563,Z3668⟩,⟨Z618,Z1905,Z2821,Z3881⟩,⟨(R u65 Z843 65),(R Z2169 u122 122),Z3158,(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2388,Z3452⟩,⟨Z410,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R u51 Z2619 51) u59 59),Z3724⟩,⟨Z685,Z1958,(R u57 Z2926 57),Z3912⟩,⟨(R u90 Z908 90),(R u100 Z2251 100),(R Z3209 u122 122),Z4008⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u90 Z1339 90) u122 122),Z2435,Z3525⟩,⟨Z473,(R u100 Z1750 100),(R u101 Z2745 101),Z3782⟩,⟨(R u71 Z739 71),Z2064,(R u57 Z2952 57),(R Z3939 u76 76)⟩,⟨(R (R Z991 u24 24) u28 28),(R u101 Z2317 101),Z3263,Z4064⟩⟩,⟨⟨Z284,Z1500,Z2485,Z3614⟩,⟨(R (R Z544 u76 76) u91 91),(R u100 Z1866 100),Z2786,Z3833⟩,⟨Z774,Z2138,(R u57 Z3111 57),Z3961⟩,⟨Z1058,Z2345,Z3333,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2373,Z3408⟩,⟨(R u7 Z341 7),(R u90 Z1544 90),Z2567,Z3691⟩,⟨Z631,(R u37 Z1910 37),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3886⟩,⟨Z864,Z2217,(R Z3181 u64 64),(R Z3990 u84 84)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 (R u90 Z1268 90) 121),Z2404,Z3475⟩,⟨(R u65 Z422 65),(R u37 (R u1 Z1677 1) 37),(R u56 (R u51 Z2654 51) 56),Z3754⟩,⟨Z699,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z3919⟩,⟨(R u27 Z919 27),(R u124 (R u100 Z2257 100) 124),(R (R Z3232 u59 59) u64 64),Z4015⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2450,Z3574⟩,⟨(R u90 Z485 90),Z1755,(R u56 Z2755 56),Z3787⟩,⟨(R u71 Z746 71),(R u57 Z2083 57),(R u121 Z3037 121),(R (R Z3945 u76 76) u96 96)⟩,⟨(R (R Z996 u24 24) u28 28),Z2329,(R u124 Z3302 124),(R Z4069 u96 96)⟩⟩,⟨⟨Z293,Z1508,(R u57 (R u51 Z2490 51) 57),Z3618⟩,⟨Z551,(R u100 Z1870 100),Z2798,Z3854⟩,⟨Z778,Z2142,(R u57 Z3118 57),Z3967⟩,⟨Z1076,Z2349,Z3341,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1163 71),Z2377,Z3434⟩,⟨(R u71 Z365 71),Z1594,(R Z2588 u122 122),Z3710⟩,⟨(R Z647 u69 69),(R u101 Z1933 101),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3898⟩,⟨Z877,Z2221,Z3186,(R Z3997 u84 84)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),Z2411,Z3509⟩,⟨Z440,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3760⟩,⟨Z704,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z3924⟩,⟨(R u27 Z928 27),(R u124 (R u100 Z2266 100) 124),Z3240,Z4052⟩⟩,⟨⟨(R Z163 u36 36),(R Z1468 u31 31),(R Z2461 u64 64),Z3579⟩,⟨Z494,(R Z1787 u36 36),(R u56 Z2765 56),Z3806⟩,⟨Z758,(R u121 Z2102 121),(R u124 Z3095 124),(R Z3950 u76 76)⟩,⟨Z1028,Z2335,Z3319,(R Z4073 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),Z1515,(R u57 (R u51 Z2503 51) 57),Z3635⟩,⟨(R Z569 u28 28),(R u101 Z1891 101),Z2806,Z3873⟩,⟨Z799,Z2152,(R u121 Z3137 121),Z3972⟩,⟨(R Z1102 u24 24),Z2358,Z3359,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1172 71),Z2381,Z3443⟩,⟨(R u71 Z370 71),(R (R (R Z1627 u24 24) u28 28) u31 31),(R Z2593 u122 122),Z3716⟩,⟨Z675,(R u101 Z1938 101),(R u57 Z2918 57),Z3902⟩,⟨(R u90 Z895 90),Z2227,Z3204,Z4003⟩⟩,⟨⟨Z88,(R u90 Z1322 90),Z2427,Z3515⟩,⟨Z453,Z1732,(R u101 Z2734 101),Z3775⟩,⟨(R u7 Z720 7),(R Z2033 u36 36),(R u121 Z2943 121),Z3935⟩,⟨Z973,(R u101 Z2304 101),Z3259,Z4057⟩⟩,⟨⟨Z261,Z1495,Z2475,Z3599⟩,⟨(R u27 Z509 27),(R u100 Z1852 100),Z2770,Z3828⟩,⟨Z768,Z2117,(R u124 (R Z3099 u122 122) 124),(R Z3954 u76 76)⟩,⟨Z1050,Z2341,Z3325,Z4083⟩⟩,⟨⟨(R u71 Z328 71),(R Z1526 u26 26),(R Z2537 u115 115),Z3661⟩,⟨Z599,(R u101 Z1898 101),(R u56 (R u51 Z2811 51) 56),Z3877⟩,⟨(R (R Z810 u76 76) u96 96),(R Z2164 u122 122),(R u121 Z3144 121),Z3979⟩,⟨Z1112,Z2365,Z3384,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4129,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1126,Z2370,Z3395⟩,⟨Z334,Z1535,Z2564,Z3670⟩,⟨(R Z621 u5 5),(R u37 Z1906 37),(R (R Z2855 u115 115) u120 120),Z3882⟩,⟨(R u65 Z847 65),Z2170,Z3168,(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2389,Z3458⟩,⟨(R u65 Z415 65),Z1659,Z2647,Z3746⟩,⟨Z689,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),Z3913⟩,⟨(R u90 Z910 90),(R u124 Z2252 124),(R Z3210 u122 122),Z4009⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u27 Z1355 27),Z2437,Z3527⟩,⟨(R u90 Z476 90),(R u100 Z1752 100),Z2748,Z3783⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),(R u57 Z2954 57),(R (R Z3940 u76 76) u84 84)⟩,⟨(R (R Z992 u24 24) u28 28),(R u101 Z2320 101),(R u124 Z3291 124),(R Z4065 u96 96)⟩⟩,⟨⟨Z287,Z1502,Z2486,Z3615⟩,⟨Z547,(R u100 Z1867 100),Z2788,Z3835⟩,⟨Z775,Z2139,(R u57 Z3112 57),Z3964⟩,⟨(R Z1072 u69 69),Z2346,Z3335,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),Z2374,Z3424⟩,⟨(R Z360 u24 24),(R u90 Z1545 90),Z2568,Z3696⟩,⟨Z632,(R u37 Z1911 37),(R u56 (R Z2882 u24 24) 56),(R Z3895 u76 76)⟩,⟨Z865,Z2218,(R Z3182 u64 64),(R Z3991 u84 84)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u90 Z1270 90) 121),Z2406,Z3495⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2660 56),Z3756⟩,⟨Z701,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),Z3920⟩,⟨(R u27 Z922 27),(R u100 Z2260 100),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4016⟩⟩,⟨⟨Z141,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2456 u64 64),Z3575⟩,⟨(R u90 Z486 90),Z1758,Z2758,Z3789⟩,⟨(R u71 Z748 71),(R u121 Z2093 121),(R u124 (R u92 Z3085 92) 124),(R Z3946 u76 76)⟩,⟨Z1023,Z2330,(R (R Z3314 u96 96) u120 120),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1509,(R u57 Z2493 57),Z3619⟩,⟨Z555,(R u37 (R Z1888 u5 5) 37),Z2799,Z3861⟩,⟨Z780,Z2143,(R u57 Z3123 57),Z3969⟩,⟨Z1083,Z2351,Z3351,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1165 71),Z2378,Z3436⟩,⟨(R u71 Z367 71),Z1595,(R Z2589 u122 122),Z3712⟩,⟨(R Z651 u69 69),(R u101 Z1934 101),(R u57 Z2915 57),(R Z3899 u84 84)⟩,⟨Z880,Z2222,Z3187,(R Z3998 u84 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 (R u90 Z1316 90) 92),Z2414,Z3510⟩,⟨Z441,(R u101 (R u65 Z1704 65) 101),Z2722,Z3762⟩,⟨(R u7 Z710 7),Z2011,(R u121 Z2940 121),Z3925⟩,⟨(R u51 (R u27 Z932 27) 51),(R u37 Z2278 37),Z3247,Z4054⟩⟩,⟨⟨(R Z164 u36 36),(R Z1469 u31 31),Z2464,Z3589⟩,⟨(R u27 Z496 27),(R Z1817 u115 115),(R u56 Z2766 56),Z3823⟩,⟨Z759,(R u121 Z2106 121),(R u124 (R u92 Z3096 92) 124),(R Z3951 u76 76)⟩,⟨Z1032,Z2336,Z3321,(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),Z1516,(R u121 Z2519 121),Z3644⟩,⟨(R Z570 u28 28),(R u101 Z1892 101),(R u56 (R u51 Z2807 51) 56),Z3874⟩,⟨(R (R Z805 u76 76) u96 96),Z2154,(R u121 Z3138 121),Z3973⟩,⟨Z1105,Z2359,Z3372,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4147,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1175 71),Z2382,Z3445⟩,⟨Z387,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R u51 Z2615 51) u59 59),Z3718⟩,⟨Z678,(R u101 Z1939 101),(R u57 Z2923 57),Z3908⟩,⟨Z897,Z2230,(R Z3205 u122 122),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 (R u90 Z1325 90) 92),Z2430,Z3517⟩,⟨Z455,(R Z1734 u36 36),(R u101 Z2736 101),Z3776⟩,⟨(R u7 Z723 7),(R u100 Z2048 100),(R u121 Z2944 121),Z3936⟩,⟨Z974,(R u101 Z2307 101),Z3260,Z4058⟩⟩,⟨⟨Z264,Z1496,Z2482,Z3601⟩,⟨(R u27 Z512 27),(R u100 Z1856 100),Z2771,Z3829⟩,⟨Z769,Z2122,Z3105,(R Z3958 u76 76)⟩,⟨Z1051,Z2342,Z3327,Z4084⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1531 90),Z2541,Z3663⟩,⟨Z602,(R u101 Z1899 101),(R u56 (R u51 Z2813 51) 56),Z3878⟩,⟨Z811,(R Z2166 u122 122),(R u121 Z3149 121),(R Z3980 u84 84)⟩,⟨Z1115,Z2366,Z3385,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1127,Z2371,Z3401⟩,⟨(R u7 Z335 7),Z1536,Z2565,Z3689⟩,⟨(R Z625 u5 5),(R u37 Z1907 37),(R u56 Z2862 56),Z3883⟩,⟨(R u65 Z856 65),(R Z2193 u59 59),(R Z3179 u64 64),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4167,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2392,Z3469⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1666 1) 37),(R u56 (R u51 Z2648 51) 56),Z3750⟩,⟨Z691,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z3914⟩,⟨(R Z913 u84 84),(R u100 Z2254 100),Z3211,Z4010⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u27 Z1362 27) u28 28) u31 31),Z2444,Z3528⟩,⟨(R u90 Z483 90),(R u100 Z1753 100),Z2753,Z3784⟩,⟨(R u71 Z742 71),(R u57 Z2070 57),(R u124 (R u121 Z3026 121) 124),(R Z3941 u76 76)⟩,⟨(R Z994 u28 28),(R u101 Z2322 101),Z3293,(R Z4066 u96 96)⟩⟩,⟨⟨Z290,Z1503,Z2487,Z3616⟩,⟨Z548,(R u100 Z1868 100),Z2796,Z3837⟩,⟨Z776,Z2140,(R u57 Z3116 57),(R Z3965 u96 96)⟩,⟨(R Z1074 u69 69),Z2347,Z3337,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1148 7),Z2375,Z3432⟩,⟨(R u71 Z362 71),Z1546,Z2579,Z3707⟩,⟨Z635,(R u37 Z1912 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),(R Z3896 u76 76)⟩,⟨Z868,Z2219,Z3183,(R Z3992 u84 84)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u90 Z1271 90) 121),Z2408,Z3496⟩,⟨(R u65 Z431 65),(R u101 (R u65 Z1692 65) 101),(R u124 (R u100 Z2687 100) 124),Z3758⟩,⟨Z702,(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),Z3922⟩,⟨(R u51 Z924 51),(R u124 Z2261 124),(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z4050 u96 96)⟩⟩,⟨⟨Z155,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2458 u64 64),Z3577⟩,⟨(R Z488 u76 76),Z1763,Z2760,Z3791⟩,⟨(R u71 Z749 71),(R u121 Z2096 121),(R u124 (R u92 Z3087 92) 124),(R Z3947 u76 76)⟩,⟨Z1025,Z2332,Z3317,(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1510,(R u57 Z2497 57),Z3620⟩,⟨Z557,(R u101 Z1889 101),(R Z2800 u120 120),Z3866⟩,⟨Z782,Z2148,(R u121 Z3132 121),Z3970⟩,⟨(R Z1098 u24 24),Z2353,Z3352,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),Z2379,Z3437⟩,⟨(R u71 Z368 71),(R (R Z1600 u91 91) u96 96),(R Z2591 u122 122),Z3713⟩,⟨Z652,(R u101 Z1936 101),(R u57 Z2916 57),(R Z3900 u84 84)⟩,⟨(R Z885 u26 26),Z2223,Z3192,Z4001⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u90 Z1317 90) 92),Z2418,Z3512⟩,⟨Z444,Z1712,(R u101 Z2729 101),Z3763⟩,⟨(R u7 Z714 7),(R u56 Z2025 56),(R u121 Z2941 121),Z3926⟩,⟨(R u51 (R u27 Z935 27) 51),(R u37 Z2291 37),Z3256,Z4055⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z1470 u31 31),Z2465,Z3591⟩,⟨(R u27 Z499 27),(R u100 Z1847 100),(R u56 Z2767 56),Z3826⟩,⟨Z764,(R u121 Z2109 121),(R u124 (R u92 Z3097 92) 124),(R Z3952 u76 76)⟩,⟨(R Z1046 u5 5),Z2339,Z3322,(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z322 71),Z1520,(R u121 Z2523 121),Z3645⟩,⟨(R Z571 u28 28),(R u101 Z1895 101),(R u56 Z2808 56),Z3875⟩,⟨(R (R Z807 u76 76) u96 96),Z2156,(R u121 Z3142 121),Z3974⟩,⟨Z1108,Z2361,Z3380,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2383,Z3446⟩,⟨(R u1 Z392 1),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R u51 Z2616 51) u59 59),Z3719⟩,⟨Z679,(R u101 Z1940 101),(R u57 Z2924 57),(R Z3909 u96 96)⟩,⟨(R u90 Z899 90),Z2236,(R Z3206 u122 122),Z4006⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 (R u90 Z1326 90) 92),Z2432,Z3519⟩,⟨Z458,(R Z1735 u36 36),(R u101 Z2738 101),Z3778⟩,⟨(R u71 Z733 71),(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122),Z3937⟩,⟨Z980,(R u101 Z2310 101),Z3261,Z4059⟩⟩,⟨⟨(R Z269 u5 5),Z1498,Z2483,Z3602⟩,⟨Z515,(R u100 Z1861 100),Z2772,Z3830⟩,⟨Z770,Z2135,(R u57 Z3106 57),(R Z3959 u76 76)⟩,⟨Z1054,Z2343,Z3328,Z4085⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1532 90),Z2560,Z3665⟩,⟨Z605,(R u101 Z1901 101),(R u56 Z2815 56),Z3879⟩,⟨(R u1 Z819 1),(R Z2167 u122 122),(R u121 Z3150 121),(R Z3983 u84 84)⟩,⟨Z1121,Z2367,Z3386,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4131,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1128,Z2372,Z3405⟩,⟨(R u7 Z338 7),(R u90 Z1543 90),Z2566,Z3690⟩,⟨Z626,(R u37 Z1909 37),(R (R u56 Z2880 56) u64 64),Z3884⟩,⟨Z859,(R Z2194 u59 59),(R Z3180 u64 64),(R Z3989 u84 84)⟩⟩,⟨⟨(R u1 Z42 1),(R u57 Z1253 57),Z2401,Z3471⟩,⟨(R u65 Z421 65),(R u37 (R u1 Z1672 1) 37),(R u51 Z2651 51),Z3752⟩,⟨Z696,(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u59 59),Z3918⟩,⟨Z917,(R u124 Z2255 124),Z3225,Z4011⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2446,Z3572⟩,⟨Z484,(R u100 Z1754 100),(R u56 Z2754 56),Z3786⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),(R u124 (R u121 Z3028 121) 124),(R Z3944 u76 76)⟩,⟨(R (R Z995 u24 24) u28 28),Z2325,(R u124 Z3296 124),(R Z4068 u96 96)⟩⟩,⟨⟨Z291,Z1504,Z2488,Z3617⟩,⟨Z550,(R u100 Z1869 100),Z2797,Z3841⟩,⟨Z777,Z2141,(R u57 Z3117 57),Z3966⟩,⟨(R Z1075 u69 69),Z2348,Z3339,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1161 71),Z2376,Z3433⟩,⟨(R u71 Z363 71),(R Z1550 u96 96),Z2586,Z3708⟩,⟨Z644,(R u101 Z1932 101),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3897⟩,⟨Z876,Z2220,(R Z3184 u64 64),(R Z3993 u84 84)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1279 121),Z2409,Z3508⟩,⟨Z436,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3759⟩,⟨Z703,(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121),Z3923⟩,⟨(R u51 (R u27 Z926 27) 51),(R u124 (R u100 Z2263 100) 124),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4051⟩⟩,⟨⟨Z158,Z1447,(R Z2460 u64 64),Z3578⟩,⟨Z493,Z1765,(R u56 Z2764 56),Z3792⟩,⟨(R u71 Z751 71),(R u121 Z2100 121),(R u124 (R u92 Z3088 92) 124),(R Z3949 u76 76)⟩,⟨Z1027,Z2333,Z3318,(R Z4072 u96 96)⟩⟩,⟨⟨(R u71 Z319 71),Z1514,(R u57 (R u51 Z2499 51) 57),Z3632⟩,⟨(R Z567 u28 28),(R u101 Z1890 101),(R Z2802 u120 120),Z3868⟩,⟨Z788,Z2150,(R u121 Z3136 121),Z3971⟩,⟨(R Z1100 u24 24),Z2356,Z3353,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),Z2380,Z3439⟩,⟨(R u71 Z369 71),(R (R Z1604 u91 91) u96 96),(R Z2592 u122 122),Z3715⟩,⟨Z667,(R u101 Z1937 101),(R u57 Z2917 57),Z3901⟩,⟨(R Z889 u26 26),Z2224,Z3198,(R Z4002 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u90 Z1320 90),Z2420,Z3514⟩,⟨Z451,Z1729,(R u101 Z2732 101),Z3764⟩,⟨(R u7 Z716 7),(R u56 Z2031 56),(R u121 Z2942 121),Z3928⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R u37 Z2296 37),Z3258,Z4056⟩⟩,⟨⟨Z247,(R Z1473 u31 31),Z2471,Z3596⟩,⟨(R u27 Z503 27),(R u100 Z1850 100),(R u56 Z2768 56),Z3827⟩,⟨Z765,Z2112,(R u124 (R u92 Z3098 92) 124),(R Z3953 u76 76)⟩,⟨(R Z1049 u5 5),Z2340,Z3324,Z4082⟩⟩,⟨⟨(R u71 Z327 71),(R Z1525 u26 26),(R u121 Z2532 121),Z3651⟩,⟨(R Z572 u28 28),(R u101 Z1896 101),(R u56 Z2810 56),Z3876⟩,⟨(R (R Z809 u76 76) u96 96),Z2161,(R u121 Z3143 121),Z3978⟩,⟨Z1109,Z2362,Z3382,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1235,Z2385,Z3449⟩,⟨(R u1 Z398 1),(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64),(R (R u51 Z2618 51) u59 59),Z3722⟩,⟨Z683,(R u101 Z1941 101),(R u57 Z2925 57),(R Z3910 u96 96)⟩,⟨(R u90 Z907 90),Z2250,(R Z3207 u122 122),Z4007⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R u90 Z1328 90) 92),Z2434,Z3524⟩,⟨(R u90 Z472 90),(R u100 Z1749 100),(R u101 Z2742 101),Z3780⟩,⟨(R u71 Z736 71),(R Z2061 u120 120),(R u57 Z2951 57),Z3938⟩,⟨Z986,(R u101 Z2311 101),Z3262,Z4063⟩⟩,⟨⟨(R Z270 u5 5),Z1499,Z2484,Z3613⟩,⟨(R (R Z540 u76 76) u91 91),(R u100 Z1865 100),Z2784,Z3832⟩,⟨Z771,Z2136,(R u57 Z3110 57),(R Z3960 u84 84)⟩,⟨Z1056,Z2344,Z3331,Z4086⟩⟩,⟨⟨(R u71 Z332 71),(R u90 Z1533 90),Z2562,Z3666⟩,⟨Z609,(R u101 (R Z1904 u69 69) 101),(R u51 Z2817 51),Z3880⟩,⟨(R u1 Z823 1),(R Z2168 u122 122),Z3155,(R (R Z3984 u84 84) u96 96)⟩,⟨Z1123,Z2368,Z3388,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
