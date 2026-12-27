import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2477108 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 127555161325704) (lf 139651399532616) (lf 127555161325704) (lf 127555161325704)) (lf 15906513101) (lf 15638241481)) (node (node (lf 1302663) (lf 3490145) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 9003002018649834291348) (lf 69826438324327)) (node (node (lf 10268893333) (lf 1105987) (lf 10268893333) (lf 10268893333)) (lf 106115557187757) (lf 139103053766813) (lf 2056403)) (node (node (lf 12953297049) (lf 1597622) (lf 12953297049) (lf 12953297049)) (lf 97926681079912863791333380) (lf 15772475619) (lf 9335178535360133824700))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204834) (lf 17047347326) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 53331750395977) (lf 16040943787)) (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 119311441764505) (lf 8855513644349823500462)) (node (node (lf 87421711769747) (lf 17046683655) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 9298167940976408625308) (lf 17114783975)) (node (node (lf 11476967587) (lf 12482895930) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 130307497435301) (lf 9445881521099734106334))) (node (node (node (lf 581639) (lf 3424585) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728595) (lf 68726792429645)) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (lf 100617327796375) (lf 104576584825608357357961242) (lf 141303419363505)) (node (node (lf 85837127663780156267462668) (lf 15436284006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551866527) (lf 140202833862815) (lf 8255266875)) (node (node (lf 15369281699) (lf 14362869846) (lf 15369281699) (lf 15369281699)) (lf 114912455614601) (lf 128108608643271) (lf 1157564759124345056))) (node (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 51132995510293) (lf 139104396091565)) (node (node (lf 954848893111279748) (lf 3383707) (lf 954848893111279748) (lf 954848893111279748)) (lf 9224227824150620029098) (lf 53332555767885) (lf 1007699)) (node (node (lf 1302679) (lf 139648446742556) (lf 1302679) (lf 1302679)) (lf 565315) (lf 123710025212113) (lf 1711436585126035516)) (node (node (lf 100617059360931) (lf 15302418532) (lf 100617059360931) (lf 100617059360931)) (lf 1925325) (lf 57731273498697) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 32438747488291) (lf 14362992726) (lf 32438747488291) (lf 32438747488291)) (lf 15906611405) (lf 7449976939)) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 16174686381) (lf 12618104419007622332438) (lf 110621361574202983892762670)) (node (node (lf 14563877015) (lf 1695879) (lf 14563877015) (lf 14563877015)) (lf 139100906021037) (lf 139103322218701) (lf 1728691)) (node (node (lf 15101075613) (lf 14228570196) (lf 15101075613) (lf 15101075613)) (lf 112713432342661) (lf 1876069) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 126458065109076) (lf 59927477755949) (lf 59927477755949)) (lf 62128917192721) (lf 62129722712165)) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 123709622493385) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 1491096) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405487) (lf 53332690034719) (lf 16577781943)) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (lf 127008023060679) (lf 8707908163813707907236) (lf 9445881518900173848766))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 5704425477) (lf 3506553) (lf 5704425477) (lf 5704425477)) (lf 1107989974220161190) (lf 14832853147) (lf 132507057660081)) (node (node (lf 14832345243) (lf 12215091228) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751483038) (lf 140202699579551) (lf 16980599003)) (node (node (lf 15369281669) (lf 16107700336) (lf 15369281669) (lf 15369281669)) (lf 128107668906121) (lf 135805726941383) (lf 3162371))) (node (node (node (lf 9887797121270329483268) (lf 3473751) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 12544200348022960848916) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 9224227823600260169882) (lf 53332555702301) (lf 679987)) (node (node (lf 12819095707) (lf 13087637548) (lf 12819095707) (lf 12819095707)) (lf 1614019) (lf 15101305041) (lf 139105067180253)) (node (node (lf 11879637157) (lf 16913031292) (lf 11879637157) (lf 11879637157)) (lf 1925315) (lf 7584161893) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 15302516836) (lf 102815948431523) (lf 102815948431523)) (lf 647239) (lf 7181459499)) (node (node (lf 5435957257) (lf 3359079) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 9076798002144061571270) (lf 140203907735783)) (node (node (lf 119307280490633) (lf 15033171975) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 121510330736797) (lf 16443547861)) (node (node (lf 15101075601) (lf 15436529766) (lf 15101075601) (lf 15101075601)) (lf 125908377247941) (lf 59930162274341) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 123159664394326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 132506252353741) (lf 59930565189677)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (lf 417829) (lf 1008925627905638600) (lf 13577312605488242360368)) (node (node (lf 120409073868947) (lf 1597592) (lf 120409073868947) (lf 120409073868947)) (lf 106115691372703) (lf 69825364451415) (lf 2056315)) (node (node (lf 3020202019) (lf 138550948364346) (lf 3020202019) (lf 3020202019)) (lf 1646665) (lf 1892455) (lf 141304359002305))) (node (node (node (lf 110510650499205) (lf 3342667) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 14698586323) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 9076653868811560468630) (lf 16846119067) (lf 9445818464107209818288)) (node (node (lf 121508719730837) (lf 109961632350236) (lf 121508719730837) (lf 121508719730837)) (lf 12953575613) (lf 1843297) (lf 17114816699)) (node (node (lf 56628003266595) (lf 13423370312) (lf 56628003266595) (lf 56628003266595)) (lf 8560262138234951729288) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 3178845) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 121510330785941) (lf 9298240007368015970476)) (node (node (lf 118209782161559) (lf 11543085063) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 68725718556701) (lf 2007267)) (node (node (lf 14966841503) (lf 117659287601196) (lf 14966841503) (lf 14966841503)) (lf 1613893) (lf 6913040483) (lf 141304224653533)) (node (node (lf 11879620745) (lf 13893173320) (lf 11879620745) (lf 11879620745)) (lf 5436448837) (lf 132506789404901) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 16107823216) (lf 129205167055019) (lf 129205167055019)) (lf 1695943) (lf 16846266603)) (node (node (lf 14026940557) (lf 3539303) (lf 14026940557) (lf 14026940557)) (lf 1466419) (lf 9076798002144061472918) (lf 131407411994799)) (node (node (lf 32437673631771) (lf 15436144742) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 974935)) (node (node (lf 2885984291) (lf 12886425658) (lf 2885984291) (lf 2885984291)) (lf 8412670172896167502018) (lf 13134568226422339960868) (lf 140204578824415))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 130304812884139) (lf 138552827412566) (lf 130304812884139) (lf 130304812884139)) (lf 132505178546321) (lf 62129722662957)) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (lf 303125) (lf 1008925627771322520) (lf 132507192107217)) (node (node (lf 981886983952621714) (lf 14228324436) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 123710025195735) (lf 8389615675)) (node (node (lf 6778363941) (lf 13423345736) (lf 6778363941) (lf 6778363941)) (lf 12101532526851584983048) (lf 108203214782563847118798918) (lf 141304224686305))) (node (node (node (lf 10268844169) (lf 3391829) (lf 10268844169) (lf 10268844169)) (lf 91277957943850287122169894) (lf 14698569875) (lf 139104396091621)) (node (node (lf 117108525670533) (lf 3473789) (lf 117108525670533) (lf 117108525670533)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 974947)) (node (node (lf 4228112407) (lf 125354795368476) (lf 4228112407) (lf 4228112407)) (lf 141300197728433) (lf 193520556818524) (lf 1711436586065690716)) (node (node (lf 15503515811) (lf 14362001475) (lf 15503515811) (lf 15503515811)) (lf 12175328519692063703106) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (lf 11879702701) (lf 8117540287063797563540) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 12482723847) (lf 118209782210711) (lf 118209782210711)) (lf 4094009373) (lf 139103322218715) (lf 2023651)) (node (node (lf 12953313433) (lf 139649520484396) (lf 12953313433) (lf 12953313433)) (lf 55530236715013) (lf 6913024035) (lf 9445872513900345131228)) (node (node (lf 127555161342116) (lf 125357748158536) (lf 127555161342116) (lf 127555161342116)) (lf 5167947789) (lf 16175145191) (lf 3195157))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 14227767375) (lf 1400875) (lf 1400875)) (lf 14832738501) (lf 16175145161)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 1761367) (lf 69826438291503)) (node (node (lf 84122774184073) (lf 1597575) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187741) (lf 123709890928845) (lf 2056371)) (node (node (lf 15100780697) (lf 13423263816) (lf 15100780697) (lf 15100780697)) (lf 97926681115943859833552900) (lf 15504007331) (lf 9445872510601273245884))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 117661971955796) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62128917192781) (lf 15772442795)) (node (node (lf 1712273) (lf 3211631) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 123709622509769) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 17046757502) (lf 102815008792731) (lf 102815008792731)) (lf 1432179320012783646) (lf 1826911) (lf 17114783959)) (node (node (lf 12013838499) (lf 13893058618) (lf 12013838499) (lf 12013838499)) (lf 56630687899719) (lf 134705543946405) (lf 9445881521099734106302))) (node (node (node (lf 1122439) (lf 3457353) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 138553498501216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5839167571) (lf 68726792429613)) (node (node (lf 5704425491) (lf 3424633) (lf 5704425491) (lf 5704425491)) (lf 105015642742935) (lf 14967087323) (lf 132507191877809)) (node (node (lf 10478164998020038557708) (lf 16107372656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 140200551833775) (lf 140202699612375) (lf 8255135803)) (node (node (lf 125905692565667) (lf 15033958496) (lf 125905692565667) (lf 125905692565667)) (lf 128107668906183) (lf 128108608643239) (lf 1157564759124213952))) (node (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 1531274456545771588) (lf 132507057627309)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 68725987057749) (lf 1007667)) (node (node (lf 1564831) (lf 12215222316) (lf 1564831) (lf 1564831)) (lf 581699) (lf 141302345490653) (lf 141304224768237)) (node (node (lf 127005875298467) (lf 15435874371) (lf 127005875298467) (lf 127005875298467)) (lf 1794255) (lf 7584161895) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616866) (lf 15033172047) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832738445) (lf 7315742763)) (node (node (lf 927837191354318982) (lf 3457381) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 12618104422856248573974) (lf 132507192090855)) (node (node (lf 119307280507017) (lf 14228185172) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021021) (lf 123709890863261) (lf 9224480056518695862450)) (node (node (lf 12953264273) (lf 14362787926) (lf 12953264273) (lf 12953264273)) (lf 125908377215173) (lf 57731139264581) (lf 14093884496544902529118))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 131955623329876) (lf 59926403915789) (lf 59926403915789)) (lf 101553310987325458780586000) (lf 68727060930667)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 123709622493337) (lf 62129856913489)) (node (node (lf 102815008776339) (lf 12483493946) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405471) (lf 69825498701911) (lf 16577650871)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 9003056068993060733092) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1107989974220161174) (lf 14967070931) (lf 9445818464107210014928)) (node (node (lf 12684861589) (lf 102265050841116) (lf 12684861589) (lf 12684861589)) (lf 9371810785588483047582) (lf 8265145767599913156766) (lf 16980598971)) (node (node (lf 125905692565637) (lf 16913006716) (lf 125905692565637) (lf 125905692565637)) (lf 8560262142083443769540) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 1531274456545656852) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 1245191) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 68725987057693) (lf 13651140118577370775602)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (lf 1630403) (lf 17248821469) (lf 139105067180221)) (node (node (lf 11208532105) (lf 17046683715) (lf 11208532105) (lf 11208532105)) (lf 1925339) (lf 62129454227529) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 15435874383) (lf 129204227498147) (lf 129204227498147)) (lf 778319) (lf 109412288176133265261609002)) (node (node (lf 5436219409) (lf 3408231) (lf 5436219409) (lf 5436219409)) (lf 16174686353) (lf 8191327264458147414166) (lf 132507192058031)) (node (node (lf 14563877001) (lf 15033491552) (lf 14563877001) (lf 14563877001)) (lf 139100905906333) (lf 139103053717661) (lf 2023543)) (node (node (lf 1008893188419813520) (lf 16107618416) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 117111747289221) (lf 13134568226422340206660) (lf 14093884494345342271550))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 125358687682646) (lf 130304007577771) (lf 130304007577771)) (lf 132505178579089) (lf 68726792478765)) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (lf 417813) (lf 1008925627905638552) (lf 13577312604388730732592)) (node (node (lf 837756402579759250) (lf 13423018056) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117047) (lf 69825364418591) (lf 8523849851)) (node (node (lf 55528357404707) (lf 139650460008506) (lf 55528357404707) (lf 55528357404707)) (lf 44535120453701) (lf 61029942616163) (lf 141304358904033))) (node (node (node (lf 10268778629) (lf 3342673) (lf 10268778629) (lf 10268778629)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 14295916691) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 9224371956933029675162) (lf 9445818464106941382832)) (node (node (lf 8117414155484147122316) (lf 13892812828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197744829) (lf 53332690051153) (lf 16846250171)) (node (node (lf 1324083581831888902) (lf 1597519) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 8560262142083443769480) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 918820095555379332) (lf 3211615) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672337) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 11543830572) (lf 100615985488019) (lf 100615985488019)) (lf 33539064438813) (lf 68725718491165) (lf 2007251)) (node (node (lf 10671595673) (lf 123156845821996) (lf 10671595673) (lf 10671595673)) (lf 46734412161093) (lf 7181475939) (lf 139104664527037)) (node (node (lf 15637815461) (lf 116561655005256) (lf 15637815461) (lf 15637815461)) (lf 6241787981) (lf 128108608659657) (lf 3260687)))) (node (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 16912449615) (lf 837765199746654370) (lf 837765199746654370)) (lf 1827023) (lf 15906726059)) (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 483379) (lf 9076798001593970114710) (lf 140203773485231)) (node (node (lf 32437539397651) (lf 16107044871) (lf 32437539397651) (lf 32437539397651)) (lf 1135012671898615964) (lf 9298167940976811344028) (lf 8523800679)) (node (node (lf 6644080675) (lf 12482797626) (lf 6644080675) (lf 6644080675)) (lf 7822338331541218279556) (lf 130307497681093) (lf 140204578824383))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (lf 132506252353681) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4093943829) (lf 1794139) (lf 132507192107185)) (node (node (lf 1286173) (lf 14362542166) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 140202833862875) (lf 8523833451)) (node (node (lf 55528357404677) (lf 1572943) (lf 55528357404677) (lf 55528357404677)) (lf 12101532530700077023240) (lf 108203214782563847118798886) (lf 141304224686273))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 8043744303020015894674) (lf 132507057823949)) (node (node (lf 702645114753925252) (lf 3506557) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916399583387) (lf 53332555816989) (lf 974931)) (node (node (lf 6375596055) (lf 126454307012636) (lf 6375596055) (lf 6375596055)) (lf 17248559293) (lf 193520556818512) (lf 1711436586065690684)) (node (node (lf 12282355879) (lf 14362894422) (lf 12282355879) (lf 12282355879)) (lf 1695949) (lf 1908841) (lf 3449251))) (node (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 9003002018649834406036) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 12483354682) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107757) (lf 123709890977949) (lf 2023635)) (node (node (lf 15100797081) (lf 12483739706) (lf 15100797081) (lf 15100797081)) (lf 55531042086981) (lf 15504023779) (lf 9445872513900345131196)) (node (node (lf 1044931881714614408) (lf 126457259802696) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 7315628109) (lf 15638257865) (lf 3227925))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 32438613270563) (lf 14228774996) (lf 32438613270563) (lf 32438613270563)) (lf 15906480325) (lf 1080992019110461640)) (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 12618104422856248672326) (lf 110620845065368920025317422)) (node (node (lf 119307280507029) (lf 13422878792) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472891) (lf 139103322218709) (lf 1859795)) (node (node (lf 12953297041) (lf 1491023) (lf 12953297041) (lf 12953297041)) (lf 117111747322053) (lf 15772442787) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 62128917192777) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 3244399) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 123709622509721) (lf 9372022478413690945710)) (node (node (lf 120407194837147) (lf 10470227996) (lf 120407194837147) (lf 120407194837147)) (lf 1432213954964602910) (lf 53332690034775) (lf 17114783927)) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (lf 98531217785703672605851654) (lf 9003074085041039229124) (lf 9445881521099733975230))) (node (node (node (lf 1237127) (lf 3490121) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 139653010145376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6107603027) (lf 59930162339885)) (node (node (lf 1946329093) (lf 3449251) (lf 1946329093) (lf 1946329093)) (lf 135801968320663) (lf 14832853203) (lf 141303419347177)) (node (node (lf 10537361557) (lf 16912679036) (lf 10537361557) (lf 10537361557)) (lf 140200551833759) (lf 122610245099679) (lf 17114833147)) (node (node (lf 11611185285) (lf 15302393956) (lf 11611185285) (lf 11611185285)) (lf 114912455598217) (lf 131407143526599) (lf 1157564758318907584))) (node (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 1531274456545771540) (lf 139104127590605)) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (lf 9224227824150619963546) (lf 53332555767837) (lf 811091)) (node (node (lf 1826975) (lf 102266124582956) (lf 1826975) (lf 1826975)) (lf 680003) (lf 15101321437) (lf 141304224768221)) (node (node (lf 127005875364007) (lf 15436636262) (lf 127005875364007) (lf 127005875364007)) (lf 1925327) (lf 62129454243913) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 15034081376) (lf 102816082665643) (lf 102816082665643)) (lf 15906480269) (lf 7449960547)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 122610110881943) (lf 140203907735787)) (node (node (lf 10268876937) (lf 14362001415) (lf 10268876937) (lf 10268876937)) (lf 106115557073053) (lf 139103322218653) (lf 16980549861)) (node (node (lf 15100747921) (lf 15033876576) (lf 15100747921) (lf 15100747921)) (lf 117111478853765) (lf 57731139264549) (lf 14093884496544902529086))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 138552693194836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 101553901350691461298487312) (lf 62129722712109)) (node (node (lf 5570256915) (lf 3375473) (lf 5570256915) (lf 5570256915)) (lf 837769598262853778) (lf 119311307448473) (lf 13577312605488510992464)) (node (node (lf 120407194820755) (lf 1573016) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117051) (lf 53332690001951) (lf 974953)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486430125394151096454) (lf 9003074083391570215076) (lf 141304359002353))) (node (node (node (lf 1188959098322862084) (lf 3260747) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 1107986125593821334) (lf 14967070875) (lf 9445818464107210014896)) (node (node (lf 14832345229) (lf 12886179868) (lf 14832345229) (lf 14832345229)) (lf 9371806279240076607646) (lf 9371954918371161129118) (lf 17114816747)) (node (node (lf 1026915284114751620) (lf 17047224446) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7969930299079227113608) (lf 135805189808295) (lf 3195139))) (node (node (node (lf 112711552868493) (lf 3539287) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715651750) (lf 119311307530437) (lf 9298240007368016167116)) (node (node (lf 100615985504407) (lf 1245319) (lf 100615985504407) (lf 100615985504407)) (lf 4094124077) (lf 68725718556749) (lf 2023669)) (node (node (lf 12819095703) (lf 13892943916) (lf 12819095703) (lf 12819095703)) (lf 1728707) (lf 9445746397716005191888) (lf 139105067049149)) (node (node (lf 15637733541) (lf 17047249022) (lf 15637733541) (lf 15637733541)) (lf 1053962173398220994) (lf 7047258185) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 15436734566) (lf 129205167038635) (lf 129205167038635)) (lf 909391) (lf 16040960235)) (node (node (lf 9731940489) (lf 3424615) (lf 9731940489) (lf 9731940489)) (lf 132504104607889) (lf 9076798002144061571222) (lf 140203907735727)) (node (node (lf 972861642219094152) (lf 15301927012) (lf 972861642219094152) (lf 972861642219094152)) (lf 864795044787617948) (lf 139103053652125) (lf 1040503)) (node (node (lf 1008911880251736208) (lf 16912924796) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 125907840311429) (lf 13134568226422340206628) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 126458199326806) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (lf 499749) (lf 977398781112287384) (lf 132507192107241)) (node (node (lf 981871590655615122) (lf 1245263) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117039) (lf 105784551419033653416149022) (lf 8389615723)) (node (node (lf 6778298403) (lf 1572931) (lf 6778298403) (lf 6778298403)) (lf 12101532530700077023300) (lf 61029942616135) (lf 141304358904001))) (node (node (node (lf 110511187370117) (lf 3277139) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 14698602707) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124558541550665770) (lf 1810525) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 117658213859356) (lf 4228112411) (lf 4228112411)) (lf 141300197744817) (lf 1585320401457348688) (lf 16846119099)) (node (node (lf 11745419427) (lf 1695939) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443753096) (lf 9076843046387410583718) (lf 3326211))) (node (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (lf 1369121227842879504) (lf 121510330671253) (lf 1957999)) (node (node (lf 118208171532435) (lf 1490951) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 105181121517887267174711324) (lf 2007219)) (node (node (lf 12953313437) (lf 126455380754476) (lf 12953313437) (lf 12953313437)) (lf 55530505183301) (lf 6778806307) (lf 139104664395965)) (node (node (lf 15637717129) (lf 117661166649416) (lf 15637717129) (lf 15637717129)) (lf 7315529805) (lf 15638257893) (lf 3293455)))) (node (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981860438178) (lf 16913129596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1958095) (lf 16040943843)) (node (node (lf 11879456905) (lf 3457387) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 123709622509781) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 16107233392) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 9298167940976811278492) (lf 8523800663)) (node (node (lf 2886000675) (lf 13087752250) (lf 2886000675) (lf 2886000675)) (lf 8412634141899923931268) (lf 125909316706469) (lf 140204578693311))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 125359358771296) (lf 130303739076749) (lf 130303739076749)) (lf 8265082710607389065360) (lf 68727060930605)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 1387141673934684180) (lf 6376104027) (lf 141303419363561)) (node (node (lf 15944730714125) (lf 15033630816) (lf 15944730714125) (lf 15944730714125)) (lf 140200551866551) (lf 140202833862871) (lf 8523833435)) (node (node (lf 6778298373) (lf 1695936) (lf 6778298373) (lf 6778298373)) (lf 12101532530700077006856) (lf 108203214755541699262988326) (lf 141304224555201))) (node (node (node (lf 13490069641) (lf 3473749) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 1744981) (lf 132507057823917)) (node (node (lf 954848893111279762) (lf 3539325) (lf 954848893111279762) (lf 954848893111279762)) (lf 102816351084699) (lf 68725718605909) (lf 974899)) (node (node (lf 6375858207) (lf 131951865233436) (lf 6375858207) (lf 6375858207)) (lf 17248559281) (lf 193520556802128) (lf 1711436586065559612)) (node (node (lf 15503581351) (lf 15033172035) (lf 15503581351) (lf 15503581351)) (lf 1679555) (lf 62129454243941) (lf 3514795))) (node (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 9002984002601856041108) (lf 62129856897071)) (node (node (lf 7895918115861830975622) (lf 1572871) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389107741) (lf 139103053766869) (lf 2023603)) (node (node (lf 15101075615) (lf 1573046) (lf 15101075615) (lf 15101075615)) (lf 55531042021381) (lf 15772459235) (lf 9445872513900345000124)) (node (node (lf 127554490237064) (lf 131954818023496) (lf 127554490237064) (lf 127554490237064)) (lf 14027432133) (lf 132506789388489) (lf 3227927))))) (node (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 14362001487) (lf 58827831877675) (lf 58827831877675)) (lf 13758931085) (lf 1925227)) (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 12618104422856248672278) (lf 110621361578709332567638062)) (node (node (lf 10268893321) (lf 1105999) (lf 10268893321) (lf 10268893321)) (lf 103916399599773) (lf 123709890928797) (lf 1859763)) (node (node (lf 15100780689) (lf 1695926) (lf 15100780689) (lf 15100780689)) (lf 125907840344261) (lf 8634112179769926238370) (lf 69827243663423))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 125358553464916) (lf 59926672416805) (lf 59926672416805)) (lf 53331750363153) (lf 1941613)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 119311441666201) (lf 1974385)) (node (node (lf 102814874558611) (lf 11543969836) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405495) (lf 69825498701915) (lf 16577781975)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 9003074085041039229092) (lf 9445881521099197104318))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5704933395) (lf 68726792233005)) (node (node (lf 5704491029) (lf 3473785) (lf 5704491029) (lf 5704491029)) (lf 855784546461073558) (lf 16846135515) (lf 141303419347121)) (node (node (lf 10537361549) (lf 17046896766) (lf 10537361549) (lf 10537361549)) (lf 7084410014100092207262) (lf 140202699612319) (lf 16980599019)) (node (node (lf 15369347237) (lf 15436611686) (lf 15369347237) (lf 15369347237)) (lf 119310502109321) (lf 127008828350631) (lf 1157563658807279808))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 1531270608053633044) (lf 139104127590573)) (node (node (lf 1252017190627065862) (lf 3506559) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 9224218816401005428890) (lf 68725987057741) (lf 811059)) (node (node (lf 10671579287) (lf 12886310956) (lf 10671579287) (lf 10671579287)) (lf 811075) (lf 15101305049) (lf 141304224768189)) (node (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794243) (lf 7047274569) (lf 3293449)))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 15301640271) (lf 129204361732267) (lf 129204361732267)) (lf 663631) (lf 7449960491)) (node (node (lf 3288473609) (lf 3539301) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 14563877013) (lf 14362402902) (lf 14563877013) (lf 14563877013)) (lf 139101174472877) (lf 139103053717709) (lf 16980549845)) (node (node (lf 15101075609) (lf 15302312036) (lf 15101075609) (lf 15101075609)) (lf 125907571875973) (lf 55531981545509) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 139652204838996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132505178579145) (lf 68726792478821)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 499763) (lf 123709622395033) (lf 13577312605488510992432)) (node (node (lf 120409073901723) (lf 1245251) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372719) (lf 69825498701855) (lf 25233899624)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 9003074085041038983332) (lf 141304359002337))) (node (node (node (lf 9731907717) (lf 3293515) (lf 9731907717) (lf 9731907717)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 14430150867) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 1107989974220062870) (lf 14698569883) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 13087506460) (lf 14832607389) (lf 14832607389)) (lf 106115691421873) (lf 9371950412022486253726) (lf 17114816731)) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (lf 8560226109437932765320) (lf 9076870068535266394310) (lf 3227907))) (node (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 121510330785989) (lf 8855504637150434525356)) (node (node (lf 118208171548823) (lf 10470088732) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 51132995575837) (lf 2056437)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (lf 1859779) (lf 1859683) (lf 141304224719085)) (node (node (lf 11879637129) (lf 13422420040) (lf 11879637129) (lf 11879637129)) (lf 1679437) (lf 7584161865) (lf 3211535)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 16107044943) (lf 129204361715875) (lf 129204361715875)) (lf 1712335) (lf 15906726115)) (node (node (lf 1187981) (lf 3506535) (lf 1187981) (lf 1187981)) (lf 8855301943827497320592) (lf 9076770979996205891734) (lf 140203773485287)) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (lf 1135012671898730652) (lf 9298167940976811344076) (lf 974951)) (node (node (lf 1335331) (lf 17047142526) (lf 1335331) (lf 1335331)) (lf 125908377182341) (lf 13134550210374361710628) (lf 141304358756543))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 131955757547606) (lf 130303739125925) (lf 130303739125925)) (lf 123709085524113) (lf 62129722662989)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 499733) (lf 1008925627905540248) (lf 141303419363565)) (node (node (lf 981886983952629915) (lf 1695896) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117023) (lf 105785658228184424664121374) (lf 8389615707)) (node (node (lf 3020201989) (lf 1597632) (lf 3020201989) (lf 3020201989)) (lf 12101424440460528091144) (lf 61029808365639) (lf 141304358772929))) (node (node (node (lf 13490004101) (lf 3375445) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 14430134419) (lf 139104127639725)) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 1007735)) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (lf 17248559295) (lf 1585320401457348688) (lf 2072701)) (node (node (lf 12282290339) (lf 14228676692) (lf 12282290339) (lf 12282290339)) (lf 745549) (lf 9076870068535266164902) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1369155862660497424) (lf 9003002018649834406084) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 1491079) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 123709890978005) (lf 2056439)) (node (node (lf 15100797085) (lf 131952938975276) (lf 15100797085) (lf 15100797085)) (lf 55531042054213) (lf 7181492323) (lf 139104127525053)) (node (node (lf 96768164659336) (lf 123158724870216) (lf 96768164659336) (lf 96768164659336)) (lf 6241755205) (lf 132506789404873) (lf 3326223)))) (node (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064430763) (lf 17046683727) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1712209) (lf 16846282987)) (node (node (lf 14026940553) (lf 3244397) (lf 14026940553) (lf 14026940553)) (lf 417811) (lf 119311441764553) (lf 9372026984762366017742)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 9298154428528259072156) (lf 7986798679)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 130307766132933) (lf 140204310388927))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 126458870415456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8855446076609906966672) (lf 62129722466349)) (node (node (lf 1946329107) (lf 3375481) (lf 1946329107) (lf 1946329107)) (lf 105015642841255) (lf 8255168603) (lf 132507192074417)) (node (node (lf 10478164998020038606868) (lf 15302066276) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 140200551866543) (lf 123710025162911) (lf 8523833403)) (node (node (lf 11611185315) (lf 14228652116) (lf 11611185315) (lf 11611185315)) (lf 119310502125765) (lf 108203214782563847118569510) (lf 141303419248833))) (node (node (node (lf 13490135177) (lf 3490133) (lf 13490135177) (lf 13490135177)) (lf 16040468655) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 954848892909928580) (lf 3359103) (lf 954848892909928580) (lf 954848892909928580)) (lf 7010609527555859234970) (lf 68725718605853) (lf 1007715)) (node (node (lf 1302683) (lf 138548935098396) (lf 1302683) (lf 1302683)) (lf 1153027620231151792) (lf 123710025212121) (lf 14020088513050138345532)) (node (node (lf 15503646887) (lf 15033983072) (lf 15503646887) (lf 15503646887)) (lf 1794253) (lf 7047274597) (lf 3547567))) (node (node (node (lf 1695889) (lf 3440993) (lf 1695889) (lf 1695889)) (lf 12953460911) (lf 9003002017000365523092) (lf 69826572574767)) (node (node (lf 7896026205551422750854) (lf 1572999) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570745373) (lf 121510733455517) (lf 2056419)) (node (node (lf 10537345169) (lf 1491011) (lf 10537345169) (lf 10537345169)) (lf 97926090784102505085681668) (lf 15369789603) (lf 9445872513899808129212)) (node (node (lf 127555161342088) (lf 138551887888456) (lf 127555161342088) (lf 127555161342088)) (lf 14832771277) (lf 16175145189) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2477108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b40e482cd0fb303a400b4783944227b417582ef05da25844bc8a610cd61e0a2c7c3710e621bfc37788bf11821f843ec88b710321bac15e81af0b1e16b45254c138f7a27325e5c74513da28845ba87470e021bbc5e5458d8e961d144d9829b13da28845ba87310dfe1bbc42b885910be1f843ec87dd116e230440f86eb0e5e0af42ed858d035e292c33285a6909b075c16447d387b21f4c4264c1184c2069c111413982ce04e2607c38f0b552f7e2bd85f517bd30365f681c903fa169c2d5840500520e6a550c17b1541302e07882cc981315ec39383a90be61752603c5f503f1301638e87330a56138c3c78b6d0eb9300638582e908a23002601c2e105be1d54600c16702692dce5b9877b08062dd25f7c4fd17dd2ffe4708862914f0a8c19382e29057102430d83ec8fe71fcc453882a97fb17a431a8bfb8e5e2fe6535875a97ef07240fe4bf582ca2fce050808a97e30e4423b4bef88a211fa5f6c71103920e5c2d54beb8d1a2fa632786ca97cf1a2c2c085ce97cb14e45f1c45509212f86076808a97bf07042d34bdd8502022a5edc64d17b315f42d24bd783be17525eac0d708f92f4e02a838d07a12f4634881df0ba12f2e53c8bca979f0dc45734bcd86661e8a5e5c38508ed2f2614a828301152f1e050825f01151f2e3e5884707b12f1607883a9092d2f0e33d852b0f212f062b88594977f10a43594bbd875e17ec1d54bbb8e661d6a543c29b05e20af4543875a96e71dfc3be864f0cbe2dca5dcc6090c1a164a5dbc443090d2ed61dc809107692ece0b9808a8f2715c438d85ba8f231e4c36b879097631cfc16a46dd8dba1b8c3c74baf8302060c4e14bad84d2097c0ff4bab91ae2ea6462885a97130a145c4477f8efe1bbc3c14231846218cc32383d8974f110424a4ba59732022c091833b05c52e661068b989747099c0ff4ba18cf61ab25cfc6ff0f012b3e3d88ace973b0ea424d4b9b90920f625ccc33905c12e5e19d808a972b25ec176896297270cfc1a0808a97231d2c3a887c0971f2aa415e4b8d938a19644e44b8b938a17a44e44aad854a2ab25c4c1bf03ed2e1e10882e6970b0354289870f089e11ea59cc2a302460cec59c432b86520caa5c1c52b0f1d2d6e17182e702c62d6a5c0c27901152dfe185877c96fb0cf41654b7b8fc2237c3c74b7983b60ce41634b778e0a11ea5bac74716e71d241f64b718e1e2dbe28983110ef92db655e88d096d70cd419b808a96d307fc0cf820096cf0c9c1654b6583ae0b325b1c1db01152d8614081fe96bf0a240e38200954b2a9415e4b5d85560aa400b4b5b84c6022a5acc1c103f92bf61878afc96af15ec2d24b558cce169a5a9c6590b4d2d4614486610da92d3e3808780969b101420187789697077c0fe4b498e8a1de25a3c7d911821cba5a2c75105d12d0e1d48727092d2d0639986430eb52cfe0eb8016967b1ce43ae4b3b9122165a59cc2cb166f1bdc1714b35916a2362599c16306bd2cc64e38b2f95d62712596c711071616aa595c1d7054a0b32594c3330e4a1e8a593c017164b0da41b583d0964729f42cb4b2190be1cbc3ee88c886570cac0454b1f911622d442e4b1d83b62c4e589832f16371bf41674b1983ae0a941634b1784ba2c560b1808a96270cbc1634b1184fe076c0ff47df8fbe2002534ca69110d2c3e13f808a961b22bc585c8d5110d2c260e08016960f08040ff819f03992c1619682e2960719843bd4b0188a211ea57fc3d307a20ff41cf4afd8ef61e0c3a38a7895d31c44382857f15d211f257dc72309292be61d485d48fff233c3ff4ac99592216257bcaed08d52bd657a82850512272257ac967052225da579c70d0cce1dea578c4ad019e0452577c4e508d52bb653a88c093af275c00b4aeb8ae2177c2cb4ae9819e005a573c44308cd2b9625683d095c723144444ae1933a23ec00b4adf8f5e270a56ec29103fd2b6e14886d295b31e2c43dcabd10f52b5e33e867715ab01dc1ec87ef119e2122569c2c9059a05b407e446d8e0a11b42d54ad18a261df2567c7450ef522064418880959b1564565c8d31593235443e4ac7889e125a562ca81115d22b655e88ac912b231444a4ac381d20b2a560c39708fd2afe2728558957b238446f4abb918a230a55cc57b0bea174255bc5bb156b1fac45f4ab382ce02dc07d4ab18a561562557c1a3155b0a9c00b4aab8a261e02433c8e5118a219a285c50b09f60fb2554c7df10412a9e2278490954b2a1440f4aa3819e114c23d4aa1831a022a54fc8b70dd52a7600c8002953720ec3ebc0770fae1fda54cc179152f062c0454a9589d61562549c1a703cd2a460be819101152a3e1b88466951b19742d34a8b852601640ff4a8988861baa543c7db11ad2a163ee885e9507091c12281a104452a0646a88d294ff11643854891910a1fae4708890827f17fc1498201013e1b52034c143027e01a408d87eb0fa3000c3e887ce94fb207453dc8b5111529e627e850f07d929de199833d062929d646a885894e7000c1ec87cf117a212a538c5050ef1206e1f5851e8fb71f6c40d4a6f8e721d6a536c0030fae1f52535c8d314d323544604a6791aa2062408c7ed119a2042532c74d0e9e0fb2531c5f903be07fa1f4c3e9002d2986280851507d9297e21184e90ab9297626d85250ab1296e1c5847694b3296452385e3149129662f485df1499) (ReplayFast.packedGroup 6 0x314264cc52112fa063c49447a9837224fa3d3c7a90dee1e9a40dc3e11035148617d84d508ba1d5c28d8cab193232ec290892d12fa1f662ff88ff137a1c946628cc3118632d4462837111ae31443b089990c4e0a8c19e85af059607040e487d8998b0a4c1408bb299871c942ff88ff137a321c641c8ff137a326c4e387170e5e179c4dc805f19062da40e48017155e2b0a290c75708ba1482532c41d082e1b4a290c7b51956146c0c28175030223b449b82910116148419a86950cb6145c53284c30f4d32ee64c84d50eae117428d8cc30f6a32ec14889290666053c1af472d8db21cb42ca4cc385f624b44e281b90c861d8446988d712fa235446288c1111232f4660c72511fe26f42ed85df0bda271c4dc869103be017c2e881ff19161c1c140808b068a0b2264cc75708ba32ac17d822509aa328c64c892d139218f43b088d311ae235446288c1111233044e281b9197d330617d863d0ec2235c462885b11a6235446088ff137a33042ed85e30bde271c4dc87210af6017c4be8c9b03be0d142e88bc703fd330663e872f13821c4c36d871712fa03c423189c706e215ec2fa81df0b4a1bd41664c998eae11741128ca31956135417d8cbb128618f43b088d311ae235446288c110b6222465b892906661c9465f893f1932176c2fa872f0e2e250265fc5e9197b165436c872e993323b464c846306e216bc0e081c9002e2abc16582c901ee077c49d89410bc631f264cc6db08861cbc49d85e30bde250464c8932996f235c462885b035e06e4658893f0bb616bc1b88cb699771d5c22e8cb98302146a65bc2b908d532d646188c1118a235446b885919671d7437084628b5f16bc37885a89963235c462885b11a62354460872f05721b6c2324caf88861222656c7170e5d32ae1ee83e70a2d32a65358760994f00a40fb4ca591a61c5c5a34ca3881219c41f58516994310943594c9f83ba1a742e8452181161a5436686d10bfa0ffc21e451b8a420f7c28d4c9d8e4a0b24167870301e203b43d284c30a95326e2fa81df0af60b2416785d5155a03c41d58bf780ae2fda64cc1df181131c62bd8c70992f23ec0454c958af615f43524c938c420872648c1bf042208fa647c2110359323637686f103ba1a4c2e84c8b8526322602e81fe990f0d141a1817f0115321614d82f10579320e100805f12592f5e37686f117ad211e41888cd108e0f6426c855899031124292848498ff1ccc3c74c7d8e321cba3e4c8cd0f92000a419c8bd106531ee38c85e90e5d31e60ef8c7780be07fa63ac8c3118a22c2639c0e309111f9645e87e498e31c8434885ce98df1c842c1870a98db1bdc3768c6b8cbe1de2634c497093211542a64c67850a0d7a632c40b00e5318e23f8479089e12da630c73918bf13ac3ae4c5d90a20f6262dc6fb08ed3166289847a98af113c24f847a962b0b341658267162931560b284c30aca1532629cc4917561d72628c2f11679120638285d888f311e43798480989f1bdc1644c4d91161652625c05f07a131262718464988f0ea45f285cf0b020fb2622c6e108c930fe0e782cc98570ddc6154c3d884a0ef25bac75f166b2eac2324b098eb62b143594a79874616f2145c28b04f6022a408c275102201da445cb3511151d8e31a875a8b1b163c3b1874514421d1c4f6858d145e29e45ba89230e021bfc37783910b5a11fc0188b09019e251a3f7c7ef00ed30ee1fe86d495fb0a44531458f8e8a251c3a28a210e8e27b42c68a2f14f22dd42c78a4b072230fc4cb458f8e8a1bbc4f68a2116ea163451789cd15fa25e45e58a010e8e29e461d81b90b1e265c51d8719187e0dc420283fd187a221e5a3888698870e8c620c5710b7130fe38086ef08ee30fc23f4afd8cd62bf25e5c7450b1a28bc2568bca94fb29f415e4c3f924627b406b80cf002e1c0c37b810516c930f62cc8aeb0c72294452a85f90fc130ee3a2858d145e27b45108b750bda30ec1c88a4a98771d144f68a2116ea1bfc37785db0bde17b452a8a4b0cbe169261cc25b043d30de3978a69178130d637285949867101c2d64c318be2169a617c4250ab930b607b82cc9097212c1ec4c2b8ae2164a544c57108861c7c2338a8910ae238445b4c2981e2125a613c3770bd6166209cc0b7027130960638c2389ca3072610c5970dca119a60fc37715cd30761bb846a8b1b1d142c6858f1475306e38b8a5098271bfc37786010b4d2a5e07882ca94c317d42d3458f8e8a288449187030dee265c4a389cd01e22c741658331152d16363a5874513661c64221858f14c2258417780c70b1a304c23284e5148929863a28a608b1f1d142c78c19818e2584530c9470f0706044e6458f8dde1d143a3874b136627b45108b750f061c6414d858f0cbe19943358a55149625e42f4885f8372206615e87dd968e20622c7c74513da28845ba89cd0fba292c2c785db0bd217b452a8a01085e1f8614886d48fbb1d143a589b30dde1d1c4f68a2116ea1e0c4a3899708861c644918a6106e21634233458f8e8a1d2c4d9829b0dde1d1c4f68a2116ea1e0c4e68947132e110c38c87310e061bdc2c7846710ae217c3f087dd116e207c37582bd0ae206bc0dc8a5112f2077c14282cd182f041c0fb458f8e8a1d2c4d9829b0dde1d1c4f68a2116ea1e0c22187190b1e1cba60ac6030da9298638186ff0dee1bbc2d685a50382)) (q (ReplayFast.packedGroup 6 0x328e32e85ae99070a8c1838751067a05241714c5585fa0bc44a54c1b826a0b8a5b1c5ef0e5d2676299853115a90fe61fc846285cb061417248b78f6a1a4436648898cea1ab242dc65d038e16ba428c9cd0f861e3433a86cc906b19ec4d6449994d61d72249c4930df6126222fc4d518a2117c4d982fd0fe71ccc3ae451f87b60f8c28f47d59252211c4be45b38fe601da172c51b061a15e40a481750116083416fc2e50e060b7a2d4c715132d162e26384c905c515e61ed83e30a2d148638c898a8a1726a44d9852b134d13ee0e28200873f0da41cf445f933a142c4a5442b8aca06445488b6b0d2a1e9a1fcc6e508be165a1f8c0eb09290f5e4e285df138d0ace0e3857b0b5108c6290842b09f625f4290842b09f613544e682fb0e661d7446988d511821c543978521085613ec26a892d139a22244dc805f0c060bec399875d11ae231442d88d311aa21f446888e111be22dc38a88ff137a26ec4da89b7056608c4394872b138e27041d785df08861194375846301920dc41f883cf086a270a118c4d50a4210ac27d89cd05f61ccc3ae88d7118a216c159892d111226e430188dd105e203446988d51182234447088df116e1c545b184650dd6118c06480c3057208c42c589c484631ccc38a86eb0ade24b447f89bd136e08c460d89c68463162439987150dd626e449689bb136a26dc47e82fb0b660c742bc80030faa20b441a885107020f5c1fc823104de320a5b1c9bd0882110c4e084a701e2315424a45b38f1e1e3429185b30dd6110422189c1094e2d76078849491130bec399875d11a6235446088d111c2237c38a88ff137a26dc39785db0bce17b44e389c50e52077c2bd888889f713ec5b18b5c975b110c2324b6385f62abe22e8757155e1e0c4994aaf89aa1ccc3ae871511a62354460872f0bb611743ab85e70bda2abc3c18928955f0a44423893111da24dc4a0893f0e52077c531857b03f217540138aaf03820eac616801685671ba4159846496bb211c4a34b47968e234a431c2cb059203b45b144fb8eae11744318b5d09f5218e38a886296bb0bec26a87571186231446b875d0e66218e3c1894689f70bec1128847128e218c21a87bf09aa1ccc3ae88d111c2237c49b88ed12621d5c30182910da6328c33a84fb098e13243c6831d06be2a4418c8265175a0ba402b8b5c90c7135417d8847128e1ccc3ae88d111c2237c431893711da24c43ab872f12523324663894099930a4453181df0e52017402b8aad19320b22663c5db127a24dc476894712621174663893b088614ac3c585b50909331e28d872b030a05d4045832f1622017402b808b155a32e60ed82c8996f135429184c30f16155428b8675083e10243674ca38da61b54204861507d9211e3ab845d0f050fc6399852b0f16155430683f1108e0e02623c03101bd10ae22e8757085627244a18783831e32e2215c52105f6135431e876111a62354460842b0f061fdc3978c198bc617bc4fd47838f060bec31e876111ae231442d88d311aa230460c872f0bb6311a60cc6db0e2a30642324c4785f618f43b088d311aa230446888e111be1cbc2f485ef13f228044f88933120a260c4e889f50af61ccc3958c1b83be222664d85d110f30c7433a878c8f070bec31e876111a6235446084830e321cbc63d85db0bde27e44f88905130627442bd81df0e520eac2ea442b89aa0bec31e876111a62354460887d11a2238446f852108ba1d5c215851b10f21c64397888918361e0c4a34c1b8e6614ac3c586ab0aa91e0e2ac852b0f0522265d7893c90f313543ab845d044a10ac65185210a3621e444485fb183606044e04c1b894e1c9c1d48ccd0a2e22be26284c30921222617d863d0ec2234c46a88c111ae2314444893b196e24a465f81df181224fa43cc2fb0c7a1d8446988d511821fdc39788790bc6250243cc2fb0c7a1d8446988d511821cbc0c085e3138d1fde38a8c1a8c3b271c0c089408857135417d863d0ec2234c46a88c10a4210ac0c789cd0e2a18744e386998bc61cba30ec5210856063c26a82fb0c7a1d8446988d51182017c47f89bd136e17ec30e89c112fa31ec0ef8729138a07fc64d825d15411876257872707522f9466683d3188e0fb42b084370d32331c24c442b8aa20ec426a82fb0c7a1d8446988d5115e234447088df128e23ac49a8733199224ec215861d128110ae38a867b0bc61e2c3c686ad0d5e0574049827100ee1fdc416887910a614d41eb842a8c3b128c49b89310e4e17ec1d48be5199a311c1f6861d0baa077c4944ccd88060ffc1e54cc985f618f43b088d311aa230438a873311a2238446f886308861cbc63d85db0bc624fc49489410af61ca40ef85d10baa19d41d0878d09120c7407182ce99330cc4197808a8a43148417d8c990e4a15ac664892d11da24dc19985650f4a1c0c16481db15212c3e1478b0e9993063c664461f8e4a1e9c3d2841d0e06187c16481df0d4133263928cc90e321c5c4e089c7094a14f407881df092a1c241664cc991fe26f426a8cc90aca063466642c3858607da666c72519961e9c3d286950e06022c07682ca967f1c9402c8053155a332c16582c901d22cfa665c343068a022a664c8ff137a1c944e4863d0ec2234c46a88c10e5e176c2f485e3138a271c2bd8c9f1541331e077808a998b110c397848919872ffc45f4cbb94d6) (ReplayFast.packedGroup 6 0xeae20c83aa875b10641d6486b921221aa1d3c411074d0e9620883a4874f0d8c1d343a586c60e921f6c90307d9005600a83ec8017002c1f6401380260fb200bc9e7002d23364ef8016918b27a400b48bd9262005a45dc981002d22e64db8016916b276c00b48b393ca005a44ec94f002d226e4f08016910727b400b487792d2005a437c9d1002d21ae4ea8016905b274c00b43e787ce005a1b5c36b002d0db61b6801687bb0f7400b436986d2005a1b7c36f002d205641688148fd320b43f443d990ee0f6203bc87700ed1f9e43b87e6900b22f440247fd917a1ff23fdc8bd0ff520e645e8838905f233c5cd4003919e000a3fcc8cf0ff11fb646687ec901b20bc4064841918a2102407c8d5101d2156441886a908b220c42247f5916a1fd2427c8b51165210e45a88428983238426046eb91761baa407c8b90dd5184e44d86128feb227430944c190de1302226c85508990f6642783d884b3203c12c40778fea01da3f6c7ed00ed1fc63f88076974b002c6064b7385462e92118c41504612c961b48b7295d30dbc5744aff964a2bfa645c6031915321e3908c9e856717d41594bd3895a2f4a5f5c7ad17d52f062ef8bc0977b0dac5de4b9985462e625bcc2a316f12d7e2ff8b5e83a700fc0e940e7807a039a226c36508991a1e20a868687030d841c04685882a1a12344c4150d1114d620985348a6f104c29b438386c20e0a1bfc36106fd013601d804c874f01041d343a580820e92216c40f0859320e2fc8c8c980b107464a47cd867a1f325e3c41d178d2fd620d8bf497df1c3c5f7439b86d20e6a030c04300c110f620b843c887f105c21f40fd808a03f207fc04501fd03ee02280fa9527098454946a1883a1a820f3c04703cd153620d854c88b70db422d439986d20e621cec36907391a7e20e869e8d471074351458786de161a2a7c41b0a9d152e20d854a875f0dac1d743ab86d60eaa352c41d0d490eb61b583ac976709946494ab3808a2aca5cbc67b167f15c42dd48c38dae1b6c0cc48599186230446288d511ae216459acc450eb92c5e02c8c98955f1c9c1d485ce955b0ea462547cd8e4a1d443d545b38b660c8a001c7cd00052a7e02781f6953b0ddc4638a7b0b3120964178824904723844114a9181422c5a46fc57f03592376373859490a303dc165484980be26e2423c5e70e5d20864708a9e9037084417047d58ea60b82118c3d90d0a212446788a283072af445f414d846205340c189668857148c2484183908e249a0a6c7d5029a060c142842a8f9f1cac07c82ca8c1f1c0c3d2451f898e130c3d2445f8812102c122442b908e1d5c22e851f1036146c26a842b0f0a183c62a845f11ba2494476892b105e031c14d8821057a06bc54881db03f2176c658460f908e183c3ab845d0a360c043e74809808a011c491872505a110ae423860f0eae117428d842b128e1edc39285650c3f187c3d281db10031c0c16447cf8ad60d7a215c8470c1e1d5c22e851f0a361efc2b289470e4a10ac3d280450e060b2a307c75708ba147c28d819111da32620c1c92d0306053447f875708ba147c28d82791541060e26a87d5029a253417e80c70c1e060c47f89b70eae117428f851b125a2a840c681db10c60b3c5568107038a07da307c7250e5627344e08733062f110c0cccb350eb9060e0c1825d063a05344a680c705fa23fc4da89b711fa1d5c22e851f1036146c3ea823115ea0a1c665808b139a0cec0b687330e2a266422f829b11a22374470882f1046237c41082d505ae1e34642811b0cfe183c33d8199138e082c39481df10120b3445e8aad0f9e2a720c1c14d129a031c3ab845d0a3e146c26a818313320c5c49682fd11fe2a841318c5111ba20bc40088210286321403181af047d060e0a688ff0eae117428f851b0faa0ce4550892c829b05340c48182905703c424947839346325a0c1c14d030624b22bcc2a307af1d4c10a82e085cb29ac3ac414d87ae0a141eb845d0eae05343c188ec829b0b9435383d7061a1d5c22e857919561f54428835f029a06140ba87c11056022a469c333059d20ae39281db05921c0c55681c5048e08fc415826509861eaa172c3d7050a0f5c3ea875708ba0b9426a88d30086011c47d891d14c607fc62889190bb63292469c75708ba0b94186857919561354428835f0f0606140ba892b1286022c1788c510f6a076c469894711aa1c5455788c11992180c397894103f2177c0e3893e90a31d5c22e85790fb3061464c42e5864e1e0c47682e48a2f0ffc20486d087af1d5c22e85790faa135447f83d7167e266439c82f118a2234c46a88c1125a1a644e3851704f20a1c5d9451783be1d5c35387c711fe145c4e6871517fa27140e38c068a2f15e428b8c9c8d331c5c34c45178af2321a1ebc9c30eae11742bc8cab0faa08c426a89c90fb227343998715167e26641788c5111a2234c47088d5125a237c43e88c115ea1cbc2ed8cb70a2e0c7442889b900be298c5af83d690a323fc2f385ed138e27143948c9a8a2f176c4e687150e66270c22e8757180a21444e084090cba1cac0788517138a13142f685df093626e41d489c6967f23fc3ab845d0af21f541518307125a05fc5d286f710c60ce45cb47d9939223fc3ab845d0af232ac3ea823109aa320c4cc82f118a2234c46a88c1125a2bd459f87d914c627144e38cc11959))) (q (q (ReplayFast.packedGroup 6 0x18ae31587350eb536a633f867915a9314e22184e318a5369e566875c804b009401881fc974310942f28ba09b4b1e5413583489af7073c2df487d9af621f2565c5e507460eea3fec75915961552073c7fd01cd368e2ee871b0cf631025cbc5dd172d310e38e867b1885368636c86df05cb0b94397460f8c1e0b2a6cfc7810dfe169a6cec4250ab5366e24b849102de02bc07d4d99998e1b7c2dc4c698926125c634870902e21f3a6bfcd7f0b492b265648462987f0a6461f4d938e76364a6cbc44309091e4e0ff8201039e077c0e389ad0f2626aa6cac44f08ed364e39e8ad49b230dd41da4d8f8742012c1dd4d8d8dca16e26c5c5810e15362606b847d005204526c3c4fd08f5361639e878a9b070e345ea4c978852325a6c0c6d50d96097c3524c058daa1b2c12f8c049aff00d41cd4d7d8e9213f43be4d7b94ea11926bcc52b0aa903862dc8897112a215447284850dc2352a06ec0dd000e03826bbc4e51aeb110c23284851ae729d44324b1f963e118a6b8c66b0cae2e9a2a7c1650a9d35be1cb80310b5d2ef66b78bbd0cae359a6b7c77b0efe1d1c6b3c9a309fa359a6b6c6590ef62c9437f85a49a9b35343d041c38386072c1f44d6b8af617526b4c70908f5359e2878ba69acb11fc2d0878096a717fc5a94d63895a11f26b0c2e905c20c0c09a4d5d84c2357240dc2a91035357e155812705c535760d3821c97bb0a4c5ee4b6785462d9a6adc47708f63566019839c97c3326416482cb03ca2f826abc449089629ca6aac2a5054e0da26a9c711071616ac6a8c6f10e0a11f26a7c69b0f45353633a85b89a971c74295878a958b1d6c56286ac99c31c745ff8abd090a33843c5437388d6339c1b98ad49a93164c372846295b32b642aa4d4781ee115c5a14ad78d661abc214842315ad351637985a4898304742604d438cea1e2a6a0c44708cd34fe2918c7e9a7b056c2ac42a18542111c4074d3b8dca16f269cc68d0e9a1e8269bc84b0aea1f4269ac5f711431ca42c181e30ba1192632483d9114134ce13786ae9a63103c20985549a5f0d941b084629a5b103c20a86ac9a5711543854d298e4a1e925cec7271739349e2bf85ac9a4b1b843a087431a0231725cfcce9173e18dc4174d2391461a22690ca1d002a002c00988c49a3f148c3c74c0d8e921d1c49b800b181934761b885ac9a371c3432c87789a2b1d1c3a48c929137345444d4d199926197c4e44d178cc219ac6894d158cb21994689ca19002a002c009801691372924508865f002a002c44d4d11839e16ea687c719176d240e4818966981b24dc3a38749181933363598ccd08521fba686c4d70ab1342e3d887bd14892b7e56f89cc9a131ebc3d68a409a0f103c20a86b0870320cc1c04d0586da0dbc3854d03884613842aa4d0188ca0fdc2334cf58f7a1eec520453599ea14d267fc31d198d33f61b2836108cd33ee67c89cd0f5a272267cc7b10f76295267bc6670e1a1e0267ac445097a1192260c44509ae149c26047ed8fda1fbc4188003088e119423383f7070133ce20a84130f1533c61b28367104133be33c878a99cb1cfc2978ce4999b1acc3578423199933b639f831f0cfe1e325cfcce90b320dec4174143973e16b2031c14308d6018c1b8803699d719ec38d878a99d318a42b9859499cf111426b846499cb0c843c745f3870e17cc2d24cd799ae238a456c8ad0d5d338e3a386530f01324e4de8c929737002c5cd4ce1874219d42e7483f961620fa66fc85d14f6165a66ec6150d41336e16482cd02da02bc07e4cd9930e005400580131175335e5858594961b2c343574cd58e7e2e0a669c73f198d33462e785d504d21a8a433c78b10ce1212667c42708423292666c679105d33261d083b497071c745c14cc78e3619ec3c64cc18fe220e41d24cb78ae216f25d3c00b174d32c61878bbc995b0c3c655c6610efd3296293852f15a91206240849a993f25b44bb865f191b002c646489b8026226a64ec44708c9324e00a8013001622e2481c77d0e921dfc3358657137a324c00a8902977b268c5de4c9b8c72309a5decc931779325e2118ad4992b124c24a804908aa115c00a836c99271df43bf87470e9219ac0054c8d8026005443b4c0d802a004c45e4bbd8efa1dfc3a387490cd62e9e00a801315c12e6e00a801311392dde2918ba696e721d429a4a9b88222a6c1d34b458e421a5c2e74b378dde1c0423d4b058de22dda549c2a3042206fc0eb81ad0df20b3416480ed0672022c02c828703ed2a1e10887d500290f5e15583d70025296e24984950e4e0eb24f6c7110afa1c2a4f4c2a3067a2d124f3c2ab05520f9a14fc71114b50a7614e829f0fa12796204840508fd27863aa894f05c5277e151833d13b71d4417049d78ea22c124eac5731041274e37e8b3693a3149c2958c5d0fa611345368575104126de38885ac93030aa417349698dea1c2423f45d38ba61be42eb494f82620f9a498c6f50e120aa4485c36908fd24264de8215001626f410882151207004c45c48f3860e2dca477c739150d005e48e8016919b244c46648c5923e231245ec8ed117922ee47b88ba917323fc45c48e19216275a45ac90f116922ce48c88b2913b23bc44e489b922a226a441c923110521de479887690df241443748d588322ef21f6c90907d920b6483882c86d701241b548cf808e2a4a1d7c419075d) (ReplayFast.packedGroup 6 0xb2270dc1f9004e07fa426c2a510993866382847e9a7734ec2444e1780ae0e3c1e74e099c12066265ec0b71979380670082c903fe017464c4e1585460c9c16481db1b91384e02b8e118392080243ec4e510f9383e271852b0e66235c43f88e50eb215543548d4a9c1b10141cf4e098dd23822705c2a5054e22e2704cbcd0579381e1d483d09c0b135443d4e0384c60872700c043008e07fa6ffc41f0aa937f6193835e9bf70cd434a87a29bf318d46fbc5710bba165243ec87d0ab137d626a8558972f1c6c5cb4da7854e32646d3808a9be3107420d87a09bcf022c5b581650f49378630a86a49b4f03cc1654d7180be0802234c36506c211a2695c05d04012c963868659164a1dec37f85ac997b059c07e4cb18ba20f0c2ec4c5f81aa30ce2568478985b0a940f182cc91bb237415e4bf380520e7a5e6c81f0fb62a1446b8b3497970a941b5409d83f202740fe4b9b87d6188417380b702692d3e0638938963713ac6d34b1785fa272a567c73318bd2b261538c2c953315ec0e481c106d6175252dca4b1402309451749b192a62e6a4cdcac90aa90b1e58d82c681c30e8c38e852b01c21b7c372886691f71eec56d48f982be2fca2ebc7270bf60ea42eb48d38e961d54690483584c6099c0d647c98e9e1c8c695440d881a30ca179c2f305ad1e4e00a801300160fb41568d048e5b31143ac450b8e6a18bc3ad44e988ce1b942c94105820a24aa26dc4db0a4e1562082c999020a0be44b2828505d61cb44d88de71352268c47d897b11a613a402f850b0e5e22fc3f58abd0f92266c4d787930bf626b42b888f88f2707fc3c981df1069266e14287bb0cc2180c36a843919320d7a47cc8d3050a19ec2dd81cf03ee2e240e28ae1054e03a416382cd063a1cac5e189a68f9326c44d98bcb0f622f32285c5db0bbe07fc0ef89ac89d326646f389a912f6234c082872d1362267c2f6872f1182232453a888109d230944d244e9933e0be44b282eb135223ec3e487b10f7626bc21288f909aa266c2748d9d0a46142c0788a5a91f326a447c85550a46142c395844f16b9266e38789a30e0211446b8878091f326a425084ad0a16267c45bc4250aa913a64d484a1095a142c6ce899e820b2664495810511a625ea082c99912561cb44d88de7135222dc27289a50e1e13a426d84d512f62a6439788bf119623043f58abd15522c2c5a78b17057a0a6437186e70b2a165c313837111f225941878acf0f0226b438086f703be11fc23b8105059923e61b886270e5a26c4387899911f2266c4d086390c6226bc42587bb053a1de41bc8701133e12b423b4acf8e1e0c3c6588acf0f021eec4d98701135e19ec23b8d4b0942269a58bc9990e5a26c42c481af037225941428cb10f621eec4d989af162e32f44d64b17934623ec0ef87291bc22c5c0fb4b4f9bce26a427289a509d2136c26a872d1362266447c899b134202f405f80c505722d3c4d787bb1be234de2b98d369be31c3c39788c1161616542cb862706e21de4380847e969f1c3c47c899b134217a439788c1161633a442587d10aea16542cb86270c720dc44b2847f061e2d3a167c28f04fe326404580ed059d37be0748af09a5303c439584a1158d32f62b8867b0b76073c0fc81f715fb017c30248b7933225ec49588d3116e2a662f685df0bd2267c4d689af00be2bf2469c7130e2e1c6438a89ad134e26cc0ef80f111a522de4cc897b1256268c47d88b701e22c7454c48b79332379c4d4897b0e5e232444088b70e5a26c42ac85230a161ec43a28d28952b02f415e48b7933225ec49589a311f637c2396cde71352266417e84eb1bde1cb41488285135e259431a81b90ec2235c5718abb19791cb66f389a9125637bc27582fd133222dc4d786350ec2235c5718abb18fa269c4bd872b0e5e1c5c38a872d135a26cc0d783331bc122de4cc8de7135237bc27582fd116e26b438b872f1182232454088810eba1cc439989b30f6a25ec19987250f4a148c54a4df395761cba6f8c18b193122de27582fd134623ec2fc88b711ae2aec63e89a712f624ac078872b03be298c58b82ce9bdf26642f685df0bd2267c4d689af12560a4402f8a6312f522de3b0875d0c4e1ccc45b89b29bcf26640c7892a989b31345a04db38e42379a26fc4df1b6537b626a877e9bd7136c293855497c31ca45f04bbd8d1a2ca23e4c2eb05f22ef44b2437f8f9220c41bf4de994d216526f3c69d066a1e8a6f2c1610229378e0ef81ff022a05845ee4a718e1e29c2125c24f049616ea6f0c1df059e0b240fb80e9054a014c5704ddf83be1ca41644ddd859a1c2457d4ddb80be0f4a6ecc1b50fa1375e33083149bab17c46e84dd3818e307a6e8c57b1b9f1c342d24dc9830a37226e6c68b0b022aba6e5c68b0b0217426e4c175011535b63868d6c9b8f1c343be4091811e02443594bcd91f60bac307c7250c1e2f325dec70f1779183e199872506be183c5e34dc580360e0a638c5f118e1370e048855a9b8334ec2424125824a134a439c2890d9918ce39a86330eb514de43985369b7f0dc423b487b8f1e21ec2ac483f907e164a456c8ad0f1936f606a84789b772ffc6574db98b2620fc1da4db78df611f26dac4d91b671cdc3ae4db18eba1d6c1fd84d910951496296852515a936be07182cc9a9b148c6a6460f82c205943074dad81460f326d5c37108fd)) (q (ReplayFast.packedGroup 6 0x29967578a148d831ed451089370e2a1064100805f04662854360898691f725b450c83e5082e0f6c20e89bd052229943698a110ce617e447d8a14822725b450c811312da0f941ed8673143a26f42ff810d142a189c1488a650f6a288417d8bbb11ae2aec38b8419082e07e411985a1079e017c49b411394320f8c1f28113113537c63928df080ff28641f183e500fe342c64f889b1aba044e08988fb8c4e23ec301871703722f0458588c104653ad60c7893691f7105c20e88fb137901fe50c808907ca0f6c03f821d1aba19cc0d089bd1d6a29962ff829114c93ad636386c503f108ce42389f080ff3ad450c8a1d0c4e08cc32e8a1100fe29944de87b514421ccc38d85df047337cc46b87591c4624da03fca1900fe1b1411c82331d66261a75aca19142a17e47584eb39bfa26f2758ccfd1d5f077c4c344818e4e1202711c3e307ca0f6c0c78181141a13ac4d8407f81120f944d18223043e00240d081a7046626f403f8113942a04362fc8cfc80ff197450e82f11422287431383e300fe0f6c0fb81f90c0627c41ce80610302063c0868113141a147423c8e2314093ab63d887a69d570c9c4c34ea9838206fc3374e3d860606141958e3c9bef05b4723808a9923309c2f58ae3116210943564b0d961a37da647c14d137d2e1e39481e3059110ae3f58abd1b4633ac1d0842a9703097c3514a8783b2323a11ec211001e00245c38307047a2a1c16f80710246003c648828717013a9e122823f0c4e06bc2ca423d847a0c1c0078a9119212b463a589818e1e2b42479cabd06971ccc5c1423d8422003c0048b87060e0aa4038806b002a0cac5c9858513021d4c0b488f3069620d4135823d0c493a96335865700293a8e1c2851108ed3a863bd84090ef93a7e27e850f19b12e1e18381290eaa279c5c34e9d8e96338c3c0866519b1276e19689da9d370ca416f4b0d8cf62c3274cc7031bf53a5e36984010d993a565358b409d27177c3974e9189c60b92747c5ed06ee13a2746c64f0efd3a2e03782469d131e3c12b878a915301dc4544219865208641704e258c860ddc7124e87830224a24c0c75313013a1632685a69d071d5409482e28fab186c3ea4e818c9e33621f8c45707e139fe3208e7d89ce1d8273dc7330a162eec3ae864109b22b5273cc7e9107539de33485ac991f0aa42c181bf191d396633186511a4135163a9861b05d1341e3828d4499e31c3c27e87788fdb33c43f64a93801e2a4a5e2c72b1789278600689e099fb106420e85d2959b138c399875d0a562b324e8c8810ab11fb620989d088d333f43f6437388d20dca56bcd0715ad379e6f88de69bc717e46f14e358e3e39da717c3611c5d333e2098cce9c4717847114da9882a36a264bc40f192d149620985249acb1c346b2499d88262672433c71d10cd32962098ca49b1b1c7c6c64b9b8ea62e6a6d3c70d1cb1355e0068da686ff0d841bf4bf786ca355a543c2a9150d2c5670f8b14974b2fdc5d24bc5894e2f1254cc5f51531318617b8c60988717746214d9f8e1a367a0a1c70d028513063a184c092630aac49849e18eaa278254fc287153d2f663888bd885831bf41604c2b8bc230aa70bc6011c2d384e3008e129bf71ed46fd4e1d8e4a3872614c72b185130c62bd8c3096a71c345a945f38af617ca54dc0411535327e6858c9e95931cac5644dd58e5638d26e6c5f71b99345e32c8dd499c71c346714d0b8cae345a56fcd0b15bd32b63dd8cac968b16045a24c8d92da32325d3c9a3174d234e3a988d291ab012446a43af80920eba1d6c049075939de1d184430ae217841bb8597110a22345ff8845150a12241dc846701c6012c05e811481ff379407f4e75842a0b9a739c38b08f939c632b877a9cdf10942f283b49cdb0de40de85969cd715c42f085949ac30ba40b38d609c070ca417381a10439278609882ab0022001c1f589e11c060b9a734c5e5074636365ff87eb1b1a1222733c6f90dda169a732c1df0e5235aa731c28f1a55398633382469cbf0ddc2334e4f864e0a8c1644a9f838a2a7a700c72b19792be62fd872903be0ea457c85d5051e09fc72743c389360f0c24a4af983be17ec7008af897ef18045fb4e018e0e1be40ef85fb1c01397630085a497b30e2c3008bd89cb72aec34c47d98fb238f272cc3970b5a050c2be84fd0a1e002a72bc8c9110239562958d9c9ad717d46b54e538ca61dea728c31d19a92a3e2b786e5151e16aa160c7090582126a727c7071c95393658881db04fe393401381f895a7387c56943ab80920eaa726c07d00c22c42725cc990f9e022a724c09d00c207f2723c2a303b60ce41644e4591023672688cd110591390e18885150efd390638484909c7f06e431c8df698cf0c3c633404f851e013c1004e3d86be09fc6e44e3b8bca19ec0704e398b0607642e84cb78bc232da360c1df0ba61b040fc4e37873a11fa71ac45701ee126a213c4270ab538ce183812702a529e62f0857114f138c62858db09c5f0dd41bc8a7282db0b340b682c89c5b1ccc3c54e2b8d9a1b4c20080a3087936ee0718dba9c531d4419e87a28dd7122442a86ea8c2719dc103861294fb18e40dc8a7d1bed389e15380fc9c4b1d7c46b8ba915c63522711c4e31c4630aa659ca75150232ca711c88b0ec1388623e847b08060e7270fc045008e0b3214bc1f9013a0a5a70ec1db0686) (ReplayFast.packedGroup 6 0x76c0454eb986160b8a751c44f093e3a8a5e5c2a71795392e3a68e4a9d6b002c009801511691b06282844f093a1c2c3608d949d63004c005801511993abe009801511653ab61cb83911d570fb4753c013002a0da2752c7b50d222ca2745c013002a002c4594e4b8d2e2ca25b7c7b116dd39262bf870a9c7b0e4433485ae940b14445024b7d85462df270ac0af01b5381e0f18ad29bef0e3423c4d199392193c68c4de38f5a346a6e4c65f085e1b2a6d3c0450092125a6b6c045008e0b1a6acc1cf1aaf0c741634d218d22174267ec50f19253346382846f0b592a360e3857b15191b1e22786c680ff01fc71e4ccb80fe37da57cc07f15f12c3e03f8b0e997701fc752423d80fe08f247cc07f11f1326603f8da6859f01fc1674b2580fe2c923c9c07f0f25325603f8e1498d301fc6ab4bfb80fe392a3ecc07f0fb12f8603f8c6897bb01fc6f14bd780fe37225e4c07f1ad92e4e03f8be096d701fc5ee400b80fe002a009c07f00250f5e03f83d6851701fc1454a9380fe2a4a5adc07f1929005603f8014962b01fc64c4a9180fe2a42550c07f19952a5e03f8b92944301fc5b5486380fe218a50ec07f1629285603f8bc8942301fc55048fb80fe2d6a195c07f0655022e03f808a8db71b6c36b84e311f5283602b83891c0d28264e582fb12cd281606c839308f127c658b894c937b2a6460349a38bf60ea45eb49378bea24da4c3c477006611ea4b6c07f161e0d5407c82c692a711dc23d8b4d1ab124de2bd8a99174a3922435c57b19c633423fac09f014a07fa3e6c35705951b1e24f829e883b0fac27e841c8d8311ec0198d5489030e2c23c43f38ab20fcc2ad441d945a257c28884ff1a41106e28984fd0a1e26c21f2c0e3010f0a8c166407f80fe32ec49b407f80fe021c39786990bde28544f883e5130d10661848780810f021c4de4417874639ba1f2c5fb19f90b0639582a3152d08e633c87f4810f08e40438a210666261a044c4290ab9021e11c831d117e2af403f8089010e1e141608a0907ca268c1a68cd3142a077c24080f1126d0f96755823885833ad416043db818e1192160c239063a22fc55e8a0d19aa3aac4d14239926e08e451082c1117e261c3958729141228540c7807f0cf6178c55e87eb17fe28342958d4b0dbe1b842dd8487039e038c16342398472287420d841d1d590b064c3807f047228745fd8a2107b6285433d85e3117e2af43f583e5039e16ec36f8ceb126e08e450e8bfb14420b04504852b1d5d0b0620c841b01e20b0416543e580fe08e450e8bfb14420f6c50a867b0bc621344608b0b117e106404483e5082e393c16382c90446038c38482a710d61b045088e1713e224dc3638e6914111b0611c8a1d00fe15c471f896d050a07141878ea7004607da1edc419083a077c16487070bb108e611c87cd140908e611c8a21137a106c20e87130d821c5c50a898707b63a2a3e6c7cd137a060449b47cd91822a047588a0d0472288420d841d12a631844d187cd130d281611c8a2100fe1a643978a150bd21c845028a109d633ad44de4a05883210745024eaf831e283265dc6c10e2e1c6450a8a09130e03c4240423980fe26f43ab86a70f0a08e475a87c0940b15ec2fa85ce905718d42f48e90847308e44158a09088601fc4de8937031e283470784e3159a2ea415b8464905708e438a89bd130e24dc395882b01e21b1c25284a716ce1c2450689a3059a138c65d8eae8473281411c8a09089e261c39586c7126d08e638a873300fe26f475c8a151d6228445fe82fb05fa25b44a98285030208e44944eb18bea3ac275cc07f0d323ae44f8807f0cf61ccc20b841b117e230455e8a811a962834254856d09aa141c3f982fd12a53ae603f867b0bc61c5439983a30d3222fc3f58abd1cd216fc66380e3039e0c74163898699fb077c67e4eb787461212759c63b0ec13a2e19987aa9cb30dc42cc4e238c7613cc3b04e038c7a1d6a700ce0305c5120620c841b083a1202363c41908361b1a6f8c2c91c020b1a415c419083620aa5fdc41b083a1d1439287aa94331b8467548fb86ee18d42318bab0eb10436071848a80ff2864086807f082e107447d86ce94cb03a416648fb852226f2157c72b152d08ce27183771969043603f8a19082e10744de85ff0bf2180c1488a11142a1b4438b85710f6a1efc3dd8a21141a08cc50e88bf1182232454088810832261c49b82af0fe6138c5028d29021a2822157c7330832106c157810d10422824220872b0d8f03c424d46c5838a3a2a1f1c1c50056091a1edc419083a1bfc37b85d882271bb43bd410d9c462ac203fca1902260f8c6858e5900fe261c32e8a110c4e0f6c362810d142a177c38b828903f206bc61b43db821a28542ef871705121b1c5fd823985d60f8c1f283db05e23acc5d3407f9432044c1f18d0b1cb20a243138417083a1b0403f86d30bb6261c363823913791b1e39887331be2288203fca190d82044c32e8a1100fe261c0ef8e9314291b0638b8a6480ff23045408b0b1432044c32e8a1107c6342c72c828900fe189c1f283db0d8228845dd82eb05e20bf45d389bd1362261c0ef8327142a0b7c2b885df028e3a9a360c7b51379044e50c811311f626f44b683e507b61eec33987b514421c543dd8a1d0d8a1b1c3138419082e0bec5dd88d7157624dc757805f079e16843604eaf8466)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac1518e1f16f20b0419d8ee49987179c1d1872f1986122a6c5c5e71981242e1b6890a9b132de46b5c1731dc934866b68ebb058d347e22086e11a3e126a4e8c9d111911b6e39586da963f15c41bb8b1f0b2d33066f988e4997f1d2c771436586c60d944ec852b090900f601e80410915324619c82c704c20b8202dc04300b530be32c85fd0b4d30762958d0e91e71ca40ef89cd138623cc4a68c1d13820f9442b88bf0e5e30b425689bf16cb13940638bac87cb270429581df0e522ffc55e8b650dc21cfc24383e5133130760ef872901e2128425382cd137e26e45d284e5018e271460e8ad18bda2c82479c9c3139a077c3948c2f138223cc4cc829b0e7e2d9447188e711ca215455d872f0bb630b425689bf08862d1440783a10ade1752479c9c3139a30bc4e0852b03be1ca415180871c3e0b240b68ccb01c603a4085831d1dc21f144e488f3095a17ec4df809d1a1e2a645ff89c5117e31ea479c9c1138630b4568872f061623ca617c1df0e5203c425084a715923bdc1668ac5137e26e445c8ba5000a014c76889c50bb617e4548872f139207dc46081af038a2c2c64d8966985b26e41d585ed1ad62712568c9c1138626e425885ef15a21cbc479c9cb11e622fa5f1c881185d2f1645f872e96cb14ac0ef872917061e2c18e867505921c1c46a4b458a56365a584c411198121f6201887c958b1ca461643f986ee2c2c53a83f9183921f668b8659073600d461848418e961dea41fc1df0e5217e42ea8707059a05b40858ee0901314ac3cc42319d1208c43c546db82121b6a3ccc44310f91b6e0bf8a1c8db31d1c6c545c38b063b5a013c027006a0f3a290c0111c0d12362468a870e2e26444a080f10fee148419985c19ada16a658e8eee8a43123438b89c6891f03c42508d29075a017c578811501ae2f2c5b288b2891b12342478929031e25f4247c48d0b521c4c0ef8b450a7a123c07884a51bb9123e38985a9091a2d1429e892d0f6e3b22246c5a90e26123c2908929107e1b6c24689930f6a1a4414885f91c55123624787130b521484494883f130620244c785ed0db6263424689950db21b5c7768635084a128422787990eb62b1458488d711b219d4137884115c62aec4278593197e0dc40d78be3178a170c2e08d5103ee040c24b4bc5978a17646c781f6978b23dc5e24be391ee3b145e2c1dd1ddd1e663cc8ecc901316a424789290db623dc2fa857b190e3bba36dc97d091f2d1424685a90e2a1b5c38981df0db60ccc1638d6d059203c47658af90e0e1c0c49e8945127e24cc6908ea51012250c31a8425158a19d424746db83be2d1424685a90e2624b40788ef715920b341a286f50e120a945d28bc51b12270c4e588b9138a26e44df800500a61b6c77089c887730ee45da804c968b16a438c8713127632441998ef71ada03b40c58ede891b12342d4892911ee1d144be87b11b663bba41fc4a70752017c2fd8aad168a0f4c1fe8cd90a862f8a246c5a90e8a123441f87b1066636cc6b68eee907f12342d487190e2e1b643898c9101e23bf41a281df15920b3438386f50e120a945e28ba51b1234844df89c3117226e44e280050032014c1bb8aa11dc2023454f89c912ce109431c883f1cf134862ed8d211d7d362607884a11a5236241b54ba58dea1c1c0ef8ba51d793bf62468c9101e23bda43ec0c710f9324638c89c0891b16a43a287190e2624ec49e892d0f620ccc7528b29128619d46b68c671d962be4493893f091a24cc31c81b9192224e277dc50f1dcd39e61da83bd074e39e4026480986660bac17882fd05f624ac49289270ea20a8c5cc880917ad2bce1878af29b4f0ccc6b68da69dcf002c00a8ee69df3027c3674bd58e222f522d4c7190e2a16a44a38923147603c44e681e59dde07945894ef783be0b1a5eac39717a90b3e0ef82ce852b0a5436a4ef583be0b3c0ff448f8bb2123c3d54ef38e9e150c3d54ef1872e072c4db4eef831605e40454eed931e260c36d89889dd703c45b348738bf221ca774c74f0a861e825aac70d038e2d525c2c4a117093b9e00988bc9dcb05fc0454ee386121dea3cec7030e020b2c3ce84949dc32dac5314edf83be3b5404587071dbb1a7446a4dbd8a2636f276dc6cb1db302943664ed783c6175276ace1f1542218a5acc1d716b1065603e81949da727b4756405b80b6022a768c1df058e0b345488a0c974b17d45d24ecf80a60454548803103ed3b3617e89489d97077c5648af90bea24dc54c8e4d013a1bd45fd4ec983be0ccc40087a491ab176446a85d09d8f17e434885d29c97272c17889989b4f1ec43a2860e9abf2664177894c8fb30c443ec4c95992a011c7274d478ca616b2543c7170e3228d23ccc8f705d60bc417d879912f6258c14281c500de08fc1068bd68f330bac17882fb12f6258c3a8832d150e357c45d448d83be0ccc163804501f22c3c16487030dea21343cc844f0f622dbc6338e4b0f4a064c2a1848d0136254c0fb850f00160732506c70703be175470d8bca93471d344f6479983be113c24f89a31a8e0ea42fd85d71b4e12442ea8b450a861e6438385831a0a283400543bf88f60efc23f4ec58db21acc356859504de19d40d785d31b1e07ea761c5f50af62fb475e870a9d83143c7584ebf9d7e29242f689fc85a30cf415182d09d7f17bc2f489f89d7b077c5e58d6a9d77) (ReplayFast.packedGroup 6 0x2a0a429c51510a50ede1db83bd0bce0e9a367c6590bfe1b3a789c2530b753c463358c9290a719943c047e98fd2214a787c6671b3d3c3602a892c96ff1d2c5bf487d9a3621f468b4f0b8cae08541204f0986f611aa783c1291dcd3c163278ee69e071454780c66b0f011cf639e85270f1d2e2e38087550ea62e2a77fc0d715d1366633d87eb157a36626a3c57d1a8d361e38784511b0d3bf64c9898b1c76260a620c5df18813bb62f683f89a83030c6a04ecd83923b32771c1c5037e22ea76bc1c71ccd015602a897c9d9b070445d4ec9819e3b32762c52b116d281611e83070e121c04228845306da0b8450282150015363e1708d8f05cd3b062c182a91b813af627e8eac9c830e3c2d743e58cf60f9264ec0c31939381e42b846299570c4c6554d8f82d204d253fc2ab14fd2bfe57f803507a1316637e8e4097c313f47604b8b9d5a11fa5bbc37715d52d66710803508f9015602a89cc95e338d45254a199086231a1f2c7eb157a16ec36f8cea82172dac14980ed1439015602a89c2810f286424340558216021c47f89cb00aa1ca40ef8ee313820f9445f88d118fa30b402f8b591c0e253202ac9cb0e66042c4e38af1129a27c456784eb11a2235c46d8abd1576220402a83af138214ac5668c7d19d6155408689bf0bbe272420f89b91c5a271202ac72b01e201545f080bd075a3bb44df819916ee1562578c9c70e6623fc0858af1075e27042958d8f021a038c07480ed1372017c5c589bf1dae3b1452c89c918931cbc0c18cea971714ac2218acd176e219453a82b718912bc63958ec88f332bc406b836a810f042c47f80870e52077c77189c10a560f9445f872f185a017c5ac894d0f3226fc77680e917152d6639488ff16b23af45c5c0ed16963b845c5408791fe042c4e38087075e2704295810d1372017c62c894d1dfe1bb437d8799137e3b5c6c189c50bbe1cbc45f8bff157a3bf402f88ff15e222e458c831d02c62f0c76289c89dff14ac08689b911fe06a44e285df0e5e22fc4608bff157a29d45b289bf1dda3bf607180e901da121c76286e119d62722776c05f165604545788ecd81ae22e262cc52b021a26e402f88ff1dda1bb437d8c59137e363c07180ed058a2edc5ff88bf0e5e1a642ed8ecd1391363e295810d1b1e26e2776c05f11fe06a45ac89c501c6177c39788bf17fe343c24389bf08823b963878c58821b179c1d1810c96b33af4595811501a622e2043c9c702161cac078805517c23b241d6894d010e1bcc387870d092a26fc4e2852309ca177c36dc559016b1b6c39740878e5603c40858087039e2f841d080b516b227125a5c1df0e5217d454c8b4a9dc7077c39480f117c22b2477b8b2b1d9e0daa764c055019a3b22762c05f0c062dac5e98ec49dbf017c76bc38b0c020f42766cb6b03fd3b2e021811498b3035462c4e798c0639e2762cb69164d2d662b885df0b7a2ad43974195956a16f2043c087032a0b1a086c10d0e5d06a602f860116b20f4c1e8838f164e355407480a3143902d602f80f11d8a3b2c0ca8a91016a384c57881a89d9703c416582c70e1223ec0ed849517ea384a05ac60100be03c4151874b0582287454880a31c2608041ea80df0b3a02d43854ec981e201545f08b2b01a60daa762c045008e02040418d6d010e0d2275ec0e9019a0452086c10d117d23ce2be8624821b2ffc08688f29d7711042424e7988720f4a5f0c0f117c133f627e8cfc9ce70564243445b899e116a02ac72b01e22f84715811500aa0eb20d4c74b0e1e0a8c39580f1089e021c70f8d0503523702716c38b0bfa0f2a02ac055179538ae39580f1022a026c50e4e0793e22b3a6eec52b090d37063a5870f0e1536ce049855a9b2f1c447394d0d8a4e343247dc709179630a2469c8d311f5362e5a3875c8217042c4e640a9889602a42444d89837e07dc13c8287011535de52a8e3f12f135d60638d76832b058c0ca8348815702ac5394d599c76005a68fc00500a635ac13c81c51987076c0fb410b8216270a401c0031006074a479cabd1ab11b6e44088c887b7220455f410b91e6271c08585230a56270439580f10942129c4df83ad1372126c2f3870908821cbc36d88c1129a29d41ed410b91e6271c68f80e301e203a4076810b138235d44df84ad198626e26bac9c111fe117468784b117fe22fc39786990bb6177c4e489c516d62d6470988b89a3f23cc4e38d89129a347c1d789c11aea26fc25689b90bce0e8c6c5872f117e35665ff87eb090a1b84372878f1ab216f26bac9c111fe117427280c7088612c46ba846500be215c4308ba914ea2af4554887f118215543978699083e176c2ef85b513920f3c4e28d4b1c5a1e441c78b5f0dc6272c18e8d5512ce2e3416582f91cce06bc15e4d1f8942347c4df4d8991fe23cc4e38d97137e12842568d89138226e44cc85e70746362c66a872f063a22fc1638bff0fd6073c6e04d9791e6271c22e8d1f138212c46c7c05f1b6622fc55e8d8f063a0b1c0ed8d969b671cbc34c85db1392365c0ed8b609b2f23fc6b54d8f91fe335463f899913962de41858b391dc9347e47989c711fa26ec25389b90bce1cbc45f88c111922af453a88811a3e0c741608d6d058e26640ed873f19ca0c7c3c586811ad6253427280c7084e0dca68fc8f3094e0eb4395878f1a3e1cfc4cc8d8f129a0f6e27283da9b1f)) (q (ReplayFast.packedGroup 6 0x222e3768031125a25f406788b90f3704045954237911627343cd89c5046e27242468031017a06bc47e89bb125a033c06a88b9129a065c0cf81bf034206940d1897d12ce1c947688bd113be0be45958c8b138e266407180f113720a6c4e082bd0746205c40e8bff14f612245e08b31089611243188e2e91171e6c4e28237091a00c40d78785125a033c06a8055117206fc4b3897d14e212343c28055017a23fc4e5864311de26645cd89f11682222c4e34b9b9e462e1a128c31f05aa09443c6479b80621e6a11bc031046e06fc2384237806208dc3cdc1c108e322e4067892c846f259c7c88237006206bc0e68011033e06840d281a301b6271431c86a7017a25f467f89c71bbe1ca4562816d01e223541358b9b133236941a488ef0f3631bc4e584710ef92e6e4ef8b9b0d4533fe4be8bc1110a223c5718abd1552235c15e86e305361d6c4cc89cb13be1d2c4e68cff05c108de11b896705f225347c8c0d5125908de01881bf117202c405980d113e2357c3a582e7046e1e0427e850f12113c863a5877c9b270f7c1f5867294e327243dc85050efe1df43a48d1894232bac5e083710c4e190c4e587b90e1e29c20f8c1f103d206bc4e289cd138e1c6c47f80551f223c840128d930022073413c8a109f23177c38d84ab095e26fc4dc888716ed3c8613788ff1bca28445b58279139217744b34d93939a271c0f481af138a09bc01288b9037e259c2ee89c9050227344e3871b11fe24b450880548bbb18e42ee4b8183be015402f80f11dc207fc5c08f2094e31414538870108ed09363c58791049a364a7c7c0d901a222e27c6c4eb1b153e2e0eb8c909e2b17fc78a48018e4a20043d14bd18e4a17e45e840ff81fe0452765c0451d953b760ee8edc9f13272c4b382f513313e1e0b080fc9f0b2bac4d54f838b3a1c2a24cc4990d313e060c68eef00a93dfe38c83a30bce16f21fbc3f70b2522a620a88a90d0d3df60ef8ddf0e0e1752428c2a710a13dee30181c70716328a7a6cead1e993b1e0ef8ec6939f07040fc436386c60d844e78e6f13c53de642587371b61378e3a28de29eef190c7bac1b91cd537660de8dd8824b151c0924f5589c2135c2308f549a1707640d64c9f9a16327c3278976982b10e460a4f739522026c0ff4f7186e2176c1e743c389360f0c1d64c2792e627dc51e81b9184d3c262708f089edf0a6c4bd4f6d9d62193c5204f6b82c60d1a7b4c05d079d3d9e19e82c89ecb2d343328dd09ec7197c28a8b489ec3188413286a09a0b0fb40098d049ebf27a40b584cd0a953d6660f8d731e3113b62768f589ebb1c944264f5b8c4235727acc6470ec13ace2768eb289bb1cdc26e4f5799e61ccc50d4f5586ce165a73ac7531ce9234e0a9807100d6234a017c407005d35fe6bf85a69ea708f44594f518bda1cba760c6030da53aae006800511791b764c38477070a3aaa179c7330ec5046639f81190a5e1b741794dc19d82370279dc7010e8e1d2479d4f4f8e8e2f826e0cdc105560daa559c49b1566134a626c1b918993d3632d85a49e971d547564f498aee16e27a3c1cf172d01067a3847a8077010401d83ba9e8f11dc4c380d106d13d160e78a78989b190c6264e858afa3a1277fc38b0c022cb477f8d5288331d2c20c4f438c062dac5b44f4183c20b1a6fbc0d71bed3cfe1cb80d708f13cf601a83689e773ab423b4e818cbe3a0279cc0d101b222f265dccbb0f013cde02f80531c413bd62f385df13f13bae020803f0b79188e32085928b0f28e407889448357188c0d5858688b702e422d4d058016005468248538bea214a58fc5e1163d3b563948ef48d831cac3604d75891a35d2761c7111d853a763948e9c9c3f1ca470f4ccb8546332a309c62d0c253b463928ed48a431ca42904aad8bf62ab26ccc72b1dd52dbe3a28b6e961b0ffc200877e8bbb177458646c18e1e1b024a9c70f12a50f9638d83e49a6f1c6c6cc436786ce34da767c0051d9d3b0e3948ec29d3b00147684e1f8bea3b42665ce1f199539a638f8e689b131c3474e46138e82184a6b5c0051ad52d1638e8b449923003c6c44a0d85463242167c729059d148615285208dfb1bf4506479d8e4a1e72556c4a71559123e395848e81e70a9c0794f0386263c0a785c3091e153c6638f8f18961301045844d83895a360a779c05d1cf130be3868c2e94f31c7c53c4eb98e963ae2236c71108d92e9637e8ba499a31bcc6684a8d8be22a325b7c70f16dd2e1e1528b868a2f1cac28b4be18a0a2f826a3c70d1a8d3ba63918ef298f31c8c77442d18e4a0b425bec72516f9170e39485c2883b117420e4b558bb6296463c8ebe90a715ec5aa44ef8e1a214a07cc04501f2022a033c4ef00ce050279ac19d1761302e3958c0a9e67198465f4c3f87462ffc6398c3e9e6320140e949b18e8e1d244d84f2f86c20d9c2c94f2d8dca16ea795cb4d073d3ca636986d50c9e1a92090c60316d634ac0ed81f881e703cc09080ba9a57180c5b58d2b01153c9e09b80ba9e4b2a4477b4f2386722842790c05f03be17ec0ff872911aa1c1c164825d142130fe3f58571196e30fc4104f1f998e060c34c4f1d8df2189278dc36306ce16e278cc4431d6d137626e875c980709846014c1b9aba0fac3a98c1a9e2f2d04321888b91162f02017c02f07353c5632e86d48a2f115c07b849488bf117c205851704ca) (ReplayFast.packedGroup 6 0xccc25380f115f6398c2a48d208473138c17687f3175608e246cc077017a293442f848d0e1a34747888b2090bf0bb414d848d148e296442f423999ce1cfc17684e30c7a23bc3f98199193a06c40db88d90dca08e45394d1d817a01dc526829b0c1228a417689c7091a3c4439788cb15520af40d781b9148e1994721877912b61bfc68e8aee9e23296460c8665070e1de437f8e5c9d73037474cc1450635378617882fb05fa26b44ba895b115703340698f528c1318244d6829b00ee293424689191282035406780d712b622cc17789c71322123c0eb82a5146a22ac0e088df1ec232ec4fd8c190e5e230472b8a8115fa31845274cbb895a3bfa57eca510b1a29763d88b28915702f45268a4718f6232c55482bd035e06e44ba828517122bf40fc46098c122502409c2a9064e32ec453460981ae033c4598551132216ce154848d03ae0f5c02a83270917040458c44198e1e10621f9c32b0116048c75c407780ee264213bc43900fa180c3698de1182901de4a089c7091a246403b8333162a0cbc7c04077938e24641168a5100ee24644e3805f0c063c42116c72503163bbc74c8ed080ef3e8c4fd85ed1792256c4e382910d4e123450989e3122e1cbc45f88cb118223244118bff157a203453a8b0b150222046128a29091e28d4295842700ee26b41168733149e1eec118c3051bf908b629584271706352c74485b302b2156c52e83f3091608c41d98bb880ef3e8c4e386a7091a284c48b829b05de318439f8ce504a2293c6a587d700ee1eec63388ab102625d4342827703721824103822c9f47271c7d18a469f4f24647d2c05f1e213e8e48c899112820a442ff8fa1139e22cc708c0531c21273e0eb89ce9f4303a42d44f9f97ae0c6c106814704893e7622784a108f53e6e14d82d89f271ed41468f9295571c3c5554f998f5a2d227cbc73709b21d627cac94f1d153e4e5eb86950da21e9c2918f929c070bd47014f93883e156a7b3cc191f193d2e3a487471d153d2639c8733135a0cb45284e598c4e396208cc32102313c8e59588b29d5f0a9c6b2c17f1da132ee0eb8df0987f0e2c2898c5e979306044e345eb99c60e5c5f7800a8a4b2f2424683b10e1e278c48c8917148e0e742f5847917de25a423f84ab09423abc382870108a60db451f8a350c0e1e0465d84250e5e189c30d8975118223244638b0b1102213c61f86b306ea09cc13885251b392f26246870f19c63abc2288bef0e92361c6b283710f0212ac2cf8a3f084a17bc3978bc9119209bc422820100960ef25e4c48d0e1e1d243c086270bde2f243974c018e2211dc6938d4708a23002788cb111ddd3bee31a85eb0b253a9e2fb868b0d993a6e288838518bd2e2e3888b8a9b4336842ca4a6180be17ec0fe47998af62982319c05f09421cac0788d2916561e6408a44ed8c6613b426e884a97cb123422a849117ca150c02a4e418c02390211cc73f040e08e2741c48d05361cfc4104e2f8392013a70cc5f90dfa377a6a7c45701d6125a685c4eb16492b0e1998ac299ff0d7c0c5832a99bf0ffc21e46239616203c736862299af0d2c17e88e315022b3a311c44b08922fdc7178622912329e44488e6a91a704a40a988d300de279a62dc6ed18b531ce1c683851d4d31be3a68d4e98c73bfc3008edf17da07041b54c3f8b32164c0d781b90ae221dc6858974833f067c46a4c018cca1c725bdcb7b12cd2f2663a86b28e3b0fb400a800b00260da41b68476810f1c745ff8abd010d2e6e4cc830b12992e1e384844118e60b325c0c6690caa324a362c6270d892dee32b8f10966b17f45e44b3199be307a591cb2305791d4e3a98f4a964b18f417f87608c5f1cd4317875894e329d45408b34921710e436948ad847a249a245c52b0915222e1cb8c6287af1c947b34071847a01c4035806f0656242c4988e8307ad055e19082d702ae1e3a420cf3908fd207663a872e8d830c144204227844e1ac233bc4fd1df5170e3dd8b2488e319dc7a4443786561f5218dc30717ae083474d42d19c3226da11bc31d16f507c64458237035e11c40e0819f037e06840d281a303e210dc49685db138a259c00882eb091a02f447f80d509560c6c18a874b05a227342e182bd12fa1b8c37386c1103a271c4568a11910e38fa456c50513921ee4301877912a6114468c481d8bb617e43948b8711aa272418e86750c72335c3c645c3891a20745338a7b1182170c4e48e3f138e17ec7a889b88b8728442fc89c685a31d2c168897c886f11c40d181a5034206fc0cf8011111610dc11b41f188e2068c0d281a1037e067c008888b046e07c42a88437891a24b44be80d500aa0c543a882d185a21c9419e8c0083e311c40e089c5034a06fc445823705d6123405e81af11fe270c4568885111e2b8c5858aa91162230415e897d0dc61ba414d892d13320354255831b0a0a1d2c36089c114e21de42e189c7075e07c44dc89530df630fa0f8c1a30382017c1e98b69086e3b440f84a71837e259c0e089c50f721ebc7a889c9137217a431c805f16d209bc0f886af0cea2282456c9c3138a259c24688ff125a035418d83150a0a1d2c4be86c114e21de43dc8adf139217a431c8e3f0b2a271c36f88a1158a2e1c33a831d115a040c1378b6894e3123447f86271782271c2e1c8a1158a2e1c2e1861501da29dc5c083aa88e300c42384237846e))) (q (q (ReplayFast.packedGroup 6 0xc9c15182e086430c3c73842bb89c62cf2150c313155501c603882a0847332946ce408f919222042ae4075891a1cbc4608a81161629d4271863500ea368415d876080eb138c31a872c80e301dc0388a59148e01d40478a2883971fc41ac8ad4811f031c272848d0e5e230453a8465088230944fd8bad146a2504253848d0e5e232444085590a4626443958b5c80eb25042468077149a01c452c8075148e023c527870f1f3a28d439788c7109e23244408239095a27ec21289c71322395452887450f62072c4448b288473123403b8a4d00e2296439788c1161601d4523808f149e1c3c23c8b371b0e0dc44e381cb0b3206e44ba830f0f02195c3358e8a8397189c31c8781061e25d2047c077149a18d427582fd0ec2250446b8abb18fa28d44e38199132101c603a8077149a123411c8a2908d2293c038895b05fa250404789ad0e723d9c1c58c32811f11a4527807112b6250417e89c7047228a4388807500ee293424689191716072c23f847b072e0e2c1c884a112623d9c04787331e9225d4528830113b6275c40d82151f29072e4ad87110e0a1c242288453089e023c4ba83011b1e084410a88b31d163ab40e58e76811f28d41d7894109d601dc5268b2511ae2aec2148c1918f901c611c8a2900e20e2c62f894080e3271c2348a4f047228a42c48077149a01d42a8848d1426278c48c891713f63064212872f1196230446488c715522a04422884f0aa625d403889ad05363144178873909ce13643158db118ba20bc4198839102a156c1de83b5074e023c1248bd6811f228c246872f11822a04178862b118e213c4648881117e2af404786b10d120d2c19087891b861fba2adc383003e008415e408f811e09d22a9c63d0d661ab413882fb1f2e18ac5dd876109ce20bc691407186061c4448c80711c661c4411e8181111622ca234c9c7047228a403b8a4d00ea25044c8891908d214967778109163911a624783af085227ec388891908f211ec79f83911aaa1bec292818b06a2218a214c4ad1dbd0dce1878cf6847308e4150c61d12b508e603b8a4d091a246427280c7138e25044c88199146a2eb453a88c111de1cba0ccc919028703c42d4407580ee293430480750286176c4e38a591832071c14281991ae203720ccc077028601d452c81c70c1228a44e385db12320c347878a4f03323a644d6419985e223620a1c14314a212343048a290e5e23045408a7500ea18744ad80dd16ca271c51a819915fa26b20cccc61149e0c3c6d3899082871824514848d0e5e232444082390a5628d40a1855d09ca06644ad424d811e20420ccc941132203c406680d30e563c8a0a1c609091a15443c28f0d00ea01dc5268a290e5e06641268a4f061e08e42958a35017a230453a8ce7161622fc55e8a1313c6245c214855308d632741b882a1135a33b464b87f106b2291c33381c702850d666ec8ce8854326446cc8940849b28a424685510f0a3c3405e88c1150224642718a7118a2378475c89ac847301dc52686091452123439788c91102340c0cc85510f0a3c3405e88c114ea339c463884f117e2af403a8a1313c6245c2ac855b09c613942148a4f12b609346d4830f0c4e1e2c398873f0f0226b43768c9513210666304848d14521cbc4648881117e2af403a8ce50a5e26b455f895b1156250203fcdd9109501d63048a2900ee293405e8551091a284c4f1897500fe08e439788bf118223245ff8abd14ea220467382a1135a271c5c88199149e1ec41828a5106e60d644a080750a5e340c234882f0e7633ba234c837074a2d145d54075922e278c5098077149a2504246872f118229d467388c7109e232444088bf157a01d4126852b17550936681824c80eb01d457d424d9b52093435743738c4e18e43c0870d148d0d6603b8a4d084a123439788c114ea339c463884f1192220450989e3122e1acc356827104e60d642978d9c86b319e41b984e11b510a863048a29017a123403b8a4d04721cbc4608a75118e213c4648881108a232c55488bf157a01fc4ba8a1313c6245c14d82ed10be0af446c89c7035e06c40db8a4f128226443d88a510e7e33b46728359075a27ec15086e508ca13940c0895a854301dc52684250536123450989e3122e0a844108a6d0fa21104221883b0fe228d41d380f10e560eec24d85231b850d662c48ce70762180402f8469040209cc1ac8ccd0c4e367a0ccc077149a138c17d8f1080ff25d43048a2900ee293405e8199135a01fc4e38a5916fe347452784e31e2318f43b088d7128226445d48d99175a28d268ec3050e1a3c825bfc2f905f6256c5bf8a4e80ff25d44e3848d0c1228a43978199135a01fc4a04b7f8e1a2dfa03fc8c114ea246403f895b16ca2eae51a8afd9b3226420ccc609145201dc52680bd091a284c4f1891705360bb44a089c71322217c0cc88d9149e1c347a587790efa189c32983111d16256c25d84e504721cbc45f88cb1182231c4118abd155229d442782bd188a32745b281b1036e28d43e880f1163a337457e825102ae1fc457dc273199908e603b8a4d1322271c11c894091df176c7d28c1891b301dc5268991138e250424684e30e72362c11cc5db1f4e30620ccc0bd00ee29343048a2905da26444e38941091a284c4f1891707de236452784e30c7a23bc0d782390e72314c0cc8d8b14a228d422085db1832) (ReplayFast.packedGroup 6 0x279468949e98812162c68942db939226bc196899313920a8c4fd89e907d60b6c6a249e9860a0c04392867107be0b6c50989e885b70a8c3a882db145235845be4a29816e2df24fdc9c913f6250a509cd5d1c9d27ee00282a307ae277c1308eee93c7076423449db87460ee24ebc97d0ab33a1c4a4452f8a5e15624e3c49f092126f630184391ed126b61d185e70cf639a40718d571a6d1f6e2e785a903be0eba3afc695066a1e9a2d8c4f1018e0bf42d882bd103e1f6c54288d7188a1d7a2d8c6e30dd22dd20a6c5b1029909de2d88276835716c40d549918b623d82038cea700e125d676e8070833f067c03847998f3201c24adca6100e1250670c8070926f2f4403849238b6233721e1c5b107850d8e2d88362923f3df4038491d9d8e01c248ccf6500e1245e6e08070922b2f9c03849139e4a01c2487c5b11e51241e71c8070920b377c03849019cca01c2429c85300e121f643e8070907f20fc03848ff985a01c247dcb4b00e123de56280708db31b6403842cf859e01c2290c52100e123be2d88a8691db2ae403848e9974a01c237ec6fd00e121ce439807091cf2a3403848e39dc201c23fbc5b10fed236677b807083cb079403848d596ae01c2467cec300e122ce752807091572ab403848a19d3a01c2445ced500e1222670f807090d72354038485f937a01c242ac86b00e1209649b80708f072be4038472d973a01c22ebc5d700e11ca665880708e4f2a6403847218b623602389caaf00e11a966e880708d432f74038469f9b9a01c234ecdcb00e11a5e61880708d27345c038469198e201c2345cce100e11a265c980708be717cc038461d9a6a01c2308c8a100e1182e64180708c13321c03842b3856601c2302cbdf00e117ee60380708bf3302403845f7968601c20eec1dd00e1172e2e5807083b3076403841e383c601c21d4c3a900e117d634980708be31a7403845d98d2e01c22eac68b00e117162e280708b07160c03841df83be01c22e6c5cd00e1174e39080708ba31c9c03845cf8bf201c22e4c5f500e1171e2fd80708b531ca403845818bee01c22bdc5b1119d154e2d886a083cf16c40f3448f8bb201c2234c5d300e10fb62e88070875f175403843ad8b9e01c21a4c5b10d3d0b162d88a58833b1a44038419b8b9201c2055c5c700e1020e2c08070810315ec03840798b620eba024c5b10d49011e2d88604808b16c41d6403994c601c2010c5f100e1003e45f882305a9003614885ff0da9001647b808300f20b4c0108725010200141a48d6c800b23dc010872900e201e439289230e7e011402382c7063a3c7c48e8005001a22fc55e872b121e2e0c0c48912801b0124010400580f2003c002800d113a0bbc002800d001e00e444e40438dee1bb43dd8b02807301e447b8045008e0b1c18e80210e4a248c39f829b015622fc41182d7023a046c5d888c11616232c55487eb0e5201c4395890f1e3e24740218901120e00e414881ff03ee17fc30181af122a241415e8aeb14f239ac0628375033a182c53940ab91ee00843948071008a011c163831d00f21c94491873f1e3e2474024c0490e261cba024c0470086176c56e402191ee003c002800d091e154c03c848f091a11a447b8049008e003c0028045001a1cfc01082eb05da0bbc43b889d059a0b1c38386f50e060c7405587bb123a3c7c48c85d90baa19d42ed8cc10f1902ae781877d064214041f6402180f21cfc247846911ee00840238045058e0d5c0228047058e0b34381870f091a01244768d29121e0c740078005001a063c1a888cd0efa14ac7024021801e3aac47b8045008e123c03c82c7059a1c2438186f508d20c74007800d000a23840c0889d01be031c0c783511d961cfc14d848d1202241c01c800f000a003446682c5121e110c2958b8311d2238c4738aa9104a29d44078855057a2ec416b8ce715ce34040cd8d0f0042184405542c58f0a020402480450936148c2a6878f098623943be8abb0f760b1448e455391060ccc6b64469923e23fc23488f7008e0114163831d0666248c48788ed001e0014006818f0302233466b889c88d3247c0078005001a22e4007800d000a11a4470807905e2123447b8049008e011447682cd058e1c2447d831d0666126c25289230a46233463f8b6d057511a647b8049001e34a4755407991ee020403c80830f06003c002800d08d20c9c45c448f801e003400288b888d335b447b42c5894e2d8c482407180e228fc4a0818f138d066639c8e02829b09ac35240779aba37c2038c941132201c426a8077149a12340cc8a4f029a28a424783af146a0b1421489fb18321094047c08f0e5d0b1603b8a4d00e213545238a590c6a31ec4608b0b1502368415a87608333271c03b8a4d091a24640cc89fb00be050c1d78a350b521bb437d872514a214ac23480e3058a03a40768553161e28a40ff81f70852360c2ed81af148e22cc3978c91117e23044ba8bff161618e461a84868b5324644e3814300e215442d48a5106661ec41d3851f02f2152a2d4c919138e06644fd8143146a0ebc03b8a4d00e21354295846901c6154c5148429148e274463d45539a1e219453a8b651792256a234c9190b52271a0ccc9c700ee293403884d5091a10942f7872f119222042aa8523074e2944295819914690e9e392874506661ec43d24359861e1d2c5cc8eee8697)) (q (ReplayFast.packedGroup 6 0x1c3c5f086dc87270444521839306a9020e3a380830baa18921c9c9731386123424584731d623ab456e8393147a06e44c689f70bda0dc45388b5710f111ce24589c30e1e1d1c2398083131a0b3c0ef85a9167a2c5436c82a714e21a3e5628ca688eb16a40ef88cf08a6217a239c48b12e626341b889c3091a2c3c541847508e611bc5938b5d0d1e2b7c67a8b6d17b228425b6ca3116ea27da508ca1114791a3e23a847308de2c9c5ae87470e1e12345b68b5d08de11cc5878079146215f42148bd513ee29c43858725148a062c66f868f14822dd64d68bc496db0dc42468a3d03722d5e4438aea964f1c3c32986150c363cdc6f28a99152e0cbc0ed826c95072c3c3a383e113861c3c2468a8316ae189c3298b2714792dae246872e96af178c51887470e1e12343bc8adf0e5e22fc46089ad161627dc71f8b568d1f062c14881790d1e1b42245c9c3091626325aec5e70bbe27dc5abcbd914792d563298bd89697173c5a5468f8d1e022a5a5c7bb0522193c2ea86cc8917149459e870f08fa033c06b88cd151e122a5a1ca5910c52cf637d87091532062c1978862958311dc087847e950733d47b68778945312b45604407951e21321e4c6650382349a107c7bb18d504464e18a4306aa1c3c1878a29050a083c5f0893d07921bfc38187010e921d2c758866b080e11fc23b83e3019e044425683dd17122da40df81d90b5a011a203c285080e091c54181bf158a021455180cf0302042479343c99386083c5f0830f0e1e1e0467b866b1d6211441e481c5037e233455180cf095a38da1e4c48d131a1144387830f0f0219ac3138cf7050a28a45208b3d17de11dc06780d70792233259eca3d06e22c9c0ef895b03ee014c1ce4b278bd215c4592c8870b250f260eb81f703f20f240238583162b16a4152870a841f270c32b874705421c3c1878781127a0a1454c818b041e090412281c518c92c3e31980451a5128a6187870f0f7619846568f4f0ef50d1e3538d090e8a174c1a3435586aa270a1a3c19d0b9e1e8c3d086cd1db605c4526825d149e0d1a07dc16101f5206619582e28b830a6414d89a90e960c1419382e1114e37f412d88f886ab0d54521893d10322a5c4c6833101da170240cc98d14d226a414d818112ae28a451280c7091a2a6458e81db020e07fc0fb85db035e2062581c35f151f0cbc54c4a69860a2afa52acb11153128a617582ef157e26a23ecc70d1ca50d5649e898d1386290c56f8cf50f761f6434c88c1161622fc512848d028628c422189ad13ee017c4fd835503fe180451e85711c7e3a0c4b9835913510d561aa8a97142703b416349fb83b62a62373c6e7118229d44658aa9057a06bc54749ad8fd619ec2f183a31af626b23ecc9c3144a27ec4c6848d11d20a9415381df059e233437e8b5500a6171c0fb81c50e5e29a43ec49fb9386263443cc18b0d111f6651e89730c72309a308c1df12b516ce17782bc86cf078c308835b90f20b2216dcd4101920d9a10ec2fd159d059e5ff87eb1a7504be1ad818118062a6205ccabf02f20a2a058c011042208f46c7402b935e272416d802b025e087452a874b0e1e059c2a887151326250c19388a70696366448280b1146e005c295810d0b66068458189fc816302e405845b38e1e264c4a1832706b216cc426866f0df62792058c0110162229c4c940b1802e253c05889fa8cdb113c2e8870a825f186c097421d85520aac00b402b93920874097802a82cf1c3c5208cf50a0a3c82097c619145100ae10e89c9161e2c5416f866d005600c40b383df025e1f643384167843a27245878b1505be19b406c8007026a059c4c9834b0dee2d9a336c2df0cda284c37a870912d227942648d1294270b84377870114252c561938992961f1d2c514c34b13251f66145823e843b272430d87d90e9627a44c982a3064e229c10e8a290bd619bc1ac8942843b186c004800707be19ac6ae821d010a04d4529c1811be127a628784fd1a251f664e489930c3619b452982a3064e27a43ec82fd05f625744bb820d150d19b61cb84050cd91f6619382a314a6189c5148a550e2a2eec46b8abb0e5e176c3ec82c512091f66388847f0e0a2fb2002c0050fb1050e002814286b300141ac4525800a1492581c00519750fce00283f2845b00141164afd800a3e8257dc0051f3d2be60028f9295d300147c04437800a10da469c00511a50c6e002831a95bb00146394ac5800a3cf2560c00518c52afe0028cfe957300147b94041800a0102557c0051dfd244e0028912955b00147a14aa1800a34aa090c005024128160028a0482170014085483f800a20fa0d4c00503510b3e00282ce9533001477748e3800a238a0f2c00503c9183e002860e911700144454889800a22224b6c00512d91e0e0028782952f001458748f9800a23e2548c00517f52a360028de68d4300143504a87800a2f5a538c0051aa9070e00281c28d1300143444a63800a2daa4a7c005129d279e00289e6851700141454931800a24c21b4c00506d10dbe002836e87cf00141f34a61800a2c9a1f4c00507d10db6002836c87bb00141ee4a59800a2c52528c0051521293e0028aa0949b001454b4a21800a2882431c00510c5291e0028bc6942b001450a4a3f800a2fd2195c005065528d60028ae8811700140454a2981ae250a509c9e51a2619b42c58ac093f7) (q (ReplayFast.packedGroup 6 0x1522b2c56500a915862b080548a7f14fc02a45418a82015229dc53b00a914f629e80548ac7158c02a443188620152281c50300a9142628480548f671ecc02a45078a0e01520c3c18700a9143628680548abf157c02a47af8f7e0152255c4ab00a9141628280548ebb1ee402a46918f5e0152311c7b700a906260c480548c131ef402a44a9895201522dfc5d517d10bde3d687b905ed11ce38686650be5105618287bb05222afa0c7c9bb031e24d2209cc750d59063e2df818f13de171c593898488231c043a3874908e5103e2e883a9075d063e4dd840f00aa063c49a440f8b7e12342a884150f0a0bdc2078a17052224d436e8984881f104c208840f0bde20743978627117e232455e884511023d5c67983b50aaa1cc439f84d513420c143c0870d0e1e283c1bb8a02882b1044207848d082a0dc43048a170bde2252304ca1f0b7e188c2f68609141d188e20a83710822103c5b58a1907691826040875c882b287c1d885bf091a10545018623141e1724040871117da18242d588d50382189c416881d142e1a440ce8bdb126e196c1d580131dd231e43e487b513ce3daa40ec5ef103a34b2311c413091a17b43118a170e5e39144644623943e188c4c244158822103c2468415141e17b41bb8895876a2114464872e8c4726ec1168934882b16fc24685c90102188c50d8693082a285c45885ef1be5188e2df848d0c4621fc55d8b63142e1d7649b8984882b020420a840f0d26373c50b86270bde1ab2311c4e31a6116fe3ae8a1f0c4615c450786e50ade123449a8985137608b43928333142e21340c58ed10dea0a9c41681c90c8e27bc2f18413082a104434c88bf17fe1fac75b85bf140e073c07882c68ebb188c2b88a0f0dbe123467988e5157624d44c289bb0eba1a6450b475d8bfe1d72311c413082a12344888a0f0bbe188c44a88e51386285c49a898513760a441168a1f1eae1e2c3dd8a69131924464888a17138712342f186230fd622fc34c49a9831e01524c6c73f134124f658e8a98922317fc49a898513761d7614889cf1c222bf44164649852231da311c411082a16e22adc23d140a01021ebc2a911710bde2468f0c80ff01fc32440b9860202e2179c38b095a28d2158c6ed1b6d015649e89c300aa156a088c28704f2022a02ac98d127a01544e18285022228f40e3812f9532076c60b8b1c822324f42468111131a01541428b7f0562290439788c115020bcc522833305ee1d8c39c89a906020a8c5be8abf162a04ba17bc2fd02210bce52081110eae1e1417987c105d60bdc6fe89a885630f5c4fb898d127a2dfc02a8285091a044450589dd122208b452287330e5e232c4608aa916162a045378a2505fa1d745dd84df0a161354279884b0dba15c41588e6d06e2164414e82bd017a149423c42b1927a12344c68b7f02221cbc4608a8114160f5c4fb8a6f144a0bf42858b0b0e6624442b88aeb161e0ac40da8623146129be39984f105fa362a1ebc98d127a017c1eb8a410c0629521ebc98d127a017c5bf8055050a123408886350e5e23045408a6f144a37bc17e8a4305e626a45228301064e0a8c5be8abf025f04bc1eb4a6f94de04422f2c5710bca11c465b85b91096095479840998132027c1218c1103f52dfe2ed85df0bda2c9c4fb4b6d8ba20ea46cd4b1581d22df2535c26903cd29963018d7092e730441214957854e299248ec5a91c9d1b5e36b86df1bd21cba466c7391c0629ac5b146478c02303a244cc1b0695015649e891d091a01540bc8973127a24744c68a45091a01542448b1d0316022a2adc18112ad122608882fb091a282c4ee891101c603a407680f114622c545ae8a3d119a27dc2f383a3021a1cbc29888bf119623044648bff1b1a2aa45408845091232bc340868317761ba4323884b133a20cc2ad8bb4919b180454b89cf1c2623325aec2fb0bbe15c46264b1581e22c545a3c5c7164f017c4454b1582220bec24689f707562b0c4808a3c95873a547a8491d927a26344b98ac3162a03a40768b27123a28f44808b4711f524760888b27123a29040ef872505f612344e18e4f13521ce45fe491d923a238c5a3c05f07552c565618b1513192c9e0788b1591b20ccc4e14ac3927a2634561814313852b0e4e1898d127a04444b98ac3164e235c5a3863d16292d1e4c683330e4a04444b982fb0eb6290c39889a916521e9415183d71eb63d7a593ce5b162b2c545204ac3822212343da8a410c7a178c5a383330e4a044452189a905462df41eb8ac3025d2c5611689c296070a8c1eb4ac183be0a446458a5912812abe1c5871100be2abc21481c1039201e4530844f019e11f2547c57f06dd11b6388838b1aa611b423f4a8381021c2a537c2fd09e21d82521c2f114dd28462788e2492472c0c47cc17914291b66383848e8d2f0ea46a745c18cb21a5a245c19d0f410e4e2e7846886ab127c2fb4111948612341aa870f138604444b983930e9213f4228898d127a122c51e81b90b8217a431c8ac106e21b642cc45c192e606e427e87490e1e290467a877d0ef21704175862711f22f044478aa9057a02f42928d8691f30a4436eca8f12811b6624688868917270c2458a4119ea346a245c8cf161e01e421489f70bce1c3c3538ac1072e29c45b689c3148a2b7c5948e1d12461de21c9c393127908c63a583050462229c13f88f888e7) (ReplayFast.packedGroup 6 0x72a276c18f09d9226e0c78f549097063c5394811831e2042417c18f1cf51fc60c78e308fdf063c5fb47d7831e34923e9c18f15a91f360c78b9e87b3063c1ec47cb831e1f2a3b4c18f0fa51d9e0c7882e8ecb063c62e45c3831e1f5a20dc18f0fdd10360c7884a8793063c3f843c3881a0f0c11486ff0e1a0f241c38e5c87931d9c1e482290dfe17fc1488c3b1b9d0f2618882eb027206bc1e4858d0e96106c4c185c30bde264a2e1cf6f0e2a1cbc4658769171d106e2c68715027207240e083dd06220bac0d783c90e96106c4fe8a2b135e257414d80c7057a299c460884708cf24040ef8ac90755106e2c687450e8e1cc437b870308360c7419786a31e3e10a60ef88ec88371c5448288510596178c33d80e301d21cbc45f89331cd224ea206c229027216343a487470e621bdc38186ff0e1a004c00a8ac50b4a17242ff81ed1a263c7c18e82c91d990f0e1e483c3138624e21e1c2290b1a1c5438186ff07861cbc2ed8dcf08060e1c3bf889b05ee17bc2f3894310f2264a1e1c229081a163409c81c903820f741e487310dee1c0438186ff117e2af421480c70786373c1c389c70f9a393454389248787172430085ff0836264c67585231dfa24a407583c28853230453a8229027216343a587310dee1c0c37f870d08521ba414d8f6f08ce0dc42d285c90bfe07b44d789b1059110a609c81af11962aa40e3874b057a2e543e6892705da24aa20dc5c903da0b3416480e9063a3c7c4a1440d8c122442126c19114b108a609c87490e8e1994009800b002a22e43b28ecc8273063c20d858d0e2a1d2c37f870d02720bac2e189dd0cca10342d685a706e20e1c20185db0efe1824214822905da23c44bb896b084a1cbc45f88c9118e2af4422884f19ca33b41de85c90cf6093435842298bb61c544cf8965135e1cbc463884f0b92109433d8ba104521ac24eec7490e8e1d2c37f870d002600540058ba706d20bb42d68667191904e620d87490e8e04e466c87658f9a303209cc41b07921d243a586f70e061bfc3868665081a16b42018765017a271c3e68b4f027224924e3c92903021da23b2c74b138e3dbc3b249c788361c3437f86650b5a0e1c44d83950b1a1cc437b87030f9a2d4c3cc89430d323c7c45f831d10062134165893b01ee0f723b2c70d0dfe19942d687650b4e176c1b883c90b1a1c543a5873112f625fc4c4896316a61e644c986991e3e19ec45f88cb11820c7c3f58aa914ea0af46a08467036e06c401f8f2c93871f344c4489b930624cc3e6c18b10a904e61888e4302a604e43e648558dee1c0c5a147699292031c4c447658dfe1c34332840d08360c3c214c285048d106e37f8b530b1a1c543a487470e621bdc3868c93139219942d68c130b4e1e641ca89b90bb625f43978f1f117e0c74401884d138221441ee43c98792270c1e487470e923ab438086ff0e1a373c2d58bed0cca19643b48ea900260dac43789c7085221021e4c7470e923ab43a286f70e021bfc386841b1b9e16ac5f686650ed619643b48ea9002611fc1b583c910a9036e09d80da88371d1c3a48ead0e021bfc38685c90bfe106c2d686650ed2004c00a800b08fe0f2644d80db02760f2220dc5ff0b921d1c0e481c103da07cc20d889b0eca33f220dc92d0bb617243a387491d5a1bfc20d89b7039207040f681f30ecb17fc2e483c902761d1c3a48ead0b1a1bdc38087030e1a1d9423f889b01b602bc16689288ecb1d1c39887650eda27a41af89b1863a3c7a44dc7470e923ab42c687010e1a3cec23f84ab0942033c6ac88b4883716343a487470e1a1624332889b0ed2303433d8f3b095612840708eb487931c343a387491d5a1c0420d847f0dfe27744d88665079226dc018889d019e24924eec70d0e8e1d247568701083611fc06a86ff13ba16b43328c0c93bb034406c80d5038222f24e1c7470e923ab4380870d138611fc2878013002a002c4ee49c38dfe1d1c3a48ead138604ec4e389b713ee07044f749f7819e180449949ef8dfe1d1c3a48ead138604ec4e389b700622776300886e938f1d1c3a48ead0e021c343328769002600540058f3b08fe21bc25680da93871c343a387491d5a1c0420d847f0c02254406a893289a3248c74f44cf899e134438549bb85220d7a4d6c67d04e21ac242cc4e310b21cba4d0c4c3099611da4c6c4310a0601524c2c3a9138d24d60518054922314243bf48e58a0a015421a86590d72254c37d87a091ab10d436a489587a60f441fe800a90b714f43d04411882220b6282877c903b022c50a85f50da5043638d810c90071c6c4d642518e7e09420abc73f02ad00fe01f88028f930f7c7a647c7895a2aba3e2c71f1d6d192630186488d2f129c34b47c38f5a3d8a208c4a908211d7e3da875e8f8301f457447bf8bfe216a3dec4ad1bed0bde3dd82f68aa315443e047b98aa21f0a258c551096112e62a884b88967154425941938aa2064a28ec5510a3914662a88518896f154425b47b78aa21f122b6c5510f8d10f62a8843c887f154421f454d8aa215322a5c5510a95146e2a8851a80ab15b402a418d831a01520c8c19100a905de0bb805482f705ec02a417d82fa015229cc53900a913e627c80548ad715ac02a44f789ee01522b3c56700a9127624e8054894b129402a44a389460152257c4af00a915a62b48054887710ec02a4435886a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc71f8b0b118231ea08cc4ad0f7a26a40c583cd07fe10fa00bc12f03ca101c00b8afd02aa0724023893d045a03c451781191445055609781ed03ca23840d181c11816011c511822d145e046608e89a8802f101c0f28045025e07b46948afd0b0e04640aa83e7110608b41998725008e005c1638e4f038e03b4570887705aa1ec434c88c511822a040cc42d58e4a0ccc116861f0a9626a20aac1e5008a34a457e84270bb61c5c0978197037e070402386a7045a24844f58979149625ac49182eb064a26cc0aa82d5110a25847bb8a1914ad0c9609781c103da0c9c7278b190dda1bec29281011c410b560f2857107461c5c09781af0536055440b8885057a2bac5e08e6d017e0dd4318893d1096038c3754155853615c41d188230fd629e42dc825503a6201441488a50d0e1d0410382d51f3605541924427825e079445a8a3b038208b402341198b0e2bf40f280451a52101c2ed8717025e06bc4bb890d13b222d40cb81bf038225c40238a3316ba15c451c84150f7600144d3895505361cfc17689a90e5e22fc46588c11192208c55e8aa9161622041288119057a2bac5e08e6d017e0dd431887ed0fa2109c1e44977935204740f24587880e24f44d481e5025e0724023822d0d4e0714018803503da161c525897912d6248c59e852506a22d6415886f5059125ae38b8cf91ea2295c4608b0b1eed21be1ba86451b711bae3a184490dd5161e0f2812f0392071401880451a520474519897116ba161c3878b3d16fd101e09789f315fa25ac43781c9080d25ae09781c1080f079409785db13f2011c1168a01080e1bb437d8b7f0e2e06bc05e8031019e03544378951037e25ac5ae89ff082a267c3ee85b2880f04bc0f6895712ee101c4374977825e07b40f28047045a28044fc8031038a25ac5ae89ff0e1e1eec491897706a20b224bbc12f0e122dfa2d9c29b0b6525d609781eb00b22964163495d8e5e1b7c55b41838e5e060c66a43e58a560f924a5c11d0c11246e51b891b1475222e3f5888b146e246e5cb8a32911714ac1f28a2b16ca257243cc8b510de047444146dd8986152a097ca6f025d0b3e082894a83eb0bb453e41e5859e04bc16781e500b207d437e868883cb062c2d4868914b21c1c37a8709054e0a9446c8ac501da03c4045897511b203c4071888b0bb623ec16786dd168e06044d481010a4a11f40f2848d0e5e22fc46088c917fe29d4440887914b6258243cc87913e639545114879983a25544fa8c251465079643c89fd16e6123439788c103ca0eac4808a49146e24744d782cf03be232c55482990dea1c2415382a5002e006402981f7035e00c40e2897705da0af448d8a2b16ff14945ac491b961629d448d844306ee374c061846312ba226c0c441e581e207925b9cebf0bce2d8648088fb0852222447489050756016413580f888db180423642d18e2207241cb82d096a706340bd808a82231bec08881d707462e1a5a1c07911f52c9e229836c862b089418a482d8e1e20b258ac6ed149b1e843d28a4f149a09ac7b54ae99cb21de256ac453071a0db255fc58303b2103a557c2f112891e1e25585051545183614185cf03ba07e22dbcabd0b6e0e946a588370e761d9a2dbc787104216dc3064a7387423aec1df48ad925624944568f388c1b18341d2883990721032537c27f1531278e04085c917da278c1f34a6b83b20f9a4ddc7bb1375191e0e486468b6f2af45ff852b0dca121436f85b71a95294e49589990302252a522c2910c921eec366805f16d229aa520c1dd153102d62f780b51d8928f63dd8870946b0bdc7994a318c1209340be8a9706bd2896148824d0f5e0d7a50fc76916e521d63b48874943739b4026491d83be2472095c2ab103204ac045437b86f6212a50cc9cd000a265a50bc2f70f6d233e2f68d8a88eb0c9c52988a6852f180459641118b52077c46784290b9211d4474816d08a6097c53181110e4e0a5a507c72b14b232e454844e9961629d42f4863509d11aa61d1857106ee22fc46088c917fe1fac58588451e3232bc53c85b918562ed41da815b04aa2ee435488a89417180c21a83d4940f03c43e08a1c940b1f040454a0383ba2d824fbc5cf03be1a724f7ca7516163522079c0cd02fe03cc04549dd8e1e14143bc48fb911203a447d4187830e022a13bc29304ed271e12e825b1e3a31ba457c72b09f2130c22a88af093603c425c49c38a121de208ec52b0219046e08d811d109523c60b188f0936305f40c8808a8f17060c3c548718272346a27ac4f50f9621c24c2c7191ea10fce182864f1d1a1dec28c86f504320fca4b2c43507a5244621d86d091e3098c04548d58c062352419c30106be064419544298b5210a2342c8a50d09207631f87668d9f13e42848c928c9713342a645f3886a16043d7819102fa20722c6c45109ee0a7a1fac3f50c95122e2e9848a89df04e467184ef0025025604a81f6878717442278984845320cc20642138426195c12040ff9f3a2a8c07f414d8cea0eb209cc139045207040a64229839204e20a6c7470e920f0c64983dd029a0f0c114870d0e8e1d2464985f303d3119c4be414d87861d1c3a4858d19260f7411481390e8a1cc437b87030dfe25f449680e9059a0b2c0f481ed063a05346e78f1f07fa1b3c4e4418f831e3de203fc18f00fd17960c785e485b7063c16d41cb831e) (ReplayFast.packedGroup 6 0x120c71d852089f70bdc438890f0a1e10f2213c3d5093e01e2203c7090df6114c2278f87059502560e3809508030c3c73043f5862205847c38193026614e426943db85da0f360dc8b22876f261c70a847a873337c44e94359858e3e1c0c88161000e00440e681f70242018219dc35f03120c62192c035194d0b561988a59152e3222160cb65018e2a92157c60314c62a8404582af160d0afe5f78d92821f180c08742af8872009a088c00309063b4402c8b0303ee1c9447d857f11be1c4447783a318721d344d1861b022216b44348371108639ba12dc4ad071a36b2116c28914c907b61d5848e81cb14b40728d0e83cb23047a841958e121bec43141378ece14da087c05f095e2592079c9bd006a2a82034c6a91ea101360c68d20800707b4079810f002e07b439580f11656000c45c804d01e6035c4df80d3129a00c402980bd00d23b3c528816303b6077c100808b008a176c0c68c2909ca11042328a75014323045b5406981e20abc46c8709008a30a2026c0f3006600c402980f1002e129c02689c51c2618047208a5101420f5469086c9080210fc0bd404d81e600cc45584a7002e035c4df80d3129a00c4246872b01e215c402682af058e1c240e781db185212541d0852302ca177c2de808b112e0f6c0c6404d80a63b3c5288163039e076c100808b0bb6028c1e6872f07420652001c1ed01e602f400b848d136a23f40f2872b01e20a9c564845710a2033406781cf03be25344df800300be129c5038a1d14a2353c3ce8b7d011a063405183a11332139402689c50bbe15c42de889911262aa43ef8a750b663c240dc81bd036a01a2026c60104020f542d18f828007005c0f680f3019e26fc066894d1592077c0ed81cf0e56214422b82a7014e02f424689b511fa079407889b9008a30a424d84a50a4605c4272808b0286023442c89cb0006271438681390e1615bc5b588bf118223243f58a75110216f457783b30aa9000e2468377184a15c442b885d14ea1fac4218a7b118216ec57585931cda1a645dc81b9036a37645368003113e20ec3f183f5009a0eda079c72b01e22cac00b813711720a9c56488511c56076c0ef84a7008a03ca09bc017091a23f40f2872b01e200640298115094a129c25089b9137e04dc03e808503b62874690829904ba07dc0ff81af0392176c39789c5119623041bb8aa914ea2c2c77682bd02d3350444d4137802e03c40298115094226fc25389b9094a12346b5894d026e222445089c50bb62c846124137802e03c46b5894d02d20a8c3848053022a12844df80c7094e129424681e50e5601140a1849b10b2059451f89cb01161f0404b8543045a04dc163422d802e12343e087030dea014c15f8797153e2ae40fb8a7703921dec75080470c9e324a0b4c01701e2014c08a84a1137e031c25384a5091a07943958c0b055e28740ef8a510f82025c0a18b7d026f04dc0e48e11006e17fc1b889c915de2bb434c413793320a6c4df89b9138a15c41bb8b23035e06e401b896700da0e62079ce2b094a03c422b80f3017637540b484cd0c962df409b41e58e5603c400b848d03ca26641608b7d1c8e0cec50241e58e5603c4595801705a60bb46af896703ca347c45c41f3844a0732036c3e1080a01b44b940a59c26029470b41ed802e27020f2c2a71816115c0ed80f2834709e4661419980a613ea0a1c5e7025f005c4dc4119854a075c0e088df139e096c531828901da05b416386ed06763a1410f4017802e041c4ba40178286068c00b89a9127a03a44fd8119152e07fc2ed81e50e2e04bc0c08199039222d444e872f15da2d920ccc5250302068c00b89a9127a03a407189fb02322a5c0ff85db03ca1c5c09781af03e619241168879038a0c9451d8955146625c44fa80c705f207b41bb872f082a06620f9c525031621540c08a99025e24f407481a3158a005c4d481e500f227ec08c8a9703fe176c38b8047079a107c21f83df07c20f7409a81c503e60b543d8872f119222042ae84e509c6257a0f9c32f0e2e0d24397826d1192088444082a310321574175830509ca07ca0d1c9a90a4a079403c89fb02322a5c0ff801708ba04bc00481a1034607041ac86031532062c1978e1d04da0d241f0839f087e0f321acc12f038206844fd8119152e07fc0f2804706b21af454c835704d90d664fd8119152e07fc09781c103ca011c11680171352149449e80e30bb61c5c0d7892305d606041928a3b12aa28cc4fa80c703da0ddc397823103310c96192811d15e10c965008951183a35cc5b241f392aa2584566895e83db139438b8155147214ac5b28d7510ae218453a8abd1552230415e872f0dc616d46a541558e66382200bc01714a904661988a12802f079409780170286180c3008079023205542568def03da0f344d4818b14b210fc1ee83ff18b621320f6cdef0c02180c09781ed03e6176c1b88ac514e206844d4832506663d72192cdef0286079438b812f035e062c54c885514b22c74136867506920fac6b08325149628cc4d5873f1982352a192c71716ad07d614d81f48333232c4608aa916162bac7c285b312b105560f2812f002e050c3018601023207b45118a2b144e26a409781af03ca31ec45f88c1157a2c2c5e08df90c7228b44b78359037e0c3c4d288e11b4e03a45178e51058d046603c8035038a04645118a2b144e)) (q (ReplayFast.packedGroup 6 0x1b1204bc0171b4e251a015ca311b4e005c1518231064e24743a5834b114e11d46f8802b070635741f083eb0ca6338c2be8519012e2f644a38933129624ea015c017064e0a8c3a588a71be2073c118834b1b4e24743fb87bb146206ac162872f117e23043f58b0b012e246c01582d307ca250a169cd77149500ae11887bb002e0c9c151874b114e37c40e78da7123a1fdc1628a31069606ac39788bf0fd6025c48d88c114ea11d416985790816222c1f289e90056106204bc017064e0a8c3a588a71be2076c118847510262a4439587cf051e214409a8489012e253c26781c50ede091a205c017128d0e0e1b98285038e100420582a3064e229c23a8f0b0b16057c009813486c30d84114838288932ffc2248821097e1f12216c42d0fd20ee2292cd1513b9148624e8aa684af24e424e893a84ab18c432287668457149c6c241d389ae118a0ddc463088e111442541b384ae3c4a0c3c1d307721f9c40341418ae23bac65b85b904aa329434388a9114614a43b3411b86ee11ac430885d0fbe29ec5bb8c2b037606cc322822b023605020bbc177030d10de0f8847e86db3b6421e41e38b06078c2d4861d03d9088646588c101ff2aa458588dc80ef14dc07f81e500ee0c444dc836d062208821b6c36d06221c3c2898f9106921de421b89c50716194c3328bef192510de188870f0a263e4462b89c106da0d243bc848d086e31ec397892d1392177c256805f0d4225f221bc62706221c3c28988c1161624b462f84ad06e22c041ae8d1886db0c4450b897d0622144c4968c5f0f7a29c46b2407781fe01dc4dc82979266087e00b898280ef07942898077043e26043a387490692005406a8f38843f079410f886904432ebc496421f80ee079411082f7142e087c4e481e500ee345455585370cde185c30a861b138a2aac313848d12fa277c392852101aa0a5c7c7422180ee079428985370f76087c1108349155619bc1b6818112850db628983491556186c30a86170c4e2dbc1b687090df614941a5843702fe24a2292c70f0a26315c2468b6f0a42292c4c789ab14661cfc2958525117e2ffc55e8a7319d6077c24745258d3224fc0bf86888a4317a4397851311822c2c1ae8e3f06e2317c23c892903be1ca21c2c273177d0db61a4870f18ae11fc23d8371071a12b4494834b14e21c2c2d48699117e230455e8b0b06ba292c4d58a330cf61cfc6a5435d8bd2225a1a4c70f0e021d1c3a48add08fd088610f80d51252303429b87bb0442034406c80d5155619bc30a861b07d20d2c14bc2a5017a24fc49581d703ea175c2d48cda844303544a1421f987e0e2c1b68f3903c3070414b407783ca01dc74d892c80ef0e1474d870f1d46144c03b8b71043e24a203bc3e100ee24a43dd8b6f0e1e144c1ab81e0843f1c0c38086f708fe336c0eb85b483c30f8410f81e10b69087e203847e83c3087c2908349150e0d740f0826c843f087c1108f4100223e1a03bc74b1252229c1a582a3064e01da176c7bb1312248c49c40ff81fe07920f4c7470fb107964df81259272044600b898881ff03fc0c4848d16de1c3c2898537030224a400287bb1286251c2f7872f117e232c4608111157a2aa4585844f0e56325449582ed05361cfc092847f108202f40eb884d057a25b418e81af037207e466385c9127d04961888371030a283c3818a7115560e5c3138897127d04461d884b71276149408e8f390082077c2d4859b08a62b4a07fc70f0a2614dc246812501fe24b45c280d51b7a270423f89690956110437d85ef12fa1cbc45f81111aca2732088cbff100637740ef8dae81ff14dc1b880ff125a1c3c1d88b850f0e27040f281e912fa38ec75789cc81ff14dc07f88b9125a0ec45c283ab13820dc429b858f12fa29c40f28901175e070471d81111399079624689c511322c2c0f2458f83ae25f207fc371072e271431c8899110a2b8c3f588b101fe073c4968b85138229e40ef897c81ff0e5c4e285ed00520364347892d04de1c3c289858f1dca03fc2cd86fb14a20b222c7cca10955049638785130762272417b8737138a24b40dc897d170a035400183ab175e227441f811d139a163c3e18f991d5e189c68c889108a22fbc09281cf073a298c347c0090d1d22763878587166e34643bc48998bda18e444b488987de324a2f5c47f111211e2277c1dd03ed0db628985eb19c61c3c5f7847f09de00541b6489783721662444c44f096d21a638788689107077463b48798322288243bc4eb0ab921a6304841082d713340b5854a90ab1a9c57a86030d9920ee227849d08f51636254858c8eb3178c56b462f8cea34ca2cfc62f0eb219043b2457f8afe0aa4385459b8dea35a20a6c6270b3e166c0a686ac8e6f0bdc43847358e6a1cdc20643f98bda1cbc1fc88c081271abc04986ac905b1b5c5fe45378a6e258a414c1391b8d16ee09c85ba902f0584045447586960a8c543826108e90b560ef85c705a914de29b8966900b1ebc46a4093812620423e0c5a903be23a4164479d854a39223cbc60910591d7e4828f4705911bae3af89b08d7b1ed43a68bbc8d53073c59f81de83a716e42de825503a51a2e56a84788c97148c295850509521d7421a80548c3f171c55f42978afe0a5a2ddc70d150516d606880d907b9168e0b886dc8b0f13f43a4845112a51556221852b0d1514de00b89268a4b) (ReplayFast.packedGroup 6 0xec452c8941080e064c022811d02c2059424d893a81231234051894700ce24b4015892b127e17b439788bf157a3394463884f1192220442287eb08ba23ac4978ced02ae14dc04886270c6e18a411c808d0462073c5cb81de846329643af82c70e0605841508192812310945d080930d66077c33a8811011a024452c83bb0ebe0e8436c415780ce1094475892f044a18e403b8ba10d5a1acc492867904e639546f58a9b0b8636443b240a3927e24b424680670e8a1ec45948da70cea0c3c29b80a312660f342f689430c7210942098b62814724b46d3893f061e14dc0dc87b10e8a2ca433a8333091a028c4a185e90c721cbc45f88c1118e1fac585884f0d522f0435782c90b8e09bc37e40a3866621346d3830f0f621d1438786bd1bf6180c33b8a8d1cc6101c051809b039a00c401a83bf079d00ae182802a822f1ea429b4067822e019a099ca5906bd046e2f488871935045e304892c80cf24a4496811b1286019c386893f0bd21c3c2468a31000a0bac18789250a6e2d3c31c81b90c0d019e08d8943125a0fd449486eb000a08c4175830f124a14dc28f877908ea24fc33286531dce19bc4a38067017a2d3c2c6883b0d7d019e495873f09760a6c492848d125e1dbc241853908aa04cc26982570946045c49985ef0e5e22fc46588c110462af43ef8a7505b20d6c0ab8ceb00ce14d410388748edf24ec35f860105aa1a643b7858d12711dbe45f84430dce3a0a16ac2d50f811afe49d89330756185c480466f8a760e9a30bc5ef091a2dd2099c53908aa145c269817d026511d608d89430bd216241fa851f0ef224b4375830f0a6e24a40028925091a1afc05e8b4f107611d433786150c2e1cbc4608b0b1c7e077c2d4886a88eb24b4375830f0a6e06e41fa851f0ef224a40028925169a11d235fc92d0dd60c3c29b81b90236250c2f483f50a3e1de431382eb091a181e110872e88eb189c05e8b4f1076279423a847912761bec22984a915a624cc0e7889103bd147e49686eb061e14dc4948005124a0bac1fa848d0236250c3808139127e17a431c81b90e5e23041108b0b017a2d3c6d5835c87eb24b41fa87770dd50fd628689250a123034496851f064214dc17c8505169e24e426a811b12861b04495829b07ea24ec5d6886114ea2aa446082bd035e06e449f86990f310fd6494829b0236250c1fa85e30bde1dba1fac48d06b20af40d781b9127e15f42d6837115ee1cba1acc48d0fb9083e2b886be8237046c3ae8871125224b430383050eba046c656817d03220d441ac8d210dea1c0c38482a70ef2083c1fa8f0486b30a440c883511362283c0ed83588eeb316450746eb946224a2303c6071259046e28f864f125a1d7414888d502361dd4303ca251251046e499851f0c9e181c28289390a1a24942848c0d09aa24b43ae88eb125e1dec360832105d624ac29b8b4f104a046c375857d127d20964968b4b0a3d1bae5a782eb126624e4475892f023624fc25bc5ff1afd0f6e3ae8745096e0f6c28f864f0d1a2fac3668edb0ac2271c04587a7066e24b235fcc2b0b1622121edc3db0cbe193c773853b0dd50f6e3ae87451a3624fc35f843507b51afe3ae8745096e2d2437686d514c6150452887a4896f1d143ae84b70d7e193c3468b490de21bb43128d390f46098c2a088018116298c48846bf8d7e1bae375892c8d7f1d743a284b71a3624fc29d85411dce197c3fa86bf11aa0f6e49983db12511fd6218860f94c61b4225bc51f0d1a1d143ae89290e4a12dc3d1451f89f220921edc51f07b6251228fc4b70a3e123441985e70e5e232444088c115021fd431386430a6e183c4958c61124a2be4496460f891a1c9441985e70e5e22fc3f585710c1d1fd624687250bce1cbc4608a81117e1fac2b88a431256183e1518e290cea344228fc801125912de199892c87b724b41e6c7451066179c1d8872506660e9c35e8a5d0cea20041e68ee70996150c28f893b096e378c65683a312a624fc29b87f7127215c41bb81b916750f3641985e70cbe390c3fa892512722d3c1e68de3195a1dfc49f8537060a15c41bb892b05360f6a1e6c65f0fea390c4928b4f12721d1441983ff079a1dd430743cd8cbe179c75086c105d60c3c495853705360a4436a85ff127e15c41bb83cc90030ccc420880103b626c2420c695136120ce41986ff126d20ce459892c904b142477348138c9e197c649429f89520a7a403ccf70a6d197632e8536849f1acc12786ac8fef1c5c62047f58e1e143c7cc478b8f161cba3f4c5ff1dad071e30081c71ae11f9e1dd8dc507691f66349870d10e23af42da46ab8e6614ac58d469d8ef61bb434e44239336118c35584230b6e215a3e7c0150016004c1b547c38b060dba3dec1c70a6d1e463698e97013f10f43fa807d013e079e5b481e68edf1e0c499476788a22e0466847298c7a1aba309cc970d5915de2bb86128d8b1c5c4ae435b885216a40ef88e906b51a3e2968e728d0f10d43d980548b6f14ac55e8bff1a9608ac3c886e30dc216dc242461d906614da2ebcca30a6d16d609c887c8b1f119c0ef88248b171c7c1d18bff0fd6353478c4529851a14da267c50f041d0c061808536897f32fc29b448984ba1e8a23ac50f12d10e0e2fe875d086a1b54365825f16a50d2e5d9821b04c20fb2169c30f0a6d0b164a48017124906ae29b8093050a))) (q (q (ReplayFast.packedGroup 6 0x19ce5c085368ce33e2c29b431b863614da337cf150a6d19ae1128f888cd31efc29b46679ef614da331ce750a6d198665585368caf08947ad465590a614da328cee30a6d18de64885368c53089450446079c7a14da2cec8e70a6d08f611e85368b0b206c29b4579953e14da2adc2251c0114d611289e08a4f319c29b451f844a35720e1c1c30a6d1466484853685170a2c29b44fb995a14da26dca930a6d11d61128bb2885715e429b4421973214da209cb890a6d101e5af853687eb08945ca43e396a214da1e6c225160d01ae0358536846b08d429b427d84fa14da13dc27b0a6d09e613c8536842b085429b43c9844a19c21dec6570a6d0e9e32a8536871b0894339406f80de14da108c2110a6d0c4e1898536850b0a1429b421b844a086a121c2430a6d09161228536871319a429b4241848214da123c2470a6d0c66112831886e7194429b435b8cc614da187c6610a6d0c363338536847708ec29b4309861214da0e2c1c50a6d06fe0df8536850f0a1c29b4289851214da183c30d0a6d0bce183853685df1c8c42d42c38bda0ddc65a872e858309ac2a942b19286264c00b89c8842f04e457941d58b0a075410b81ac85431284150420d841a14da150c44f1b2a2a8c4c38368851b29bc534427783ee07e402f804684af18043e34255819e0ac46a7423f847e14da118c5d10d2e0ea402f85c70c3e2f4c5304227800625f20dbc5270e2a1b6a0d8c7150cf6178c3c541ab8a6e141c2ad41938e221c146c182f282d32ebc4a6415787123caa08bc6f7011d026e2d48004811f001449440638cd60c3c3dd828d08be32b2011c42110dd001603388eb125e1234496808f1272026c4a1802b1256008c08b81930e5e22fc4608abd161600144a3873f19da33941ad893f00c60c7452c873d011a1f3420d4063891a1cbc45f8abd06b624fc4608b0b14ea23ac426890504aa0a9c49988bd06ee0fe400c816918410016246808f1272026c4a1892d022e064c39788cb1552008c015892b0f6200140314117804624b4015892b0136250c04789390d32232c5548117012e0c4403141178136250c033808f12721a64463884f11962aa445f8abd1576178c011892d005624ac24688eb125e1cfc6768ce50cf6028c6698ceb045624ec18e8851109a22f408b8577192e184c358863f04e6329208bc02b125623ac29b830f0356018e49280c70b65008e496802b1256019c04d8943011e24e424688eb125e06bc08b85e30d3222fc46588c1118e2aec55e87df14ea213c0ab8ced19ca19ec0518cd3045624ec18e8851109a22f40d8853701260c3c142862703560f8c12389250046139406382ef00c506c62f18577192e089c309415780ce24e408b8699119222044608a75157600ac49588eb125e251c04b83a7061e0c442918537124a340c15c81b7036215dc2728ce7193a212a08bc02b1256019c0ab89471b4e0ccc18787c1022d055e0c9873f02ad064e2f785e912660b5449f415783be06bc246872f117e232455e884506b624fc0dc8537050a07e40fb85c7009624cc1bb8c3c8137064c49f892d0f76023c49c8067091a00ac14880051256249427282311b4e0d7c4a3831d14b21cfc0ab809b10f624cc25c80390a4614ac1fc8045127606bc1618492846324b43dd8005124a00ac4958193127e023c49c8067091a0c3c29b80c7037216cc40f8a67150a230461289331d262b020c9c92d0f76023c033870d02721964438877b0622064c49985b5079a011414885ff128e047436a893b07fe22bc28c4193925a1eec04789390cb21c3409c877b062221c403385fd03260e3c2018a710a321314261870b074e16746028291078a08020c9c5fd0f761c3432c86c112560a6c09c877b0622249417580671b9e16bc38381af058224ec1488c15141d02461b98536811f1c3c4968067011e04e40c989330b1e08c44a182910f7617fc43883cd1c9a13ec04886771c5e11bc53889ec8463019c496808f032624cc2468b63118e213c4648881117e1fac2f78139005624ac3878231128e1cfc33d86bf1e3e2e84227831d0c4e1e7442888bd072e07244db856f0e0e3442118c067074e07362918d9c832724b409c802b12561174246806705aa0e2c300809112862d5433b83730d8e01dc49d80a3128e1ec4594855300fa02140c940a38bc614ac39f8c4881231c3c3dd887117b619da047c92d005624ac387848d00ce24fc05189470e7e0244499823114b2213412a85df04ae076c63488bd00ae0e340e6894305221eec301890f0402101c20f803108fe135404742578e7e296412a884d05920a9c45e8257039a250a12bc2910c06386a12ac48d03be2b043c18905128624ec38385e90a5621ac33a878a84630244499892d051e017411881df0b8e07fa118c92d014602444998157128600ac49589470e7e019c49f81cd8cf617a4246872f1e3e1e2c45f831d0a561fac3af893b0e12127c21541578f7609dc5604091925a00ac49580a3128e1cfc033893f091a17b439788bf118223244118abd16162114440809112860a443dd8005124a055c046823103be2d2c2e786770dfa386c0fc8367195a0732118c06719ca1cfc49688eb125e15c4118831d0e7a1e3c3c686830d02333c1e487d30fca0dd450d83bc8463019c67288eb125e319c1af853705d6136c14d8f7504aa094420d41578522) (ReplayFast.packedGroup 6 0x324c21889c502961a9c2e7848b07c5056e00e820f0eba00840a589bf0baa1a9c0c386b28043052c107875d10e21c3432c80810042142428286cf07b635fa0a5c20f029619643ae88710d9e141449683830911052e00e820f0eba1a9c2b983e10c9e149423b85730c9e1d740ad814a8c3f1d740ad801d0c1f1a9c23b4573829610d400e820f0eba324c32f86030e4111de4df8187891627120a5c01d041e1d74022857319261b3c32f8c6d0efe061c4df870f13ba1c040a58477076f12ac033414b893a20ec563814b02020eda0c3c20f0ae6324c32f8ef5030e27122b9cef50eba0f843278525138a26fc0c3c9b9003a102c1bb85710e2a1d74353848b096e0b14063850d0efe1354235885710ba1fac4218a7b16ee39b449681b5030e0e8c113450d818e0ddc18489990e7e0a6c0338a89044d12de3ae850d0cc1122e0b4892c87b71d741ed44898c9e0f842be84b687b710d42c085be868f15cc318859485df1bd4381877884c7005c740420f9352019a00ec01d13520f6a00ec7450eba083c00e8509086231b41778b5307b50076131801d19250bbe34a84890da10076107801d0e8a1d7429d84f9126a2c547cc420f803a098c3a2875d0cbe1b3c649853b11ca1a1c02a8935137e26e420f872905de293200ec6a70c1e14ec68c83db068e183c29e89c10eba1d14307855f1a3627143ae87450c3e26fc30784af0abe3e6429186a713721bb47ac8f1910ca2c2c107801d16ed0bbe3ae87451a36122c376879f16920bbc31383a3138a15c42f083771b711ca63a287a50f4e1bb435c8b488c1f1d14394875d0c1e1e92394c729031a0f6a25bc70d096d1ca6527897c84c71a343ae82630f4e21e43ae868d0e8a098c3d0860f8e4a25f2131c75d0d1a098a177c75d0e8a0bbc30787a710f22702307c53b0a821d743a282ef0c1e3ad432f87f48c1f1d74131c7450a82193c3078f990de21bb431287a304c62002307c64f0eba15042b0860e8b4b1ac4394842513fd0e5637a87070b4a0e546bf42f5991e272a15dc2f50575059e1d181668dbf19d42d483ac8d3f113c24f8d9682af0f2c1e9815717e51a1627187608b2f2ea455d84631ee21cba034c5df0e2e01a2208c26b091d0d663ae870f0822375c4ee41bb85f206e40dd8017057a207c54283590bbe26a45b28aef06e214de455898a86b30d6415e41bb85f206e400b89830bda06ec3718f6f142210544ca41bb86ee0af4591881f0dca2a1472f4169881627240b480c7037604ec22e897d044e120c404805f095e043c03c85a903be18443508957188d06ee0dc89b90bda25f411384830a6e0eac25e4169881609740dd89b902d227242b885810dca1b7c2b7840b084227044be852b097a16a40ef83a107da19d44334169881609740dd89b902d206e42cb4421894e017c301869f0ba20ea42108be51129165e4be82c51392089c301805f0906165c03c85a903be280c4718d6b179605b22cbc05f0c0611742c485970bbe20fc57f86108b2f110c162848d0e5e22fc4608bff1d062c2c60e8a530b2e038c3a5830b06e2283459c863b937a022a25ec56f0ae21f6a0ddc3770bda23f44da81b9091a1cbc45f88c1157a29d45858d4116ee225c61085970c62191406482db0dbe15d40dd84bd0fa21e2c744868482d3272c31485b1044e2b340b445b18c8606e42d84507802e265212ecbaf058905de725817713e108f626a84eb08f2035606a82c480830b145938040835718ec73e41778a0e08f417981ab00822c9c06c806f08f205dc01a825c860f0c1c16247678272201a3b2c38f11551cd6388838b1452033c2298d628b1f129c210c5d1084101de17c80770589137648083ab0906000c2c74137995e3acc26e81368dfb141c16246bd8006120c257805f168606a2205c9cd0816265a34bc0c719cd06260c482c48d23180c485414d86e2231c42788c9108a33240a6420b84163e6a30fc69113b90d562278354838f0a140e344218b8e017c30f869714c10ca619489f086f71d044ea435b8dbe1d0c1bd859682b70a2446a413782b604da162c2c512990ca617e8c5505f60bac54c8179041a0ca416f835b026a0aac05b82e10dee0b2c4eb435b85d6315417d8a9905fa1d5421089d686370bec29482f105d6060435e892b06e60d6c783831a8d7b060435e892a8d7f1c3c35f458b8bea0774476454f8bfe39344d8441b841a090208fc11f0ffe106a23bc477130e0e741ef854f131910b6002894487f71fc473f8734876b000c4c5420f8bc20ddc2b883a30dfa162c10783fb107a2ed421683b483cf079c0ff42238446090a079c07b182a26f40798e0c8ebf23ac47a801711f91cf62ff8e84888f1df475081e909f2324a060c44701821192345c68b08f51bf6221857106ee162c703425d84c6097411f43218e8e0c8229bc37716611016202840908ed085e10b853680c7018c29b46eb8fd214da0e3c1c70a6d0d2e3b385368333066429b4225844a0d2a04ac0950a6d0afe11282be855f08941574077844a01da19dc2250675068e0d18536845b08b429b4401880214da036c06d0a6d117e22f85368db73c0429b4213842614da36ccef10a6d1b0651a85368d7f3ccc29b40b9817214da058c0b10a6d026604c853685670acc29b4321864214da35ecafb0a6d010e02185368d6721cc29b4419883214da357c8d30a6d)) (q (ReplayFast.packedGroup 6 0x6b44dc805f03c218440fe81f7138a180c13781b91392177418a853d109906b676481d701ae382c1138483019e07c41d883ab0b32136c2d489050f86123c0d687db106a188434a45999d9214f43cd43159d9207c405e81e10c2227140fa81b90bba0c5226dc227023a185c4e4801d0232272c101cb5d1389003e76481d701ae382c3ab80d5162e07c424684db13321ce414d8103058e0b3418e86f9035a080c007872e820703b4081867089d3075c02f863703ee03b452882c6814327142f680a106ee18d42f68b0b09d20ae42cc4745833a0e4a39ac4a700f10f5e49880b307ad1ca625580d50dfa11ea392c0d51f39169e313863d0f7a169a160c3e305811c860b48b0087a30cf434342e788a60b9a1a5c0d50dfa11e2173c1c30695084619e872113220b8202ec3d10796017421f412985e60844058812905cd05ae0b582e28e4705ac346472188be0cf4205471f889e0d541e18b6d02de1c0e6c3854c8dd719d42918690892f125c331c16f0a99034e28a80d2824f049c33144638886118a36dc1bf09e7071445c42c18d220b0434640d38376324a066c0d3019a22e2206c6ed0dea218c1bcc34301150a7624685ed0e5e22fc3f5829d0e721ccc4cc892d0dda1bd4113897d067a24147a282c8853b0bf424685ed0e5e2304540850b09be23244228b0b11962aa41d886f1136a23f47c687631b161d6c4e484d509e610343f2892d0956089c4be829d09060eac25e87db1cda276a14ec37106f2164423c829d15291b2e5318ec08d5f18c4343451d8c62022a18ac33d133104ee09d83148a3704ec28e431982760c6206fc13b01bd0b1609d851a80e704ec0394135827604d206ec13b01b9054e0a982c486270c4c162417382e60b120bac175058901ae03582c4829f053c162406f80de0b12069c0d30589036606c82c4828b0514162415182a20b120c2c185058905fe0bf82c48303060416245138a260b12185c30b05890c0e18182c486230c4416240cd819a0b12068c0d10589144628882c48a2b1454162412982520b120a4c1490589048e09182c4828f051c1624127824e0b12351c7850f6d15463c285508d371e143dc434d8f0a0d322a6c7850a9901263c280488d2b1e14351440b8f56102a348c7a108151a363d2840a8d0f1e8c205466f8f4e102a2a0c5410815188e311840a8bb3176420545478a8e102a330c69b08150cfe19f840a86830d042054337866e102a19ac33508150d0e1a1840a868b0d1420545438a86102a2a4c549081517c62f8840a865b0cb420543338666102a318c6950815187e346840a833b0674205460f8f2a102a19ec33d081517863da840a8ba71eb420545c18f62102a2dac5d30815161e3a7840a8ae71d34205454f8e46102a29ec7250815117e3a8840a883b1d1420541418bc205021f9c3f300390d9e152836681e70a4c07943b7883a0eda224c7150f15028e38d80a2850f1c7c22441a587c2117a04cc2870131067e0d2819e86a71bec5c3421986a60862223c139088d059e38f816682ef18a40bb453b802e153a0c1c719030502561428094816b1c6405a44458e322b0a12dc5ef1879074e22281d280a3014412d435d8c720d7229cc7330f1914962d4891e8a1b1c3448c45098e1a16d2281c75514fd133e38784ce8a030a4c348406387c2018a058c2a901610956250825485db0bb44df41198bfe046227fc291100913e62e78a0289970a2433744b7802e3932213c747084d08162be820480870b4c02144b58cba1baa048c139012112963878786892b16a44fb448b8e1a1702041c64f010512260e48e4088ef1cac42844318e2a310c55a8f50884f194c479419383261cd21f1c53b08150f6e387850f0db50ede162892b115a1aba1c1c71107c21f221c0c57b04850bce17982c486db0a242e7819886b31ecc20543398e221634254838b086a17f47168bdb0f9e1f24382814a831f14f4205401f89c62a04659862b0356063c00f8380846312b411842d78e06313a0dbc4d7036d047e128811f05ad0ca649f8017131d0c6e49f898f002e2712167c36d0d950a5622884ab09ee11ea133c28306be17d41338468843329641a7843b0da904ae10c812a84fb10e414a420f8eae0c6c1944207884e0f3a102c3a70db106ee28082c482d313fc162414b8e22140c5f8401d803a019a078c5f50d9900764d4801c8043031c0dd401d92fa0074205875d004213e44388169138a052c07889bf1382081418784b70efe081c1628309096a0eac4dc80c7059e0ddc39f829b151220fa102c01d0eba008427c88710c1e05a61db814b803a1d7401084f910e21a9c0338205099605a43308ee5029505a601082050996148c03380f1003a1d7427c88710e921a9c162816916a6081c187814b0e1e2a8c1ac8b01130e0ce40808f4107cd081e3ae802109f221c41ef85250c3d05a643887490d4e0eac2c389c5137e27044dc80c702d23d6418787790de21f6a102c06701e20074205875d004213e443887490d4e01545d78435058a0eac2c389c5137e26e40b4830f0ef21dfc378850d0fb503c6010853908aa1cac03380f1094a12520c3c205040e212a0a5c9c502d226fa010c20f125a052c10788130eba00844ee874b0a0a1dfc5d78b53062a09f20a5c75d041e204c01085250862052c0adc5cf0da9008610789bf041e008400e875d02b6) (ReplayFast.packedGroup 6 0x3760d780b30812007406e84f70dfa3b9c326849506e603c44e589c505fe3c5a078c53d06b2186430a85650d21037600e82f48167007400b82f50166005c204801d09ee272c6498b530c9a12541b98203068502ee29e869081672d4c0bd804d01c6298c4a08003090601e4087812f0746050c38c8017016613dc66289be8167076c0bd804d14c6005c204810703fe1ad4136861b192502ae38a87331b15020e52c832f069e10ec02486d280c714f4199868c804f16d437f85870ae61f3c1d64015802a1eec004819d0b6a10743438337142a0cd404581f10d22009c26185430efa0eac3788062804f1eec004819d0b6a10743438337142a0cd404580271696002c3e780130f86018e2e783ac806b1c3c0ad877b0c9e1e4a013c65f08661b4200ac0090b6a1eec20e819d06a21a1a004c00900c616043dd8015142a07c4369808b0b02077423483c109f100560318ac102f224a2004c0630b02002436180150782172c0ff4015801217d403184390116059404185f500c6002421c808b085e175400a800b0e921ae43dd87790de6057c269401581061eec00486b905de17d4031843901161b0c21785d5147a00d418882d30b02009c0558015002604b43a4845909a605bc05d40158f76018c2c080830baa002421786b90166005456088ba81671d241f3877903b20892055c0dd01be00440f98d70804f1c3c3bc87490692004c38e84ad01b50026013803501561dcc3b5865f01060c4418280630b02002405984ad1bb502ce0318ac11251002656085d50f9e066c2e585c508a219241df870b0166036c00482ac804f018c56080270b961924494402780c62b0405586bb006a1dcc3b5865f0bea17540418a3d05a60c142c0801d0f76069c07980f11ae2017c01383cc81e312cc07885d10f2503c604584b30ba211542a280f9156502ae3dd84e8810700d403185810f761ddc055808309d102ae14180f08107107c00e8063015613f4190850f0b0200d426a82d3060a03d410d80831ace3ad400587cf00261cfc38a864b11761f0c36f8ad881eb02ac27e850f16960052055c0630b021eec01a877704fa02ac349838f01ea24e44c48a710d1103d600e8063006a0bac18283110156122c0d7869306e216043dd877704fa031c577886115520af42d982991ede1a2449540ab806a018c18882d3060a2b044c4898f12f60a6c010892880e3147c23a83ec806b018c03887490b021eec01a827d0efe1dec26486f510320a44366835f0bea058c52c834c806b00d403187bb05220d7c0b1858101ea1b4c1e084f9015503d62fa85cb1916022a01ac0710e92098c03187bb166a160400e80350dda17443bd82670156055c54c84b2815710e436480aa806b018c2c080f50de20eb42fa8a9900c6160407a86f1075a17d411287bb052200d40f58b33154100d613180630b021eec59a80f50de20eb407d86b905220f3c7068035040103ee031858101ea089413180710de61bc41d681d9052217d437a87bb166a007428a877f01ba132426180fb0176126c1f384b300ae2bfc10041a787962fcc1e940f981f21cb207ac0f50f76098c0318b3503ba069c079808a834f058c4dd40fb81e6205a07ac0710f761d243be84c3098a1dec1ef826300c62cd42c0801d08d217d435c815715821924259872d01f6001c07a839f0c7502ae599808a80e3018c2c087bb034e098403880ab052d089637886ed075d02ae3a3864f02262452038c1a704c6018c2c087bb0652172c2e680ab1b921f3c3a3864f010609f403883f3044a14a2194c1a704c2018c2c087bb06520a5e1aa8012834f018c3dd858106d6069c1948296834f16040d385cb0106372400a436b86d6160c03185810f760f0c23483ad034e1bb40418ea100290f0e03187bb0baa0a5a1b5c0630f761d1c14bc3550029098613180630f76160414b826106d60ca63a3864f0d3909862c087bb065210e4217800b0e8e1754327808307e61b34130821b0a510ca62c087bb0b7e0ca4005436b80160d5621783298cbe13a214bc3e90f860dac1ee829686430d5433183c2852f1f6c66c415b8e1e35f2031c7bb02b61c3c14b86bf09f60b4c190806309fa1344773429782b60ca426d829686531eec5a587d90651136e26d848d0f7617b47a881b9119623045548b0b04c60c1408285b3017a2d2c2cc84cf0a12336400b8ee68b332d2c38787bb0e021d243b681170ed611fc00b84e907fa3362284c70f09fa2ba45f742638e1e1eec5a58263022e19dc3be42638e1e1eec00b8e9f0efe1df43a4826289b71c3c3dd83110a261df437b8181011d056e3dd8509052e056c313830f09b6007424685990c4217b47a881b9153918860c0893e8b331234063859882b7007414b815b091a1eec28485150c42136c2ccc599065118863dd8515018e04445a745dd8372031c61182f9154916665688c228a2b0c440dd877e82b72d2c0ad44e98b9e1f820adc29702b6136e4c482cd802e026a0adc7bb0a120c6c246801d02b61f3c009800b0f863d444608a75184a1f6c4eb415b8f76197c1668063061214a4586815a859b00743dd865f059a12340dc83f8891f0c4428a877e859b135427283110efd07c62c0890a835b0a444a0400f83e2089c06b8ec91c16075c0d684e9020626e416688f70a7a179c30b811d001e0c564e4801d139506b676481d703e2)))) (q (q (q (ReplayFast.packedGroup 6 0x212c2c8881501ca1d641258275012602346d986750116148c1a2840a81870a6c15e80c306b5041e189853d083a0adc15a8bad1782135431387810dea04241004103819a040c595410182fe05cc04540c983be255c36d861080df17a41bb8c1f1a82118c06482b9113500de2128d9d0dd61ab2005c04d063624b401b89bf139601bc1588af5001613ac17e897d04c2041c241853d065231f46c588bf0e72266419e82a3128209e44318079137212b4779400b80de2bd4158892d006e26fc4e5800b1332392c14d873912fa098408081078bbe17b442480388203120c4df892d065226d447e8c7d1b1622fc46588c109ce2aa45858a8107f6142c3fd810113720eac25e88211cda1fbc22581b501960af2080c4ad00be180c5328def047a01ae5b48ac480172bd4158845f05e6002c2888169192614641b9861f048a189403587070291002e179833700160f5a037c92d0652272c353856d00de13ac17e81a680df18d42f486a712fa2dac29e88c11502290c4cc82f301ea391c19e814705460aa201bc9cb06d62bd415884e3065200dc17e80c7058621644be89b90bbe017c01c403793960dac57a817f02e6022c4be81db068603fc1638e0b0202041c03781c5064a00da1b5c5e900e9056e387877b02b634621acc19d03de168c34841ef8b6a07ba1aac53d00090d3e189877b0efa06ec64f434d8c3e1a1c34883450a950d063bc8cfd0c3e1a1c34883450db90cee151833683db1c1422781ec866f05fc0a442c98592389c163432f863617a4158404d809a03f41974335880a356a197c04d05eb26a449442e3850a187213ec5b50ae6176434342798546059c4824263833a173c369420d886a083446a41f58cea1aa20d3c5e90c6a03ca0a4c2f304c6069c045404d809a24b207fc53d04f9013602684ab12fa14f40078b5300fa076c1a182d710c6166c2b2856b0d1901364df897d0006110c29e831b04f2272c00e82b10bd2052431c8adf083a0ca40dc825d05f2031c07f804d05c61a340fa833d0209013600185230a82121c07182f5009903fe43680ff10c909e618d8149137e16c412e40a189060c6c4dc83ab0bda02841bb89c9097a2c920a4c14913962b7c4be853d125a107413c868d05eb06341a2837884f305244e58adf125a25f420e854107c62dec2b28779031a10320a4c92d05ea12ac4be853d001e2d4c03e808504f2076c1a1840d059206540a48e0a84fb076c13e42f5863626fc17a82ee8487304412143298e32089a17ac4f111fa25f413080c709062eb453a88c118f6272457a82f513720eac034832183be1d1217ac359086a180c369863116a624b2177c25d12590b960ce86b285c714f4348868d031a17c41a2808a84cf14f422f80f5067a099c174412d8cc204b216fc067128905160a2808a85b70ddc2f68e8f05b6164a07ac45f01e904a622f812885bb117c19f86ae83e317842c081f1004f3a5c013423f802e0c9c1808165136103f61998623002e14f40be89b103b62c7416482d7054e018c0c780fc841b020c02a41678a7a0a8c19e82830592038c0e7816682930c9423e4147867a10aa0a2c45f0b0a08340d382df055605240a3814512d22b1411f42a98aa62412094c2a902510a2e196868684f71d24678424d849a09ea091c8190246022a099c175030a0a2c0994297830a022a13dc35f04f626c2141c53d067a0b2a13ec3430591099e32b82c884c7117c1a08262834f117c19f81a684c70bcc09182e284c3089c496402d848a09040168072844b14cc298899d0b8619041fb859e840715cc34641eb88de0e5c5388ed2804f16d40ce80dd004e07aa084c10902fe2872100cde502fe10320fbc61f0c49002e03780d90e121bd40e28289048e08fc4f2837305ba002c0b4815283df067434341eb833a1784343419b833626520d3c20d05c1066e4e58017128905ee3b2858e82df220c54c41658546076c1cc8e4682c71c3c289830b0ef9057e38783090e960f6c25f815b077a324a0abc49f04621c7a097c01d0a0d04b629e83430d0d03ee0c7854f0a4103d629e83d08177062c06e4083810602ec49440dd866e0cd404540bb9352020c4be40b38c0610d43d78ada8107102400e80830166125407882890d7610a41c640b3803a02cc06e84090176193477384f705e902ee38b80f5003a02cc06e89450106102431384d5138a177c07d8ee7071a131c27b8289137e02ec33a86b50d6e07e40ed86a90092224c29e8b0b0d1a30ac1a28121137103ee2ef8717003a251431386190c2a02ee07d80f9017503ee07c835881eb007405980dd128a10242b184c30ac2157c773864d092a18541b980fb0da6298c0b8816f0a7e0b1c03c81ef07a63bd407a40fb803a102405980dd09863b9c1b98495128a176c30180f58e2e130c291862709aa03d40c780f98e660b9207ac71708123b9c31384d501e60bac33589b913820a8c3ea810d067903ce654872e81bb020c0598a2506a20372078c5cf03be07e206ec291035a159c4d8819102fa15940ed8b13024207dc0228061000e1dd407e408381ba1ebc041833313621594318866e81070374512823b0522102400e80f1071a168404185a905aa077c233885e810717fc51282910f5e007404185670a760cec0c8856907960a8c507807881e3007405981af01ba2894175823b0c9a12544a28f17127d) (ReplayFast.packedGroup 6 0xde0ba82968047030c01b848d0046002c026831b027a0cbc05081418a0e251209ec5b50bc206740818319006a24a419981ac8207117c14540c3806e0c6c0dc848d0046002c09e8929128a0ccc32182fb035a0cbc0814027833a17840ba8185142a009a01bc1410046002c00a841d0b820be4197831b0372123401185b5009a0ac431c872f0ebe230446488c704422c2c440884f018e031405f835d0b2a15d401b80c2828301a409ec1810015032e6f28a9702dd01961af818501b9008e011831b01960192091c30308be14f472382a3030a048a032c94503720192065c02300d1025e04b892880d30d544944035817623e41af40238016013418d80230069019632180e4806b005c38b85df030202844ca40238636051c18d804d001601a41588181043e032c20e85c1002e0a444c484cf0046189c13d8cd90c3e1b440c5843c8047002c00b82b1082a3dbc18d804d00d2177c0c08105043e032c4c4897f0ebe0be40dc87170ae21654442888f10462ffc3f58aa9101a0af406280bf006a153c1da83a3050e008c0c3822f027a0194370874102821f1201ac00b083a133c20a80170b8200d41a8841d0b8205e40c5851d0d0d032e0dc84e50bba1ba458f4069863601a40a382b08127153c20e85c1051e2a5c06e80ca80f718e4072406986360134005818100be005c2b882910bc2180c3248a6500ee079c0e78179035e18c436586cd0cde107c31385230bbe1c5c5e08885111a1fac44085bd0742017c1e68bd30aae13944c4401985f61a12005c04d0636002c03d89b9003201a449685b5084a18e42f6832916c623044638b0b109e1ab433a81b90b2a25f4113856f03be024a034c1470635006649682b1009a01ec4dc831b0bda006400583290142272c20e85d300d207bc2da85cf033a1a440b88a6304c63a5c21e8059007225f2034c2b1009a0064005841d0ba601a44df815b027625f429e8b0f05460cf4391826680d301ec4dc8069063504f6117813d05b101a647e8069044d01ee00c800b009a0c6c03d892d028e16d42f48639029226fc11889c118f6058e4608b0b095a017c2e385e90c7206e417c82210b2a25f405e856f03be37941f68a4703fd052619484e50e5e230453a89ef06e222ac5b289c0828f18e40dc80e48143190c17f84eb01e501ee496805f05620064005831b03720be403d89cb0c8602844be89bf001e12b407286a080f70ac400c800b009a10742e9807b0b6a067421081ef0a021a441ac817101160cfc305813b0ef901ee15885d3083a017c00c800b04c225f4241853d00f2052434686870c62187c157807b0a8e218c64986f5054604ec7504107883e0dc405440e58bbe1c5c61b40cb8a921a32054c3d50e6a0f3a03bcba303cd006649683290636039400581b9028e1c3c28980d50e4a270400c89c9065e18e463d897d117e2304463853d17fe2c2c4278e3f06ba16540ef83710ade21ac23c847f0cea12b41a986ad076626e200cc0e5028e1c3c28987251382002c22e807701aa0c6c0dc8329083a1a9c2e981630ef2266468c865f0c9e0a6c15f8b0106e2041c1ce89b9075600642f6850912fa221444684bd107e2ffc4228b23074602a41dc80cb0ff21f8a0a3c31b001606e419489bf028e2724197863902361cbc4dc88c1118e017c585884f1c7e16542da85c70ade25f40ef81ff0c5e0fb20a3c9bf0636002c0dc804d12fa089c241814713720eac2588e350641051e29e80e50ba6107402f814700f20524343863102010526005834506860aba0a3c1ef068a238a093c1d7054a05b4556410781aa12b43908adc81cb24b419489cb0636002c32180e5056218a40dc80a1137e03544be82270a7a120c08185df0bda06740ef81e31372255c4ad886b095a2b146a841038e5e1b5c5fc40a18652013418d800b0c86138c130897d01e602842ef805f11c6077c1a28a1281cb0c6c00589cb091a17a431c8629037220b2049c48310d501461f482ab024d011e53a837703a62c2c4f784e105b5002e005804d0636011c49682b1061e33ec57a841d12fa089c29e848300a2024c4df870f0681024e17285df091a23f45b2885700d21fac4dc805f0c0621540fa81fe80a314f4187841d06261dfc06981bb0699011e04989bf0d4e002c026831b125a098424180e500f225f429e800f0206266414d8047137212b402f8de51bde0524045867100a222e2023c97d063615c463d88c9108a22fc3f583290d4e26d41d88425050e105c1d18f7f15960dd402381cf009617940fe8957032e13ca081c53d083a0c24151833d02d60842072cc7b118e213c241892d137e1c3c2f4841d0b6a25f400781df0192255c4dc842501ca21ac33a85d90d621ab467e826f0c4e1de430789051c160c944b440e583be16d4383858306de03fc0b685790115030e52f837e8127013418d85e9136a23f4005841d125a0ca439788bf119623044648abb17fe1fac5548a75161622044be82270a7a110c5b2806f1372017c06485710676266414d837b101e1d0c081810702e6024c0da8147165e0af423080e5018505ce1be81bd15d5052607f81a3038a382a0a3c1b30cfa0744104824b04b1039669e852d176d030e64b855c8127110c2f4872f118215c414d880f0e8622fc1bd853d118e213c4648881161629d44658aa90fd62ffc06181af0572068c7848ae70fae)) (q (ReplayFast.packedGroup 6 0x1ec04740a198d222f2047c02109c6002c3998715063624a40478acd119e02ac49d89330bbe1e0a047c2eb05fa0bc40998175030a24ac1ab8165011501ee03b80390562008429484e300161ccc38a831b041e233c055821f0bb6177c0b7407780720ac40108af5125a138c00587330eae1c54010831b00ee26e42f68f5104660fe474882eb05fa392c0d786270836040203bc00b0c06017c4be826103fe076c404810080730ac40108039145a26fc16982ec808f125c248402d8a520b4c187802c80730ac400587150636008401c8f51118229d46128047125a0c1c4eb813305ee2512023c31b00161c547a888c114ea30941bb82b100421d7c02386270302272c11382f7062637b4231403980422bd4158800900f624b2004c021001600e400b899513061eec004852700be180c03b403980160c6c01089cb137225f4113830f05ee017c301852b10aa00e40ff86750bbe073c3628448808f0c6c2f6804680f700844a28043011d01960ec8412805b13ec3dd8415034a0604293818b11e200b2010c00b00ca1ccc38a802106362ff417d806580ca01ec16f807b0636008400587150372046c4d483b10016008418d89cb137e25f400782270a0a12ac5a984830862166c58281db075616a4208890480f70c6c010800b0e2a06e4353832f0c723d4421288c11192231c5858881109e3cbc1ae8ce9070a093c1ba875f04710196032807b014226e405489828143025c05080a9802e0b7a050c00b00420c6c4e589bf0a0a1c3c254892d001e18cc14a8b53031a11e4345847b0b360dc456e84410df606541ae81d51c8e09ac4428999033e15c4741407b80ca0b7c03d821f137101ee16f809700f6005c49685c703be1174010800b0d4e0cbc38a82270c2212bc02f8aff03fe1cbc1d089131b7622fa03dc31b037201ec010409785ea25f2032c06500420c6c31c809713fe260c0dc80e50599025e032802100160c6c31c81b901ca025c05480a1017e026c3c18a38817f26544c48157131502a618d80210c72002c0dc80e50d4e0cbc38a852b18f61b5c45f88c1118e11245ff8abd1616213c33f8b830b2a0e1437284850d1e2c22050c1b901ca030a04bc31b004218e40dc80e5012e24a42d4842c812f0c6c01086a7065e06e431c800b0e2a1cbc4608b0b06ba0dc479788bf17fe03940db87cd106e0e945a280030a6d01964dc831b004218e400581b901ca272c353832f0e2a171c4be85a903be01944df870f16d624b436b88bf095a003c0b18abd0a260d9c34540658042002c353832f0e2a0c6c31c872f0dae22fc4608b0b0b2a15bc2aa840f13810136132869480430084026831b0016019404b875716ba0ac44968929144a247418c409780ca008416f4065809a008403282b11352002c18d8b5d05f202a2032c021062a04bc15840218016013438a831b05f200843998b5d09d6233c15885b10142176c03a8261026a0984088821f095a019203ac21d11b622042758ab080cb0a44065805f1ae200c41e64021809a0c6c0dc800b0e2a0ac4010892d1252251408b809b000a1eec2ef80e50dda1cac39786270ef224ec26a852b13a100860058075012e01d400b831b0372002c38a807500ca1cbc4608b0b15d60dc407286450ae20d1c464888111962aa445f875f132a10540828f6f0e7e16cc7418021017a031405f844102221fb43878df508fd0196005831b0bbe17b4004821f00ca265203ac00b063606e438a822712fa03b403a8483023a1cbc03c89b91182180c02f8a7516162d9457589bf06e22b92076c31b0bbe01d2054c97d044e1114054404d80161c54026831b05f62d0446b8abb1ea22d7415880ed022604d64948127958224ca089c18101db002c38a831b05f62d0446b8abb1ea22d74496897d015301944dc404d81520134158800b125a00244a240a986360134158892d0152275a05cc327016f059401b40a983720394313894506221eec2478c0d02260012026c2b1009a00740c089ca809b0134158800b00ea025e00b8009132901d600585cf12fa089c0ef85a909062a2c665899900ca0eac47f8525063a060a032c5a90b9e184402f812703e6238c07688a0809b0ac40c0800b063606e44e5801d05ee01344df870f0a26035439289c112fa0394313811d0ef20d244dc404d8016007417b831b0bbe15c40dc871501ca1cbc31388bf118223245858881165e2ddc1b889b90c06017c054841f044e110c6bc8e8309aa2664185877e806b153c2c385430d19009e2f08034804714f422f830116ce0a8c48e88a702c2084426680b70269002e04b80230016013418d802709d6019417e828501720ac42f080750e720414196830106bd01d617e848d09d6233c03a893280cb025c011800b009a0c6c27582fd01720194158407580ea051a05cc48d034d019617e848d09d6178405c81050e72233c03280758bbe362a032c147043d009e04b87570046002c18d802700ca1784158818112721234142807512561ce45578bfc80eb0cb41838175030a0512013c31b012e008c005804d004e01942f080750561009e005831b0bb6177c013832e80cb0c1c142806482930ccc42641418b8e35c204bc00b02820524011800b05a6025a0a4c0230016170405d8526828f067429481f0827b12845ac8f3702f22a5c2778a988197017c2e380ca8187171c54c827f02dd) (ReplayFast.packedGroup 6 0x30e2d78000818315f400040b98cba0002056c5ff000102a632c800081371c340004085870e000203fc38b000101de300800080cb04fc00040438e22000201fc0010e2217aa01cc0010b520b5426e402d8b6a06742f0802702060c62010c0010f7a0a1452085fa801718f417f8bba80131624000c0390086000408889be8003010c01f800b06360084016807700fe177c000875700ca2664113811d0146272457a8008800300fc005800113962c5c27580aa80ff01dc021802d007e002c38a80210b5201fc0328999044e1cfc0ef80c9090614ac4dc83ab11fe1cbc22488c90cea22041c98e55139101fe2d4800b0e2a000401f80210636272c58b873309d6233c06489b880ef00b400b8042805b00b44be40658e1e00fc0108077001500b6021803f00161c5418d8021050a026c4ca870f005a0cbc158872f117e23043f58b0b00ca2e5c6d181cf074209dc0d78651010a2baa032c00b0e2a00fc010802d065e1cbc4648881108a0b4c387828500fe260c72a898b089e128409e80d7019e194445d80650426012c74f8dbf04b5026e01f800b0e2a0004010831b0e6613ac17e8f8d119e177c03f821e810b033c22983711ac6095477e407f895a02a406580cf0ca1010e4948043125901de36086a302bd010e18d8001007e00840058077128a00ac04d8005020a010c3958085056101de01f800b0e2a000418d873309d60bf47c688cf0bbe049c1974001807200044df803f0042002c05680b9001600044e5873300fe00fc18d802100ee03940d7892d044e14ac08e81b1137208b44e44077800200fc00589cb0e6601fc01c89bf004216a40ef80c101aa089c06484830a5626e41d588ff089219d4435839303da15bc378807713910306000892c817300044e5831b0c6a2724313800b0e6600fc34d807f004202e42ef892d044e14ac08e8449137219d442a40b98042000414485a903be173c496836d03f2255c0df88b8815b0c4c289870f12060bdc351407f92fa0006000807f002e24ba03fc97f000101ae0ba82c8800300841838039007e002c060855900021d5c0c08939000a045c289870f00861cac1ed8781128624ec1de80a3076e3b9a000c5590016030438d831b0ae200841838039007e060447589450e66177c14281330aa21a9c05c8aaf0e5e02ac45f88cb1182135426c84e710462af47418aa9150201ac6728a430a1620bc3b483d9011a202c52c81751a42022c000807f089a321405e80c280030004056820a8187076c01f80210016120c08e8d4b197a24cc33a8153024208d413640b9860e02e449540c18ab216a40608017000903062ac8021060e00fc00581330aa20d5c0d6408981b2034445e4077863618d401f800b0e6610943fe84d508fe0dc477d8e45111901be28881691dcd00e601f845d00ee00e40058715063600fc2f4872f1192220403784e50112230453a8d2f01822c2c45f8abd0fd61a5c0638b651e12119462286e50a5e030c3af8da903961e3467681b3020a247413040c3863617a4037803f00161c5439788bf157a13944648881118229d40638c450a5e11ac1b884650dca3c245b28c250d2e022469780c116161fac3af8da903961e340d989290a6e260a037c9d700161c5418d803f0bd21cbc4608b0b14ea22fc5ff807700421d7c061892d1396089c0378c1d1372038c0628999014616a406440c586261d2c50681008187275c01f8077001606044a2809b000a00ac39580bf92560216051893a80ef002c399845d007e0c6c03b8715105500fe042803f05dd02160c4803f817e021401f8124817f030c278800b017e021438a831b0042031415887af1252093417582c312661ebc12684ff02fa08ec09040c589e2002c38a831b0bd218d407c40c385be02fe4d4808481530a140a04085925a00fc4df800b010a0c54399808f89e2089c06382fd062d0216496803f137e0c6c010897d044e031c63d88cb11822aa453a8c1f1372017c5a98085034619c40d781c50b6622e44cc80e916f101ae38a831f0d0614e201fc03f00d626a402f84a9004225f40078def16a637940d1867109e500fe01f806b011e0c6c054800b0e661d5c38a89b912fa000c2188b530b522ff47238e4a815325f400589cb0a0a008425580a908321c3c4dc831b0006003c2188b5308f62cdc2d481df00fa02140ca89dd1b4a07b2054c70f00422dec2288334811f26a4035c2df00161c5401f831b0e660084494892d047e24ac1788bfc807f01ac01f897c80d702a4255802105620a24047860300be08b46f7806b1415023e054803f0562023c18d800309060eac25e89b9001e2d4c12481db017e173c2fa8468817f002c18d8985119221144608a81161622fc3f58bff0bda23f44da84ab0e2a1ccc1d1810d0b720d4c3408225176a0dc423e829d069502a6496803f93520ac43d780210512002c0478733063600fc25480b3041a19d429185f30bbe112201fc00b0e2a0ac43d7831b004224bc49985ed12520b8c512892b05d60a6c0548571017e24ec4c283a3021a22fc46088230fd62af47418b0b04a229e43fb844b1cda1e2479a803e817f00840548045144a1274227872b158e124407b83510e56113c24e89b1109a01f42b288bd141e1bd44c340a9944a0a242e781ad01e208ec10c408f85620c54097801d128901ee23b8dd5063a34fa03bc0770072))) (q (q (ReplayFast.packedGroup 6 0x262c0e0805b07620ac40df8715009e011c0808cd880b71c5439781b7004222fa027c1c112fe00b44c480150976008442b8b650301008602f83b10a56110c158871517fe2d141d080211a06138443f8597031610fa023c52b088604e404d8781037213541b88422807300b44c48015056208c404d87150ba205ec10f85ef16c6109446580f7155206bc0b7845703fa0a6415583f5057a031c0c0403597fe1c542958b451a063674010c5b7074a19e441c401392fa00b40098081004200d43138929132a05ec01c82b101f2087a01cc0d7020a336201ac1bf132a004c01682fb1312138c3f988d717521564063815515de06bc1b880c2802700840168035002626244ca89290072016c4ca82f112f500e618081c7007100d606a810319b1004e4948021002600d401681bf047a0a1411680d903f200bc1f08242806b174425383a9006a1bcc023401380420c040098039805a08f414280390459004e18080350dde02c411e8285045a0674120808506d208540094021805a0f7c1f58929009e00841e480810ba201c2010c0211251013e494802d01de013c040c989132a0bec02dcacd1315013e1f587150ba2115402d804f132a087c4bd88cd132601c61268a98809f0fac22a805b07be1c5401680810eaa26540df81730dea01c416284c9060604842ad8819009e0e6a038c733037e1d5422a85d107d602040bc8a9702260044098820100e2134c17f8acf05d2148c11b88d082431d541f583df005a02040b980c30dea156a089c1bf03a629ac0ad40ef92520f7c06cc1c7005a036202dc081094e171c38983a9035a17dc13480ef0d2a016c73c808a81b306fc142822d03a60e6a067c2eb060e2b3c4a2404d824200e60178246806b08f40dd402d81b225f40268035005a17042da81390072010c0408193037e0a341d581b3075e0eb4134818b0bb2037404587930a8e1a3201ac04d007200b42e085b50272010c0df828d0366062c06e803504fa1e4a026c0391352013438a802d002a00e40c982b102ae040408981bf002a04e402180810ba219b406782ad01e204aa0abc015056206fc01c81930e2a010c04081bb036a069c56280cf0227262c4c18e5716c5033e01c80cf09421744089412b920e076434a825f03f1044e1f881790e0501360168139060a1e5c0de80150072064c14683ab025604043b8818b0656055c04081bf0226077401681390a6a279c0f8804d05c104ae04081bf02260c1409c8039008606d43c081a709fa0da40b0818b055604aa0dec039010212842e8844f03d6058c0de420d8a260c4c10841dd846200b20dec039010212842e88917008d00b606c802d12f901d60ee81bc805b00b44d48038805b25f44ca820d00ea096401c802d03010966246803903260ac412c8d0b11ae2aec5b1821e84b3060401c420d841a25f20f5c04308a2140c0f5816307cd0836010803881b3036401c4075807201d406cc251032600e64948043007100fe06480d9007d00e601c892c829b170410b40f7837e020407b40ad815a0ac203ac97d132a01d4494808100860ac40df819304d6260c4d480f98bde123407c84eb030101d649489a9029a05bc04085cf022603c4021820d05f609640c08acf09d6236c44080750a360fac261826f1562262a137c4a10ba203ac5ad407580860a8403a898a829b183454c40f78376053407b4201860614d20f5c755040100060f5800084db0b9c000426b8b4e0002131ca8f000105ee0bd800084b728f40004259870600020a5c14b00010816102800084af0ce40004255872a000200fc42700010026004801e84a32d84000400d801a00020a6c14d0001093e39e8000849b162c000419383260002125c4470001092635e8000848b1a7c000423f8a76000211ec7bd000108ee16a8000846b2d5400041c7838e00020e1c1c3000108ce1868000846319540004217842e0002117c0090fcd08b61598000844b12d400042218db2000210cc6070001084e14f80008123024400042118ece0002107c7c1000108362ce8000814b0294000420b90520002104c7370001025604a8000840315fc0004119823200020f0c1e1000107fe200800083fb16ec00041f580120d820f4c1e9000104e609c800083e7163400041f193c600020f7c2d1000107b6236800083c723ec00041d78c8e00020e9ce11000107463738000839f095c00041cb97b600020e4c4670001071659a8000838311cc00041bf8b9200020dec8ed000106ee3cc80008103020400041b98d4a00020dac605000106ce28680008363120400041ad8bf200020d4c9cf0001069e6e78000834b3004000419f8ce600020cec4890001065e3a98000831b132c00041879c5e00020c1c669000105d6333800082e735fc00041719e7e00020b7cecd000105b6617800082d706a400041659a8e00020b1cbd500010586756800082bf1b1c000415b90be00020abcd890001054e6838000828f399c0004145993200020a0cb2d000104fe70b8000827b1c9c00041359c260002097cd6f0001049e0048b8c824b21c400041218bae000208dc9ed0001045e4db800082272fb40004111880e0002082c64d0001040e1d380008203194c00040f78b560002078c1c1000103b60e4800081cb17f400040d78cb6000206ac38900010346332800081970e4400040c9872e0002062c5ad0001) (ReplayFast.packedGroup 6 0x4c49480390d4e154434c88c11502033c03781328073004c0188027007224cc2f38945007b138c17d80aa807300c4014c45d004e0ac40568291047a060c01c811103f200a4180806100da0e6a01cc02705620a4401c40318062005c01e8031002601ec002c11d000a24ea03dc027126501d6013821e8083010c020403d8062005c03a803d127101d600980270062005c38d86a70cf6178c34c8551117e230446488c70fd62af454088451102213c78d822b00de01d449985a5084a2e841388273007618f431f862d194a13d445b4075819e04ca037c21d033500f600980270062005c38d8045056202b414884b7035200f449985e7023a1cbc45f88c1157a2a044a2893b043a0bec03d87f3117a135401f403d8026010c11e8183022202e412780c900c2012477c4031806200f44c440678026009c15880ad0f7602a412d82910daa0ffc04f403d80261c6c013803d0cf6178c037898312fe23d439784251192231c440884f00cd01be00981390466083416983db050a08f40ff8145048201cc2bd8094807b004c09c8027056202b43dd80a90079019e5d0805d8d6226b431f862d04e608e201ec291099e027c0064039847a0ac40568038806324a42ac899500261c6c013821d11ae087c55d8846805b0e8c117402b8062037a013c027135200aa013c02b002e00ac0098027007a00b40c085c100ee0a3404680c70d32232c460897b155229d42d98b65035e262c0498d70807b004c0c081c7005a19ec2f18717004e026c03b808d0d3222fc46087eb14ea0be45b280c7076a2bbc0e884a706e216e41d0805e805b264c00980e5004e02a4522402b804e019c013806900560174016893b101224e2016c05d1252004c0138311005a1c6c4a1867b0bc61a6445f88c717fe2af44278365045602dc49d852b01460f9401e8bc31a96021c129815906461cec309881d104d01764948027000b1cac002402d804e1eec0e2402b802601fc0138077005a0ac402e8929005602fa02ec23500ee01fc0af849f09fa143c3e7805c805b04e404d87bb0152133c0d3827b012d009e0138945004e00b202fc0771895009e01389a880ab09a4024402d804e00b4027c0fd125100b603782fd00261ccc0278499009e1ccc013806f00be250c016843501ca0bfc3f988d1157a015404184fe80ab004c3d7871b00aa148c0be8a151a861b4a02fc0271286039402f83c712522c444d8405f8026009c251807900de00b44948a25137a02cc18c835102fa26c4690826504d20a8c65e82d705d1013e027806f00af13c449c404f8026009c02b807900de013c254807f00ee15a41e5404f8952010c10981b10e0a114c0274057804e12a412b81f300de113c0a5805f02be1354122804300ae0ac202fc4a9089e052c0f9862301f6063c2a781910f9e0374101405780261ccc17e87f311a22af4663831d1dce24a40608477009f075c06d4027804e141c0274027809e005c0278193002601bc275802711de013c03b81c705fe262c4c480c718a600d45e686e305620af414881af1ae1009e0278507009e004c38b806f09d601dc02f81c705fe015c2a78027006a0ac2013c013002e009c14885e106320b740f340578026071c17f805f00ee005c27584a70e661fcc46b88db17522204046849905620a440e98b6914c203ac08a80bd0aba041c577404f928a004c03784eb009e01e402b8939096624a449d82fd169e2b3403a8c530a7a05242f18739056224ac1488ef31c8e04d405040578026078403f806f09d6013c03c88ef1252021417f803505620a444de8135127622f415380570a7a03fc634405785fe1aaa01ac0130bc600d2027c9450026015c494806f09d601dc38b893905fa2d3c42c85e305620a440d48135117a0a9c23b8a0f0666398c0d7804e80af24a40378013093e09140af807f00ee02d406d812f00ae04d40c38409040e0a4421f40b5808611dc28b8331066626842a6402d81ca00b2037c189030201ba046c193131101be4a2801300de031449480b509c60bec03b892b05360aec39c88d111ae236c24c8823157a2ea444082b1193a0a440d48135117a0a9c06a8013054e1ce4475871719ca2b34686893b141e11dc046831d023d035607f8036818b24a405bc077050a08f40fc81db006d02d6494809d864e0c0c05b406f80de24e204bc6f901131bfc38380c11a0901c6021847f0df6010c23f89690e0a1c042288b270442081406a8d0480df24a44a2808503c201dc03f82fb011201c403787330e72048c495406f8026010c26a806f0932072c158408583c201dc142823d026a07e40a08e6306de076c37c8c6880e3078403f804303da11fc0768b26809f0bf40aa4013802601c4027408186e2059203ac8c310b101c6128805f03c5016e37a82a703860312027c92d009e004c2d4820f0392077c0df8a59027a0272027c92d0476004a026c139013603444e140478c12085a009c013012d00e605c804c805b1ebc21a852901721b52009c97d1252004c01640358c7a03ca016ca990b6a17c403a40198c7a0062010c6f503ad004e009897c802b07a406940138026005438a802d12520ac44c4897f0072262c010821f016a2d8c26b88bf1192220401a4021802600b44948039131625fc4c480150382011c182831112f62d9442b84c10041011e0098015005a24a44c4897f0072)) (q (ReplayFast.packedGroup 6 0x82417b877b02a2037c0158033015a030a00dc00500622c5c12e400f800a00c4011800f003227240568119117200940ed8b52801f00140068001002600c44e58019017a272438b80ad0046003c00181190c52120c06688b910b201e4015803303a6050c09f86c90185006600289c9003608244be8005000200c405480ad0232007c45c801903a6095437c810a803f0014054819d04c622e4078816c8037001401189c90036001401880ad023222e40e9828116a5006e00680050062000400d86291396008c4e480ad000604642418acd117214f402981d314c60a4c1a28de510c612c43838020803700144e48023001f00c40568289030604640cc8368801b0794000c031000a00340148031000a00042558505094a05c445c80f1034a010c14a859b001e0582006c031000a00a4009800500620004255804302ee272c01b89b5003625f45a9807d003e1a64006834301fe06540b18e0a803f004c0028031000212ac4be8b53006e010c0bb89cb0bce272405681190502074c45c8e0b154603fc26a80aa803700c40008043052a12ac39486fd06961c24229817102c20da4078800f83aa2d4a000c0310026001400085e30e2e007c021845d136a00dc4e5842502722d8c45f88c9118e2ffc3f588451102213c016803904c225f41d18acb082e009c007853d190211c41b8801b03ea03c40768bef07de2c9c70580890e1500b600985e30e2e08f4013c0310026001401b8425003e272c22e897d044e003c1d18acb082e32042388371003607d45f781651111000600280310026009c4e4801f006e272c10482f7039e02b42f38001024e008c28782cf000619d40704027800a2724002801f13960bdc013802e803f007c01880050053003c4be401f8062004c00f85e30e2e010c34c88c111922a04422802905f6342c01a862b035636d426a8725000a11744da803713821f2c418802c805300a400f402d8026109401640298eae00dc0148005002600dc212823d136a1a64464884511822a042f1875708ba00ec31581ab1b6a1f2c1308831005900ee009800505d6392c01d89c11c76105c094837100e214440b4819f1926030408b403b80620014021844f09423e7423e81630e4214440cb8c930162014200fc0050062272400f897d02323b2201bc0050062004c0e789b8803f00c40028013006e0ac419480ad039e26e42f3872f117e2304540801f18c22664130816712f9007e00980050062073c4dc85e7007627044be853d0232059c4cc8c5114861354313801f03de01045388108807700140188483044d00de00282b10eae1a6c002801300621ccc38d8043039e009c4dc82fb0bce02ac7c684d50e4a2704295810d12f900c6002892c803f00140218153086e030a000c005139204e467d80a9024a09ec4be8cfd0a7a000430f812d02ca03d400f81a1043500be00280b90272008c092827b0a7a33f400080c104da016c08d400b80261a9c05680b903060a240c686cd07fa0124005807d03f60f1421e402780261a9c0568043017206340c1823d051205d4065824f0d9a10f403e8048804700144be401780260fac160400b80aa004a002c00513520014005804e801b004c45f88030019002e00289a90016005c4948013004e185c499400b800a26a4005400d80261ccc33d8717117e230455e8a810a7233ac26f862b1c460032005c93b00460014013802f03120b7c00987170016235c55d8b63126500be0178005008e008c01889450e66004c17e8057093100c60178005008e008c4a28013000a009c02282fd00261ccc227849d0086178c33d84490932148c26a84931076261c05780da805f00140c44023800a26a400bc2b1000a24a4013823e801b057450f4005805e005c0028069002600bc00686a7000a005c34c88c1150200c40cd8d0b0046318449540318026003401780170d32232444080050e2e02740188037128a233449540378026109400b853d0666009c022823d030a00dc2ae8d9d01fe076c0d184d50a461c240358061092200fc25c4031805e005c03d402f80260014017814d0b82003438b803d03020a3403a8b63157625ec2bb80bb0026009c38b8b63119221141b18881118229d445f8bff0062262c5b283a300ba00ec640822880bb004c4648881108a10942f1803113160e8c01d822e807b0014034802e807723244408a5e8063170409c854f039a1a32017c00d125201d40c0802980261c5c5b188c91102109443b819a801b00a400b8067001900a6006800500d1003600680171326001400680130bc2009c05682910f2218c454c400d802600140138029125200bc4a189330bce251400982f90bc21c5c2758f8d0e5e03cc39888c90c4e018c440800d0a4637fa017c929004e02b425b8036805300a44a180051272178405c8027015a08f40c68065043210f200cc09b02e6100c0d340058026006438d802f0cf6178c34c88bf1192231c3f588451102213c78d8005006201d401cc0130cf610945d0803b00b900c604884d500ea004c34c8be3119100be00c802f000b0064013892900260014499402f802e019a00cc013005e1a644608a81003201bc0c0402f803200c40178017132a004c013803d0bce087a017c0310032005c22e8013004e0ac40568291047a060c05c81f9005e0e0200cc013006200e434c88c1150201b400c894480db) (q (ReplayFast.packedGroup 4 0x2e0188077028e0922004c013000a003411e8007046604e404d80030d32230453a826116ca0c4c3c084d501a60204231400780620014009800d0006272c4da8717000e006c004826112fa14f434c8249117e23044dc8bff15020e8c78c862b026d00260028031001a001c4e58733011e0972003c0051396001c0028013001a000c271869911822a04628899914ea22fc4da85e304c225f45d68167056e0022003c00d002600c4002800313961a6455d8e0f044d000e0188005000e006404d8139139202a417b877b0412003c00880ad004603a4153800300160a0c09d40038062001400680230006006404d8139139202a400e82f70ef60824404814e8017001404d813901521dec18580d30182187c0fb86cd0502086a003c0050032026c4e482f7001e004400386c10272026c1a780a9003a02b40c1823d051206341278b4d0d9a0264005863100e6088a00cc013000a00c400780a71392007c00d802301d20a9c001848300f2043c0a189b90032008407f8b5280430014009800d0746272c4da8717021a1cbc29988bf11822ffc5408caf01ce13b200fc00d000a00c44e5800f1392008c07482a7000600643148acd0a7a0a0c07f82cb13320d1439c808b011e05fa00cc031044a044402c8a1c801f000400289c90032003c04d81390152) (ReplayFast.packedGroup 3 0x680050002000c3538007013604e4004800b04c225f4241800f018e004456f853d0496013400b813b01120a8c385845b04cd004600980050062003424180790c2e1a644dc88c1095e29d45e7805e801f0974018400b8002004c0068031000a001c00185e30d4e1c5c34c88bf118223245ff8a75108a09844be848316ca01e4005853d001e26e425883a3084a32bc1dd80e300962cac0668114801f00c40b5800f033a04fc05280d1087d003e00280311c160422005c013000a1a9c35180a31736001400a820a8013004c0028031000e04e404d8003046608f4004826112fa002c4dc861715be1de4367812d16a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477108 : (runProg 6 (evenMask 217) (s2477108,get4 s2477108 0) p2477108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h80 h84 h90
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477108 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4113,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1934 101),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z327 71),Z3762,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),Z2169,Z2817⟩,⟨⟨(R u80 Z573 80),Z3913,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1528,Z2365,(R u121 Z2940 121)⟩,⟨⟨(R u80 Z796 80),(R Z4037 u27 27),(R u80 Z796 80),(R u80 Z796 80)⟩,Z1735,(R u121 Z2525 121),Z3209⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u69 69),Z4131,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2022,(R u101 Z2742 101)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3816,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u57 Z1254 57),Z2253,Z2855⟩,⟨⟨Z626,Z3937,Z626,Z626⟩,Z1569,Z2381,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z843 65),Z4054,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,Z2586,Z3258⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,Z4149,Z1124,Z1124⟩,Z2064,Z2770⟩,⟨⟨Z447,Z3859,Z447,Z447⟩,Z1381,Z2299,Z2894⟩,⟨⟨Z677,(R Z3955 u12 12),Z677,Z677⟩,Z1595,Z2418,(R u57 Z3123 57)⟩,⟨⟨(R u84 Z894 84),(R Z4071 u32 32),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1851,Z2623,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z189,Z3715,Z189,Z189⟩,(R u71 Z1167 71),Z2135,Z2794⟩,⟨⟨(R Z492 u90 90),Z3881,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1495,Z2340,(R u57 Z2924 57)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z3979,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2463,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z954,Z4092,Z954,Z954⟩,(R u101 Z1892 101),Z2650,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z4117,Z1034,Z1034⟩,(R u101 Z1939 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z332 71),Z3778,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1221 84),(R Z2194 u44 44),Z2832⟩,⟨⟨(R u80 Z579 80),Z3920,(R u80 Z579 80),(R u80 Z579 80)⟩,Z1535,Z2369,(R u121 Z2944 121)⟩,⟨⟨(R u80 Z800 80),(R Z4041 u27 27),(R u80 Z800 80),(R u80 Z800 80)⟩,Z1751,Z2541,Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z4135,Z1091,Z1091⟩,Z2031,Z2754⟩,⟨⟨(R u1 Z389 1),Z3824,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1279 121),Z2260,Z2862⟩,⟨⟨Z635,(R (R Z3943 u12 12) u27 27),Z635,Z635⟩,Z1581,Z2386,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z853 65),Z4058,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1799,Z2590,Z3262⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z4154,Z1129,Z1129⟩,(R u57 Z2076 57),Z2776⟩,⟨⟨(R u26 Z460 26),Z3863,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1389 u92 92),(R u101 Z2311 101),Z2901⟩,⟨⟨(R u80 Z682 80),(R Z3963 u27 27),(R u80 Z682 80),(R u80 Z682 80)⟩,Z1603,Z2427,(R u121 Z3137 121)⟩,⟨⟨(R u84 Z906 84),(R Z4075 u32 32),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1864,Z2637,Z3317⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3721,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),(R Z2142 u58 58),Z2798⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,Z1499,Z2344,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z745 71),Z4004,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u80 Z2476 80),Z3192⟩,⟨⟨(R u84 Z997 84),Z4100,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1899 101),(R u60 Z2658 60),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z4121,Z1054,Z1054⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z341 7),Z3784,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),Z2217,Z2837⟩,⟨⟨Z587,Z3925,Z587,Z587⟩,Z1542,Z2373,(R u121 Z2980 121)⟩,⟨⟨(R u80 Z804 80),(R Z4045 u27 27),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1755,Z2560,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z4140,Z1102,Z1102⟩,Z2051,Z2760⟩,⟨⟨(R u65 Z418 65),Z3828,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 (R u26 Z1290 26) 28),(R Z2270 u124 124),(R Z2884 u64 64)⟩,⟨⟨Z644,(R Z3947 u12 12),Z644,Z644⟩,Z1585,Z2394,Z3105⟩,⟨⟨(R u26 Z869 26),Z4063,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1818,Z2594,Z3294⟩⟩,⟨⟨⟨Z180,Z3670,Z180,Z180⟩,⟨(R u7 Z1145 7),Z4161,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2096 121),Z2783⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,Z1393,(R u101 Z2322 101),Z2909⟩,⟨⟨Z697,Z3968,Z697,Z697⟩,(R u80 Z1635 80),Z2435,(R u121 Z3144 121)⟩,⟨⟨Z930,Z4080,Z930,Z930⟩,Z1868,Z2642,Z3322⟩⟩,⟨⟨⟨Z293,Z3742,Z293,Z293⟩,Z1186,Z2150,Z2803⟩,⟨⟨Z529,Z3901,Z529,Z529⟩,(R u26 Z1507 26),Z2348,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z751 71),Z4009,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1712,(R u57 Z2490 57),Z3198⟩,⟨⟨(R u84 Z1008 84),Z4104,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 Z1906 37),Z2674,Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1064,Z4125,Z1064,Z1064⟩,(R u101 (R u71 Z1997 71) 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z3792,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1235,Z2221,Z2845⟩,⟨⟨Z602,Z3930,Z602,Z602⟩,(R Z1551 u90 90),Z2377,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z817 1),(R Z4050 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1759,(R Z2567 u58 58),Z3251⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z1111,Z4145,Z1111,Z1111⟩,Z2056,Z2766⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u28 (R u26 Z1302 26) 28),(R Z2275 u124 124),Z2888⟩,⟨⟨(R Z651 u69 69),(R Z3951 u12 12),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,Z2409,(R u57 Z3112 57)⟩,⟨⟨(R u26 Z882 26),(R Z4067 u32 32),(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z1842 u44 44),Z2615,Z3304⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3708,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1151,(R u121 Z2109 121),Z2790⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,Z1472,Z2332,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z722 7),Z3974,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1647,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u84 Z947 84),Z4087,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2646,Z3331⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3757,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1209 84),Z2165,Z2808⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,(R u26 Z1517 26),Z2358,(R u121 Z2936 121)⟩,⟨⟨(R u80 Z790 80),Z4016,(R u80 Z790 80),(R u80 Z790 80)⟩,Z1728,(R u57 Z2503 57),Z3205⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z4108,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 Z1912 37),(R u84 Z2680 84),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1023,Z4114,Z1023,Z1023⟩,(R u101 Z1936 101),(R u84 Z2692 84)⟩,⟨⟨(R u71 Z328 71),Z3763,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1217,Z2170,Z2824⟩,⟨⟨Z574,Z3914,Z574,Z574⟩,Z1529,Z2366,(R u121 Z2941 121)⟩,⟨⟨(R u80 Z797 80),(R Z4038 u27 27),(R u80 Z797 80),(R u80 Z797 80)⟩,Z1737,(R u121 Z2529 121),Z3210⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u69 69),Z4132,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2025,(R u101 Z2745 101)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3820,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u121 Z1274 121),Z2254,Z2856⟩,⟨⟨Z628,Z3938,Z628,Z628⟩,(R (R Z1574 u27 27) u32 32),Z2382,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z845 65),Z4055,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1773,Z2587,Z3259⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,Z4151,Z1125,Z1125⟩,(R u57 Z2067 57),Z2771⟩,⟨⟨(R u26 Z450 26),Z3860,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1384,(R u101 Z2304 101),Z2895⟩,⟨⟨(R Z678 u16 16),(R Z3956 u12 12),(R Z678 u16 16),(R Z678 u16 16)⟩,Z1597,Z2420,(R u57 Z3124 57)⟩,⟨⟨Z897,(R Z4072 u32 32),Z897,Z897⟩,Z1852,Z2624,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z247,Z3716,Z247,Z247⟩,(R u71 Z1169 71),(R (R Z2138 u44 44) u58 58),Z2795⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,Z1496,Z2341,(R u57 Z2925 57)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4000 u27 27),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2464,Z3186⟩,⟨⟨Z958,Z4093,Z958,Z958⟩,(R u101 Z1895 101),(R u60 Z2652 60),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u5 5),Z4118,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1940 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3780,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,(R Z2195 u44 44),Z2833⟩,⟨⟨Z581,Z3922,Z581,Z581⟩,Z1536,Z2370,(R u121 Z2945 121)⟩,⟨⟨(R u80 Z801 80),(R Z4042 u27 27),(R u80 Z801 80),(R u80 Z801 80)⟩,Z1752,Z2544,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z4136,Z1095,Z1095⟩,Z2033,Z2755⟩,⟨⟨(R u1 Z398 1),Z3825,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),Z2262,Z2865⟩,⟨⟨Z637,(R Z3944 u12 12),Z637,Z637⟩,Z1582,Z2388,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z856 65),Z4059,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,Z2591,Z3263⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u7 Z1135 7),Z4157,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2080 57),Z2777⟩,⟨⟨(R Z462 u12 12),Z3864,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1390 u92 92),(R u101 Z2313 101),Z2906⟩,⟨⟨(R u80 Z690 80),Z3964,(R u80 Z690 80),(R u80 Z690 80)⟩,Z1604,Z2430,(R u121 Z3138 121)⟩,⟨⟨Z909,(R Z4077 u32 32),Z909,Z909⟩,Z1865,Z2639,Z3318⟩⟩,⟨⟨⟨Z287,Z3722,Z287,Z287⟩,(R u71 Z1175 71),(R (R Z2143 u44 44) u58 58),Z2799⟩,⟨⟨Z523,(R Z3895 u12 12),Z523,Z523⟩,Z1500,Z2345,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z746 71),Z4005,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u80 Z2477 80),Z3193⟩,⟨⟨(R u84 Z999 84),Z4101,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1901 101),Z2659,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z4122,Z1056,Z1056⟩,(R u37 (R u7 Z1973 7) 37),Z2722⟩,⟨⟨(R u7 Z344 7),Z3786,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1227 84),Z2218,Z2839⟩,⟨⟨(R u80 Z590 80),Z3926,(R u80 Z590 80),(R u80 Z590 80)⟩,Z1546,Z2374,Z2999⟩,⟨⟨(R u80 Z806 80),(R Z4046 u27 27),(R u80 Z806 80),(R u80 Z806 80)⟩,Z1756,(R Z2562 u58 58),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,Z4141,Z1106,Z1106⟩,Z2053,Z2762⟩,⟨⟨(R u65 Z421 65),Z3829,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u28 (R u26 Z1291 26) 28),(R Z2272 u124 124),(R Z2885 u64 64)⟩,⟨⟨(R Z646 u69 69),(R Z3948 u12 12),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1586,Z2401,(R u57 Z3106 57)⟩,⟨⟨Z871,Z4064,Z871,Z871⟩,Z1819,Z2595,Z3298⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3696,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1146 7),Z4163,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2100 121),Z2784⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,Z1447,Z2325,Z2910⟩,⟨⟨Z703,Z3970,Z703,Z703⟩,Z1636,Z2437,(R u121 Z3149 121)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z4083,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1869,Z2643,Z3324⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3752,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1198,Z2154,Z2804⟩,⟨⟨Z531,Z3902,Z531,Z531⟩,Z1508,Z2349,(R u121 Z2933 121)⟩,⟨⟨(R u80 Z785 80),Z4010,(R u80 Z785 80),(R u80 Z785 80)⟩,Z1723,(R u57 Z2493 57),Z3202⟩,⟨⟨(R u84 Z1009 84),Z4105,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 Z1907 37),Z2676,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),Z4128,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2736 101)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3805,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u57 (R u26 Z1242 26) 57),Z2222,Z2847⟩,⟨⟨Z605,Z3931,Z605,Z605⟩,(R Z1552 u90 90),Z2378,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z821 1),Z4051,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1760,Z2573,Z3252⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1120,Z4146,Z1120,Z1120⟩,Z2057,Z2767⟩,⟨⟨Z436,Z3840,Z436,Z436⟩,(R u26 Z1305 26),Z2276,Z2889⟩,⟨⟨Z652,(R Z3952 u12 12),Z652,Z652⟩,Z1591,Z2411,(R u57 Z3116 57)⟩,⟨⟨Z883,(R Z4068 u32 32),Z883,Z883⟩,(R Z1843 u44 44),Z2616,Z3305⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,(R u71 Z1158 71),Z2112,Z2791⟩,⟨⟨(R Z487 u90 90),Z3878,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1481,Z2333,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z723 7),Z3975,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u80 Z1648 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u84 Z948 84),Z4088,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1889 101),Z2647,Z3333⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3758,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,Z2166,Z2811⟩,⟨⟨Z540,Z3908,Z540,Z540⟩,(R u26 Z1518 26),Z2359,(R u121 Z2937 121)⟩,⟨⟨(R u80 Z791 80),(R Z4034 u27 27),(R u80 Z791 80),(R u80 Z791 80)⟩,Z1729,(R u121 Z2516 121),Z3206⟩,⟨⟨(R u84 Z1019 84),Z4109,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1913 37),(R u84 Z2683 84),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z4115,Z1028,Z1028⟩,(R u101 Z1937 101),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z330 71),Z3775,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1219 84),(R Z2191 u44 44),Z2829⟩,⟨⟨Z576,Z3916,Z576,Z576⟩,Z1530,Z2367,(R u121 Z2942 121)⟩,⟨⟨(R u80 Z798 80),(R Z4039 u27 27),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1749,(R u121 Z2532 121),Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z4133,Z1076,Z1076⟩,Z2028,Z2748⟩,⟨⟨(R u71 Z370 71),Z3821,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),Z2256,Z2858⟩,⟨⟨Z629,(R Z3939 u12 12),Z629,Z629⟩,(R (R Z1578 u27 27) u32 32),Z2383,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z847 65),Z4056,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1788,Z2588,Z3260⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3658,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,Z4152,Z1126,Z1126⟩,(R u57 Z2070 57),Z2772⟩,⟨⟨(R u26 Z457 26),Z3861,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1387,(R u101 Z2307 101),Z2896⟩,⟨⟨(R u80 Z679 80),(R Z3958 u12 12),(R u80 Z679 80),(R u80 Z679 80)⟩,Z1598,Z2421,(R u121 Z3132 121)⟩,⟨⟨(R u84 Z902 84),(R Z4073 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1857,Z2632,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z261,Z3718,Z261,Z261⟩,(R u71 Z1171 71),(R (R Z2140 u44 44) u58 58),Z2796⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,Z1497,Z2342,(R u57 Z2926 57)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4001,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u37 (R u1 Z1677 1) 37),(R u80 Z2465 80),Z3187⟩,⟨⟨Z961,Z4094,Z961,Z961⟩,(R u101 Z1896 101),Z2653,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,Z4119,Z1051,Z1051⟩,(R u101 Z1941 101),(R u37 Z2712 37)⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,Z1223,Z2203,Z2834⟩,⟨⟨(R u80 Z583 80),Z3923,(R u80 Z583 80),(R u80 Z583 80)⟩,Z1540,Z2371,(R u121 Z2977 121)⟩,⟨⟨(R u80 Z802 80),(R Z4043 u27 27),(R u80 Z802 80),(R u80 Z802 80)⟩,Z1753,Z2545,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,Z4138,Z1098,Z1098⟩,Z2035,Z2757⟩,⟨⟨(R u1 Z405 1),Z3826,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1282 u90 90),Z2264,(R Z2880 u64 64)⟩,⟨⟨Z638,(R (R Z3945 u12 12) u32 32),Z638,Z638⟩,Z1583,Z2389,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z859,Z4060,Z859,Z859⟩,Z1814,Z2592,Z3292⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3666,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),Z4158,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2086,Z2780⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,(R Z1391 u92 92),(R u101 Z2317 101),Z2907⟩,⟨⟨(R u80 Z693 80),(R Z3965 u32 32),(R u80 Z693 80),(R u80 Z693 80)⟩,Z1605,Z2432,(R u121 Z3142 121)⟩,⟨⟨(R Z915 u90 90),(R Z4078 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1866,Z2640,Z3319⟩⟩,⟨⟨⟨Z289,Z3724,Z289,Z289⟩,Z1177,Z2145,Z2800⟩,⟨⟨Z525,(R Z3896 u12 12),Z525,Z525⟩,(R u26 Z1505 26),Z2346,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z748 71),Z4007,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2482,Z3194⟩,⟨⟨(R u84 Z1000 84),Z4102,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u60 Z2661 60),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z4123,Z1058,Z1058⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z3787,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1228,Z2219,Z2841⟩,⟨⟨(R Z596 u92 92),Z3928,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1547 u90 90),Z2375,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u80 Z808 80),(R Z4048 u27 27),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1757,(R Z2563 u58 58),Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z4142,Z1108,Z1108⟩,Z2054,Z2764⟩,⟨⟨(R u65 Z422 65),Z3830,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 (R u26 Z1299 26) 28),(R Z2273 u124 124),Z2886⟩,⟨⟨(R Z647 u69 69),(R Z3949 u12 12),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1588,Z2404,(R u57 Z3110 57)⟩,⟨⟨(R u26 Z873 26),(R Z4065 u32 32),(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1839 u44 44),Z2600,Z3299⟩⟩,⟨⟨⟨Z182,Z3703,Z182,Z182⟩,⟨(R u7 Z1148 7),Z4164,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2102 121),Z2786⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,Z1469,Z2329,Z2911⟩,⟨⟨(R u7 Z719 7),Z3972,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1641,(R (R Z2456 u44 44) u64 64),(R u121 Z3150 121)⟩,⟨⟨(R u84 Z944 84),Z4084,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1870,Z2644,Z3327⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1203 u20 20) u32 32),Z2161,Z2806⟩,⟨⟨Z532,(R Z3905 u27 27),Z532,Z532⟩,Z1509,Z2354,(R u121 Z2934 121)⟩,⟨⟨(R u80 Z787 80),Z4012,(R u80 Z787 80),(R u80 Z787 80)⟩,Z1724,(R u57 Z2497 57),Z3203⟩,⟨⟨(R u84 Z1012 84),Z4106,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u37 Z1908 37),(R u84 Z2677 84),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u69 69),Z4129,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z3806,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2250,Z2850⟩,⟨⟨Z609,Z3932,Z609,Z609⟩,Z1553,Z2379,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z823 1),Z4052,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1761,Z2577,Z3253⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z4147,Z1121,Z1121⟩,Z2059,Z2768⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,(R (R u26 Z1313 26) u58 58),(R u37 Z2278 37),Z2890⟩,⟨⟨Z657,(R Z3953 u12 12),Z657,Z657⟩,Z1592,Z2414,(R u57 Z3117 57)⟩,⟨⟨(R u26 Z884 26),(R Z4069 u32 32),(R u26 Z884 26),(R u26 Z884 26)⟩,(R Z1844 u44 44),Z2618,Z3306⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3712,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1163 71),Z2117,Z2792⟩,⟨⟨(R Z489 u90 90),Z3879,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1490,Z2335,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z725 7),Z3976,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u80 Z1652 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u84 Z950 84),Z4089,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1890 101),Z2648,Z3337⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3759,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,Z2167,Z2813⟩,⟨⟨Z541,(R Z3909 u32 32),Z541,Z541⟩,(R u26 Z1519 26),Z2361,(R u121 Z2938 121)⟩,⟨⟨(R u80 Z794 80),(R (R Z4035 u27 27) u32 32),(R u80 Z794 80),(R u80 Z794 80)⟩,Z1732,(R u121 Z2519 121),Z3207⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z4110,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 Z1932 101),Z2685,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,(R u101 Z1938 101),Z2700⟩,⟨⟨(R u71 Z331 71),Z3776,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1220 84),(R Z2193 u44 44),Z2830⟩,⟨⟨(R u80 Z577 80),Z3919,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1534,Z2368,(R u121 Z2943 121)⟩,⟨⟨(R u80 Z799 80),(R Z4040 u27 27),(R u80 Z799 80),(R u80 Z799 80)⟩,Z1750,Z2537,Z3226⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,Z4134,Z1089,Z1089⟩,Z2029,Z2753⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,(R u121 Z1277 121),Z2258,Z2859⟩,⟨⟨Z631,(R Z3941 u12 12),Z631,Z631⟩,Z1580,Z2385,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z849 65),Z4057,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1791,Z2589,Z3261⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z4153,Z1128,Z1128⟩,(R u57 Z2074 57),Z2773⟩,⟨⟨(R u26 Z459 26),Z3862,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1388 u92 92),(R u101 Z2310 101),Z2900⟩,⟨⟨(R u80 Z680 80),(R Z3959 u12 12),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1600,Z2424,(R u121 Z3136 121)⟩,⟨⟨(R u84 Z903 84),(R Z4074 u32 32),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1859,Z2636,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z267,Z3719,Z267,Z267⟩,(R u71 Z1172 71),(R (R Z2141 u44 44) u58 58),Z2797⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3885,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1498,Z2343,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z742 71),(R Z4002 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u80 Z2474 80),Z3188⟩,⟨⟨Z969,Z4096,Z969,Z969⟩,(R u101 Z1898 101),(R u60 Z2655 60),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,Z4120,Z1053,Z1053⟩,(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z340 7),Z3783,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),Z2214,Z2836⟩,⟨⟨(R u80 Z585 80),Z3924,(R u80 Z585 80),(R u80 Z585 80)⟩,Z1541,Z2372,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z803 80),(R Z4044 u27 27),(R u80 Z803 80),(R u80 Z803 80)⟩,Z1754,Z2551,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z4139,Z1101,Z1101⟩,Z2049,Z2758⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 (R u26 Z1289 26) 28),Z2267,(R Z2881 u64 64)⟩,⟨⟨Z641,(R Z3946 u12 12),Z641,Z641⟩,Z1584,Z2392,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z864,Z4061,Z864,Z864⟩,Z1817,Z2593,Z3293⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3668,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1139 7),Z4160,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2093 121),Z2781⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,(R Z1392 u92 92),(R u101 Z2320 101),Z2908⟩,⟨⟨(R u80 Z694 80),Z3967,(R u80 Z694 80),(R u80 Z694 80)⟩,Z1634,Z2434,(R u121 Z3143 121)⟩,⟨⟨Z917,Z4079,Z917,Z917⟩,Z1867,Z2641,Z3321⟩⟩,⟨⟨⟨Z290,Z3733,Z290,Z290⟩,Z1182,Z2148,Z2802⟩,⟨⟨Z526,Z3898,Z526,Z526⟩,(R u26 Z1506 26),Z2347,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z749 71),Z4008,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3195⟩,⟨⟨(R u84 Z1002 84),Z4103,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1905,(R u60 Z2664 60),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1062,Z4124,Z1062,Z1062⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2732 101)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3791,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1232,Z2220,Z2843⟩,⟨⟨Z599,Z3929,Z599,Z599⟩,(R Z1549 u90 90),Z2376,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z811,(R Z4049 u27 27),Z811,Z811⟩,Z1758,(R Z2565 u58 58),Z3247⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨Z1109,Z4143,Z1109,Z1109⟩,Z2055,Z2765⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 (R u26 Z1300 26) 28),(R Z2274 u124 124),Z2887⟩,⟨⟨(R Z649 u69 69),(R Z3950 u12 12),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1589,Z2406,(R u57 Z3111 57)⟩,⟨⟨(R u26 Z881 26),(R Z4066 u32 32),(R u26 Z881 26),(R u26 Z881 26)⟩,(R Z1840 u44 44),Z2606,Z3300⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3707,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1149 7),Z4167,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2106 121),Z2788⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,Z1470,Z2330,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z720 7),Z3973,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u80 Z1642 80),(R (R Z2457 u16 16) u44 44),Z3158⟩,⟨⟨(R u84 Z945 84),Z4086,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u37 Z1875 37),Z2645,Z3328⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3756,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1207 u20 20) u32 32),Z2164,Z2807⟩,⟨⟨Z535,(R Z3906 u27 27),Z535,Z535⟩,Z1510,Z2356,(R u121 Z2935 121)⟩,⟨⟨(R u80 Z788 80),Z4013,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1726,(R u57 Z2499 57),Z3204⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z4107,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u37 Z1910 37),Z2679,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u69 69),Z4130,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2011,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3813,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2251,Z2853⟩,⟨⟨(R Z621 u5 5),Z3936,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,Z2380,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z840 65),Z4053,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1763,Z2579,Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,Z4148,Z1123,Z1123⟩,Z2061,Z2769⟩,⟨⟨(R u26 Z446 26),Z3858,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1378,(R u37 Z2290 37),Z2892⟩,⟨⟨(R Z675 u16 16),(R Z3954 u12 12),(R Z675 u16 16),(R Z675 u16 16)⟩,Z1594,Z2415,(R u57 Z3118 57)⟩,⟨⟨(R u84 Z891 84),(R Z4070 u32 32),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1846,Z2619,Z3310⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3713,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1165 71),Z2126,Z2793⟩,⟨⟨(R Z491 u90 90),Z3880,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1494,Z2339,(R u57 Z2923 57)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z3978,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R Z1654 u92 92),Z2462,(R Z3183 u58 58)⟩,⟨⟨(R u84 Z952 84),Z4090,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1891 101),(R u60 Z2649 60),Z3339⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3760,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1213 84),Z2168,Z2815⟩,⟨⟨Z545,(R Z3910 u32 32),Z545,Z545⟩,Z1520,Z2362,(R u121 Z2939 121)⟩,⟨⟨(R u80 Z795 80),(R Z4036 u27 27),(R u80 Z795 80),(R u80 Z795 80)⟩,Z1734,(R u121 Z2523 121),Z3208⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z4112,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1933 101),(R u84 Z2686 84),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477108 ok2477108)
