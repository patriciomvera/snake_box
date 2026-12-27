import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2437688 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 918820095555379332) (lf 116560447045686) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361732267) (lf 5839151123) (lf 974947)) (node (node (lf 7822122132367603810436) (lf 117661971955796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091751) (lf 1810525) (lf 3187075)) (node (lf 3394471143134332141588) (lf 105015911309471) (lf 1013431976446263456) (lf 3162479))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 1925315) (lf 139104396091627)) (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (lf 1062944631225090188) (lf 4353827965996922093590) (lf 138553767657652)) (node (node (lf 100615582834835) (lf 138553498501216) (lf 100615582834835) (lf 100615582834835)) (lf 3825639465) (lf 139103053766813) (lf 3260687)) (node (lf 990879889489035404) (lf 581699) (lf 130307497435301) (lf 12482723847))) (node (node (node (lf 1368199) (lf 1597612) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 15906480269) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 53332287348761) (lf 8523833403)) (node (lf 3246879176145877778440) (lf 4501284810151336230938) (lf 1826911) (lf 3244331)) (node (lf 1318945) (lf 117111747322053) (lf 57731273498697) (lf 15435874311))) (node (node (node (lf 110512261111941) (lf 12080242740) (lf 110512261111941) (lf 110512261111941)) (lf 3837174995301750308872) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524986916) (lf 119311441764505) (lf 4686022498755334094910)) (node (lf 10404369013426501156891) (lf 34638576148527) (lf 140202699579551) (lf 3227975)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 132506789404901) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 647199) (lf 126456051843126) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 48933972254741) (lf 1007699)) (node (node (lf 7822230220957885309060) (lf 131955623329876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465954168998) (lf 53332555767885) (lf 3260675)) (node (lf 121506840682651) (lf 140200551833775) (lf 6778806307) (lf 3187075))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 6241755205) (lf 139104127639725)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 122609976533143) (lf 974903)) (node (node (lf 118209782161559) (lf 138553766936676) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 139103322218701) (lf 3211543)) (node (lf 6375596055) (lf 1630403) (lf 4353927054535982596134) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 14228488276) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 778319) (lf 1957999)) (node (node (lf 29138736029715) (lf 16107724912) (lf 29138736029715) (lf 29138736029715)) (lf 1369155862660497424) (lf 53332287332425) (lf 8389615677)) (node (lf 88520954912905) (lf 12752216234) (lf 69825364418591) (lf 3244337)) (node (lf 53328528777241) (lf 125907571875973) (lf 7047274569) (lf 16912449543))) (node (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160329) (lf 132505178579089) (lf 9372022478413690945710)) (node (node (lf 99516071190675) (lf 14362001487) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524872212) (lf 123709622493385) (lf 17114579134)) (node (lf 120407060603027) (lf 69823216672799) (lf 1843297) (lf 3244363)) (node (lf 15100813465) (lf 3837319128084159971396) (lf 132506789404841) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 10773348921001831055364) (lf 12175328519692063703106) (lf 62129722712165)) (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 95119232770189) (lf 396363501956268052) (lf 679987)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 51132995575837) (lf 3350935)) (node (lf 88521223348365) (lf 12752191648) (lf 59930162520133) (lf 10469212167))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 14832771277) (lf 139104396091597)) (node (node (lf 10805715081) (lf 1597519) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 118761685827734) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 139653412798566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 121510330736797) (lf 3244315)) (node (lf 12819112095) (lf 55531042054213) (lf 130857454854342) (lf 14227767303))) (node (node (node (lf 40134926016521) (lf 15436447846) (lf 40134926016521) (lf 40134926016521)) (lf 6715398561535624495238) (lf 1827023) (lf 132507192090855)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 48933972287513) (lf 8389369917)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 123710025195735) (lf 3326269)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 62129454227497) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 86321931657349) (lf 15302516836) (lf 86321931657349) (lf 86321931657349)) (lf 34638307680279) (lf 977398781112287384) (lf 8523849825)) (node (lf 120409073868947) (lf 12819325087) (lf 123710025212065) (lf 3178833)) (node (lf 2617548835) (lf 110514274869385) (lf 128108474212521) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 11544100904) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 1925325) (lf 62129722662989)) (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 95119165653132) (lf 1761367) (lf 2072757)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 139103322218715) (lf 3178765)) (node (lf 720662262378037388) (lf 12752191648) (lf 486445941139456068) (lf 1409159))) (node (node (node (lf 319495) (lf 12081004596) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 5973401685) (lf 8389615707)) (node (lf 18143619768341) (lf 1531963) (lf 8265136760400524181660) (lf 3178789)) (node (lf 14966579355) (lf 55531042021381) (lf 130857387475110) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 100067638165556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (lf 3959840803) (lf 6510288921) (lf 16980476124)) (node (lf 7969822190145161576584) (lf 68723570810909) (lf 140202833862815) (lf 3350935)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 7584161865) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 1342130966160039970) (lf 5839167571) (lf 132507124990160)) (node (node (lf 117108257235077) (lf 16912449615) (lf 117108257235077) (lf 117108257235077)) (lf 4353710855362368127014) (lf 14967087323) (lf 1024097)) (node (lf 1286173) (lf 17114325175) (lf 123709890896033) (lf 3211615)) (node (lf 11208532131) (lf 128107668906181) (lf 1925227) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 1744981) (lf 974931)) (node (node (lf 7822230220957885309074) (lf 123159530176596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015777091735) (lf 53332555817045) (lf 3195139)) (node (lf 3394471143134332092428) (lf 140200551866551) (lf 1013430876934635680) (lf 3244399))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 1925339) (lf 132507057873069)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 129753983254668) (lf 4353854988144777674774) (lf 1040503)) (node (node (lf 118207768879251) (lf 139653010145376) (lf 118207768879251) (lf 118207768879251)) (lf 3825639449) (lf 123709890928845) (lf 3293455)) (node (lf 2214846491) (lf 680003) (lf 1062977070777794724) (lf 12483354682))) (node (node (node (lf 1630343) (lf 13423181896) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 1071961176664260774) (lf 5973401673) (lf 8255266875)) (node (lf 3246879176145877762056) (lf 4501275802401721630746) (lf 53332690034775) (lf 3309867)) (node (lf 18144022470681) (lf 125907840344261) (lf 57731273498665) (lf 15436144742))) (node (node (node (lf 92919001391241) (lf 13893009460) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335525) (lf 114912724066449) (lf 9372026984762366017742)) (node (node (lf 46732801122309) (lf 139651399532616) (lf 46732801122309) (lf 46732801122309)) (lf 270246767524986900) (lf 123709622509769) (lf 140203773386943)) (node (lf 87421711769747) (lf 34638576148511) (lf 8265145767599913156766) (lf 3342663)) (node (lf 15100813469) (lf 8486466157489704943750) (lf 128108608659657) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 647245) (lf 16040943787)) (node (node (lf 647215) (lf 131953610063926) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 51132995510293) (lf 1007667)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 68725987057749) (lf 3285391)) (node (lf 86322065875085) (lf 140200551833759) (lf 7181492323) (lf 3219847))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 7315497029) (lf 139104396091621)) (node (node (lf 9731940489) (lf 13422362691) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 122060287959238) (lf 8523800679)) (node (node (lf 118209782145171) (lf 139653278580836) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 123709890863261) (lf 3227927)) (node (lf 6375858207) (lf 1613893) (lf 4353900032388126785574) (lf 647175))) (node (node (node (lf 40133852209157) (lf 14362706006) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 909391) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 16912449603) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 6510288981) (lf 68727732019293)) (node (lf 101715094446217) (lf 12752216218) (lf 105784551419033653416149022) (lf 3178813)) (node (lf 53328528744465) (lf 125908377182341) (lf 7047274537) (lf 16912539772))) (node (node (node (lf 7379382255801213173892) (lf 125356405981236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828755251310133384) (lf 132506252353737) (lf 1974385)) (node (node (lf 117108257235091) (lf 15033172047) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 123709622493337) (lf 140203706269886)) (node (lf 120409073885339) (lf 11732696719070832476190) (lf 3579091739248066953248) (lf 3260747)) (node (lf 15100813457) (lf 3837319124235667931144) (lf 128108608430249) (lf 125354526933016)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 10773348927598900822020) (lf 1695949) (lf 68727060930667)) (node (node (lf 1433745) (lf 13087752250) (lf 1433745) (lf 1433745)) (lf 130303739125925) (lf 414379549934518292) (lf 549504032302579762)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 68725718556701) (lf 3178761)) (node (lf 121506840682645) (lf 1556664) (lf 55531981545509) (lf 10470088732))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 15906513101) (lf 139104396091565)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 122060220711062) (lf 7986667575)) (node (node (lf 7896026205551489900678) (lf 138554572243056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973658265) (lf 139103053717661) (lf 3326235)) (node (lf 14966595743) (lf 46734143692805) (lf 130857454854310) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 16107536496) (lf 40134926082057) (lf 40134926082057)) (lf 8486285992611741450374) (lf 1958095) (lf 140203907735787)) (node (node (lf 15944596496389) (lf 13422420040) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 5973385241) (lf 68726792364093)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 140202833862875) (lf 3211583)) (node (lf 10805829785) (lf 1630279) (lf 7047258185) (lf 92369177608216))) (node (node (node (lf 1207006482650996740) (lf 139650057355316) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1044936279962468488) (lf 8265082710607389065360) (lf 1085498367919587536)) (node (node (lf 99516339658901) (lf 15435874383) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 1008925627771322520) (lf 1040497)) (node (lf 981871590655615122) (lf 17114325179) (lf 123710025179297) (lf 3342673)) (node (lf 6644080675) (lf 128107132035271) (lf 132506789159081) (lf 139648178307096)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 1794255) (lf 68726792429645)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 129753983303844) (lf 47834326425623) (lf 1876181)) (node (node (lf 84022336846697872777953286) (lf 125359358771296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825655849) (lf 123709890977949) (lf 3162383)) (node (lf 990879889489084564) (lf 1507488) (lf 486445941139456036) (lf 12080701492))) (node (node (node (lf 581639) (lf 12215222326) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 13758931085) (lf 130307497500845)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 48934106603545) (lf 8389615675)) (node (lf 13745439023113) (lf 67624059232299) (lf 9298167940976811344028) (lf 3211559)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 1908841) (lf 15033491552))) (node (node (node (lf 110510650499205) (lf 102266661453876) (lf 110510650499205) (lf 110510650499205)) (lf 3837174995301750325284) (lf 53331750363153) (lf 140203907735727)) (node (node (lf 46730922074117) (lf 125357748158536) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 5973286937) (lf 2089087)) (node (lf 7969822190145161560200) (lf 1423171021246464028) (lf 140202699612375) (lf 3178821)) (node (lf 10805813401) (lf 98531217821735768159698950) (lf 7584161833) (lf 102264782405656))) (node (node (node (lf 112711552868493) (lf 109963377180726) (lf 112711552868493) (lf 112711552868493)) (lf 1342130966965370923) (lf 6107603027) (lf 132507124957392)) (node (node (lf 117110136316053) (lf 16913129596) (lf 117110136316053) (lf 117110136316053)) (lf 4353710855362368126998) (lf 14832853147) (lf 8389533793)) (node (lf 51131384569883) (lf 17114325167) (lf 1013431976714764496) (lf 3244383)) (node (lf 11476967587) (lf 119310502109321) (lf 7449976939) (lf 100066027552796))))) (node (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 8560262138234951729288) (lf 4501501009324950700074)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204227498147) (lf 51132995625029) (lf 974899)) (node (node (lf 7822230218758660702340) (lf 125358553464916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642742935) (lf 68725718605909) (lf 3227907)) (node (lf 88521223397525) (lf 140200551866543) (lf 6913040483) (lf 3285391))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 3288604689) (lf 131953878499386) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 122610110881991) (lf 974951)) (node (node (lf 100615985504407) (lf 126459138850916) (lf 100615985504407) (lf 100615985504407)) (lf 3825541145) (lf 139103322218709) (lf 3326223)) (node (lf 2080595991) (lf 811075) (lf 1892455) (lf 1105987))) (node (node (node (lf 1122313) (lf 1409103) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 15436636262) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688745) (lf 48934106505241) (lf 8255135803)) (node (lf 101715094462613) (lf 4501284809600976371738) (lf 53332690001951) (lf 3178801)) (node (lf 53328528793625) (lf 125908377215173) (lf 7584161895) (lf 16107044871))) (node (node (node (lf 110511187435657) (lf 116560312827956) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 83418980732527781374738436) (lf 14227767375) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 252230719546621972) (lf 123709622509721) (lf 17114710238)) (node (lf 102815008792731) (lf 69823216705591) (lf 9371954918371161129118) (lf 3162443)) (node (lf 10805780625) (lf 1646665) (lf 128108608659625) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 745551) (lf 130857723322538)) (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 414379549934633028) (lf 811091)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 53332555767837) (lf 3293443)) (node (lf 121506572230805) (lf 9371806279240076607646) (lf 6913024035) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 7315628109) (lf 132507057823949)) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (lf 3154468903) (lf 999917878962077846) (lf 8523800631)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 139103322218653) (lf 3277079)) (node (lf 10805829787) (lf 46734412161093) (lf 4353927054535982366758) (lf 1105999))) (node (node (node (lf 40134925950981) (lf 15033794656) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 1712335) (lf 69826572574823)) (node (node (lf 29139004465171) (lf 16913031292) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 53332287332377) (lf 8389501021)) (node (lf 119309428007061) (lf 104466155389082) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 10625756950164884652048) (lf 7822338331541218279556) (lf 57731273269289) (lf 17046683655))) (node (node (node (lf 7379454313395251101828) (lf 126455917625396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044936279962468516) (lf 123709085524113) (lf 62129856946225)) (node (node (lf 99516339626131) (lf 15034081376) (lf 99516339626131) (lf 99516339626131)) (lf 101167217803412) (lf 119311307448473) (lf 140203706269886)) (node (lf 102815008776339) (lf 12819325111) (lf 123710025212121) (lf 3293515)) (node (lf 8264866511433774596240) (lf 3837319128084159971336) (lf 132506789388489) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1679555) (lf 68726792478821)) (node (node (lf 1302663) (lf 109963645616186) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 14564368533) (lf 2072805)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 121506840682637) (lf 12752191648) (lf 59930430971973) (lf 11275395112))) (node (node (node (lf 73735) (lf 138549740404776) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 14027432077) (lf 132507057627309)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 1777753) (lf 8523849851)) (node (node (lf 7896026205551422750854) (lf 139654083887216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416524441) (lf 139103053652125) (lf 3178785)) (node (lf 10671579287) (lf 55530236715013) (lf 127558852591782) (lf 14362001415))) (node (node (node (lf 79790579942186610048679940) (lf 16912842876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 1712209) (lf 132507192090799)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 6510288969) (lf 563017030879117372)) (node (lf 7969822190145161576596) (lf 68723570860085) (lf 123710025195679) (lf 3244351)) (node (lf 123705863954585) (lf 56630687899719) (lf 7047258153) (lf 11543969816))) (node (node (node (lf 95117487743109) (lf 102266795671606) (lf 95117487743109) (lf 95117487743109)) (lf 1044936279962452104) (lf 8855378520966094717072) (lf 132507124990184)) (node (node (lf 117108525703317) (lf 16107044943) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 1794139) (lf 1040481)) (node (lf 981886983952629915) (lf 12819292335) (lf 123710025113761) (lf 3244381)) (node (lf 2886000675) (lf 128107668906183) (lf 1049465172316979368) (lf 92369446043676)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 1925327) (lf 13429734148749317144652)) (node (node (lf 927837191354318982) (lf 117660227125306) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062944631225090188) (lf 4353854988144777773126) (lf 1876149)) (node (node (lf 84023517438318590189256710) (lf 126458870415456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825655833) (lf 139103053766869) (lf 3211535)) (node (lf 990879889489084556) (lf 1597507) (lf 468429893160960036) (lf 12214255623))) (node (node (node (lf 1122439) (lf 12483657786) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 15906611405) (lf 139104127393965)) (node (node (lf 3025491222364862709779) (lf 15033983072) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 53332287348809) (lf 8523833451)) (node (lf 3246879176145877778452) (lf 67624059232283) (lf 9298154428528259072156) (lf 3227943)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 62129454243941) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (lf 3837174991453258285064) (lf 101553901350691461298487312) (lf 140203773485287)) (node (node (lf 46732801155093) (lf 126457259802696) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 123709622509781) (lf 8523735103)) (node (lf 1269787) (lf 1423205656064114716) (lf 122610245099679) (lf 3342661)) (node (lf 123705863938201) (lf 127008023060679) (lf 62129453998121) (lf 10201096216))) (node (node (node (lf 95118293049477) (lf 12214460470) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 5704933395) (lf 132506990739664)) (node (node (lf 99516339626117) (lf 17046683727) (lf 99516339626117) (lf 99516339626117)) (lf 4353683833214512447510) (lf 14967070875) (lf 925793)) (node (lf 51131384602653) (lf 17114325151) (lf 1013431976714764448) (lf 3318163)) (node (lf 11476983971) (lf 128107668971721) (lf 7315742819) (lf 102265050841116))))) (node (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 8560262142083443769480) (lf 16040960235)) (node (node (lf 647185) (lf 125356540198966) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 46734814781461) (lf 1007715)) (node (node (lf 7822230220957683957892) (lf 126458065109076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552431766) (lf 51133398294557) (lf 3252619)) (node (lf 88521223397517) (lf 140200551866527) (lf 7181475939) (lf 3252619))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 7315529805) (lf 130307900350637)) (node (node (lf 5436088337) (lf 138550948364346) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 122610110881943) (lf 974935)) (node (node (lf 118208171548823) (lf 131956697071716) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 123709890928797) (lf 3178773)) (node (lf 4228112407) (lf 1614019) (lf 4353927054535982596166) (lf 1597575))) (node (node (node (lf 22541129293829) (lf 1695916) (lf 22541129293829) (lf 22541129293829)) (lf 127004935774371) (lf 647239) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 5973401625) (lf 2072701)) (node (lf 101715094462601) (lf 105015911211163) (lf 69825364451415) (lf 3211569)) (node (lf 18143888220177) (lf 117111478853765) (lf 62129454243881) (lf 16107233392))) (node (node (node (lf 110512261177481) (lf 117659824472116) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160357) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 86321931657363) (lf 14228774996) (lf 86321931657363) (lf 86321931657363)) (lf 270245118056103956) (lf 119311441666201) (lf 17114710206)) (node (lf 102814874558611) (lf 69823216672815) (lf 9371950412022486253726) (lf 3195211)) (node (lf 123705863905425) (lf 40136939708425) (lf 132506789404873) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 876623) (lf 1941613)) (node (node (lf 1187975) (lf 139650191573046) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 414379549934632980) (lf 811059)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 68725718556749) (lf 3326211)) (node (lf 121506572230797) (lf 12819308705) (lf 1876069) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 14027432133) (lf 132507057823917)) (node (node (lf 14026940557) (lf 647235) (lf 14026940557) (lf 14026940557)) (lf 4228243499) (lf 122060287959190) (lf 7986798679)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622761) (lf 139103053717709) (lf 3162395)) (node (lf 10805829783) (lf 55530505183301) (lf 131407143297191) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 15302230116) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 1695943) (lf 110621361578709332567638062)) (node (node (lf 46731190509587) (lf 17046683715) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 5973385289) (lf 8389500989)) (node (lf 119309428007049) (lf 12550750362) (lf 105785658223678075989245982) (lf 3309885)) (node (lf 10805829789) (lf 8412634141899923931268) (lf 7584161893) (lf 17046757502))) (node (node (node (lf 7379454317793297612932) (lf 131953475846196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044928033423917192) (lf 132505178546321) (lf 132507192107241)) (node (node (lf 117108525670547) (lf 15301640271) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 123709622395033) (lf 1040509)) (node (lf 120409073901723) (lf 12819325103) (lf 123710025212113) (lf 3342667)) (node (lf 1335331) (lf 3837319128084159954952) (lf 132506789388457) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 125905424130211) (lf 1794253) (lf 68727060930661)) (node (node (lf 1433735) (lf 12482895930) (lf 1433735) (lf 1433735)) (lf 130303739076749) (lf 990910679573102740) (lf 2072789)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 123709890978005) (lf 3227913)) (node (lf 121506572181645) (lf 1556640) (lf 59930162274341) (lf 1409031))) (node (node (node (lf 188423) (lf 139649252048936) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 14832738501) (lf 139104127590605)) (node (node (lf 936836693155217544) (lf 14362001475) (lf 936836693155217544) (lf 936836693155217544)) (lf 11745452199) (lf 48934106603593) (lf 8389615723)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 9298167940976811344076) (lf 3277089)) (node (lf 12819095707) (lf 55531042086981) (lf 1071984270166769830) (lf 14362402902))) (node (node (node (lf 79791760533807327459983364) (lf 17047060606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 53332287234073) (lf 16980484317)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 140202833862871) (lf 3277119)) (node (lf 15100813471) (lf 98530627489893313900199942) (lf 57731139051561) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 8855446076609906966672) (lf 1085498367919587536)) (node (node (lf 99516071190661) (lf 16107823216) (lf 99516071190661) (lf 99516071190661)) (lf 2287648496959042666518) (lf 6376104027) (lf 1024113)) (node (lf 981886983952621714) (lf 12819292319) (lf 123709890961617) (lf 3277149)) (node (lf 3615787041520735256611) (lf 114912455598217) (lf 1080992018976014504) (lf 11544002588)))) (node (node (node (node (lf 4630683653) (lf 102265856147496) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 1794243) (lf 132507057873125)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 129753983303820) (lf 4353854988144777773078) (lf 1745077)) (node (node (lf 84023517546408279781031942) (lf 131956428636256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339638497305) (lf 121510733455517) (lf 3244303)) (node (lf 990878240020267148) (lf 565315) (lf 486445941139210276) (lf 12214919222))) (node (node (node (lf 1237127) (lf 1409091) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 14832738445) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 6510288983) (lf 8523833435)) (node (lf 3246879172297385738248) (lf 4501284810151336230954) (lf 9298167940976408625308) (lf 3195179)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 7047274597) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (lf 3837174995301750325256) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 119311441764553) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 1564735) (lf 140202699612319) (lf 3211591)) (node (lf 10805813393) (lf 7896134315035445444742) (lf 7047028777) (lf 13087473688))) (node (node (node (lf 112711552966797) (lf 13893025846) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 6107619411) (lf 1007735)) (node (node (lf 117108525670533) (lf 17047347326) (lf 117108525670533) (lf 117108525670533)) (lf 4353710855362368028694) (lf 122060556427418) (lf 3162371)) (node (lf 51131384569877) (lf 105015911309487) (lf 1013431976714698912) (lf 3309933)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 7315742763) (lf 10469531676))))))
set_option maxRecDepth 524288 in
private def p2437688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba63e388f70ade2ba229fc62f0bda19f456789a908de14ec3dd892313b214fc0e78396961311e425c848c960f0d641714b0584160b92581c3ab0b452c060dd80c495ff063c1a74afd8d1a121c2ce4afb86b2253257cc2210b452bde28d8af493a70c2c184812513a52bd633d867d087a181c2124af383b607a429d4af189f212aa521c6a314852bbe21b843107fd0dde1bb837501392bb61b6881e95d7155c2c08ae988da2b52573c31706422072572c35f12d12b6e32b85e715ca2b6c2278aac95cb010402185b695b7195c56d8a1095c71aec19f4ae18ade19e256dc4710ade2b6a56fc82113061fd24bfc97f0bbe17244184add874e0ea41ff497f92fe208a56dc9d90dd52b6607087d087170e241c5809c95af04a40ac4ad593b21ba2569c4b50972160422885570ab21edc04e4ad180c602da567c453089a19ea566c37307312b2e23c84a08a7f027432d86750cf217b421884728a7714fc20b853a95931a141714ac78f460272562c62f05452b0e305828c95830ec42ec8abf899e294255ec21505060a6255dc28303fd2ae612586590b652ade0338272956b11fc2a1849c956701dc0ec81a08dff1e2437f800095630eac2464aaf821a04fa38bc7870e2d2ab632b85b0936f0ca44db41498162008c0a4806a955710fc0404aa981c22a9e54382e2954b0cbc176476f8ede1042551c0d505c52a8616582fc953f03541a982e2953b116c1f649b5861a0c2c15e89b49537189c1514a99864603740a14a9788f212dc54ac3b10921101603484049527162c2c689529523142c2474a8f8d12123a546c111021a2572545c2cb05c925961aa896494b30ec452c445988b20fba544c2e5150f1a442474a85822a1acc17d4a8387aa16aa524c6490cf1135e26b8a489503045409e471d8e3a023253fc5850b4d29f606382e294f703541724a79837205da53bc63d0db129d631e8a3894e7118433e4a71849a0c22537c50d091d29b623c848e94d7035c5244a6982560c32533c6a9111d1da63b4841094cb297c2464a638c1e297a530c277067d297e28086d894bb14045274a5b88f2123252cc5850b31295e09484b09467030c5194a5581c2294e2868a4e94a316743468490949f1324526c3b10925292e094830a949307245224a4789a22916029814294871a944984a4181ba124251fc323147b0374172444183b61b6422081a0947717cc33e476b848a0c22385c4110e161daa51cc07f054528de11a836105f128d615b81fd051d28ce0da81769463014c26d813e945f1b54343859a945b0f742f185b492d31ac44b44a2b859628a618b82e292df0e4c1cd837d12dd289e01b803905f928962e1823904b5288e11c85cd04b9288637c880d03d2287e1b68a1d86560e6250dc0dd05d128661b6834a942f030450ac4fb02e5284e0f28757866a0e62393c7210f0a1d5a072c00101ca1bfc3c487269423195c33d4a0f8ca628363108672941715442554a09824a0272503c5530dc9281602f83c708091d96237809c8e031c043b28410940716142cd4a018c0e199c16082bb069127fe2fd86010b3127f623c849e93f70fac05183e893f3037426882e30d2212424fbc65b0cf527d6356836505f527ce0f4839a93c313bc4f0438193de02740b28381069527be13f89ee93d309fc4f449f183c60e623b3c767082127be1bf834893db0e141c3809c93d7155c37449e982ca02724f3c50b09252796141834e93c70d7c1a549e183ba054a173c2cd06a60b9a4dcc36f137106b60d689cf86960d3c0d889ce93bf117c2c149dd88d613bc2c149db872a27661bd837d0139275e13981f904e927561b6830a93a7092404e49d1844209d24e7c2b901392736319867c9397087413a49c98cb602724e3c6570dcd27161ee84b09387091418649c186f21b9a4dfc5850b7e16724dec01513770e9c1d4840493730dc404e49b7849226ca4dac1b1013926ce1ba830693630dcc1a549af86e61ba2217c407080a10bc1e849ad83d2054a4d5c479092126a631789a788d619f24d2c21d065e09aa4d1c2210be209ba075c4ed01d6055a4d0c50d0996124a39fc78b0e7d22d645a8014933f1ecc473809c933b11ac2c1499b91261e8c00a499983d2246a4cbc4ef03d205624cac86b0bda21ba4c9c6990d3e242a4c8c1b902e5263e04684110e3a1e2c3b3498d82ba0d024c5c5e50b6526260da80c3025d261e11c85a8930b18bc15180af0cf9260e295851b0849260626388d692ff172c46e495186f225424bec1e5073525d61988975073125ee0e9839892f305941a549778d6216a434782fc8e4b1d8c388c08d0e221c924bac1d303ca02724b9c077016d25c60fe825492df077c04e496d83ae07ac04e496b8c1e1b524b4c23905f1254619a837d013a018c4a8496784160b824b2c2cd05c507ee151829f03f60a3a4b1c4710afd258603b82a292bf0cbc1c9422b800a003c115495d80020234381878b0e391c1e00087058e0e1c124adc2cb05c5256608582fa92af0b2c18b82e492ab0edc4a9c00108221c143c3876892a309cc13a81f904a9253e19a839a929b0384171494b8df223824a4c347053d251e0f081d1013925160f18396928709341394941912a228444d83b1091910862108014927f127c34882fa927b24f425f84d511ad24f648784c311b124ee48084bf120524e644385cf1115) (ReplayFast.packedGroup 6 0x194c3734b4b84020a6a5a4c7d304161faa4c1c6f713052c8e06e82e29307260c37c87ba9307051c37c86ef13060de449149838d8e120c591839703be073c4c1809d15fe2d1e32d86e6968710c421e867895ff1be448f49838df2248a4b5c0dd1511250610589268a7f18bc2d1414792d620ec18b82cb0a7e1bdc0a341938c0e1b9a0a3c19312d6211c4208983028e210c26787990a02120c4298aff107a0d5437788570ca6250457086eb13b22c7623886789283183c30f894095ff25ac0c981e311da2a6e377885692d7064c0a384830d8e1bdc377896b08262a6c3cf888b111e1fec586835901c223b443a82cd05c62b8e188839a95370c5c1658a9b15be2b8c4a6881295c72a6c56f82cb062e2b8c4a6880295c72b7c1658317163a2b8c4a6879295c71b1c241841315be0b2c18b8b0d15fe2b7c1cb835f05c2080414d827705c6038457187fc95ff133c28084830c1e18bc4a0c6d50d121aec4a04adf86b20d543fe4a9b963a0dcc1cb85710dd129860b9834a92d7140457f8a6108a6113444c88f70d760d544b5867894c3298443c879f1116223c4c18b19128a11c44ec4a6194c21e9c3e387cf1686260a530c1e307362bfc530833515be229454d87ee95bf251456f8b45168e27642388b18968f0b2c18b87f3115203741aa82e2968b260c46889d906f601dc0fd4adf82f2188c4c188930fbe2a6e1aa8a2b81ba28aa530c94505960c5c57f8a61114a232449a883306aa260c4ec82e1162601dc1008a9b124d29864a2835f15be29844ec837b08e201dc58c81fa94c30b2c18b88a90d760d54170820114c20a6a56fc1790c4618bc4c1889315be23041aa8b1295ff2bfc229845111fe0dcc3754aff928a0dcc49a88d11306188c57f4b438ca62c642b786e496830cdc1cd4aff93060a1c57f829e967f2bf42464193832627a637c884c8327120c36386f90dee1bbc3dd8885123e248c18b8b3f0fd203740c98965113d064e29d8373072e077c0c989e8967f0b2c18b87bb0d8e14ec5918af307360e5c19a837313b220b444f807706aa0b845898201158a246a59ec6570ce91cd639a808c9677133c26588d88e6b1c6c3c48734967318bc57c4b378c9219d259ac09301220e32599c0dd0fe52cc632e86e6965f1144226858095d71e8c575889c8827104c20d853c945b08bc11c8a2d10a11c9e1b5872701191c863c2872088ef10c423b49e98a762c8c4f48189039e027413f834c94cf1a8c5334b2d8996134c3f44b2b8416213a581cb03092527a659289e9087a14da594c2cb12d12c9e26584b9121d27a6591853b164a14dc21f819913d20a7a592c4fb06952c8e209841b0a6d2c5e35386a9110525ce237897296170b2c17c4af58c6a19e256ecadd15e92b6e18b83230fb10f461d383d095a70d7c1cb49c986b22aa2476c373072d224e44989830ff91b262f38a10828f140437c86f70dde051c41d888b111e21e43cf887f110a2c342358b1915d6260c44187fb080711e425c80e1091d051e37786f70df20c5c165814710ae21344298adb10a2100c29fcafb0fed100e23588471082146c4c18653108e210457a86790b7617cc2f6860f1032213c1058a02828f1bbc37c84830d8e2c2c364853b0f7623b44918147086211bc29b89d909f20e5c37581cf1391051e36384830a761be437789230a7e246c47687bb1632100c25a84b909a6243c3f48af3028e0e5c29b837306f618d421f81fa828f0e6c27c86e9095e27640a3897288071be4377892315a61aa420185f30bce20b458b891c88072b4c47687bb0cfa19ec30786490cae196c48e896f0b0a280c2d3859904160f4c1d5882d08060cd402280670fd22a644ec8af783820e5a569c5bb0b7e19ec32b891c8d9314fc18b86ef09061b1c16d8af70d9224ac56986ef0a362c7658e881695a7234423582cb15ea17cc2f388371262082c5698817163f0d641704ad395ca2512364c2db0d8e120c57b846b062e1b2425a84b915a62c7a57bc41308362bdc590c1790a792c7e2358b0d163e16042ab88b895a7134c241808f012e1e3c5798ad2963f11ac58c898305962c345758afb10151b262358b190a7e0b2c18b86c9118223c44c18afb101d1b262358b1905b62c7457b86c90f4e260c3c94af788d6114456788070be6078c1cd858109de0cda364cb1d08d62c6429f82db161a1b240048013100225141b9837b13b20a3c03b80b70532019c11646c9961a140458e846b15d62bdc23c8a6d01ba1b2427c851b0b0213bc3e846c988d60b2c3548af5084a17cc2f3852b15be204458985850d921a4a58cc6530c4619e257bc46b16322bdc4054b1d86b22c6e0708a2a963316ec2f985e71056244c58bc20b16261b3c5014aeb89c62baa586c57103d625b44ec865b0dd52c2e29f86ef0dee1be428086c7126a247c4938b0b162e29b45868914962f1bdc37c891f0dde24d407080dd10261fbc0f18ae9114a0d54589894f10652c4e165831712cd2ba61b989448a7f1bbc37b86f909061b1c29f8935123e2ba45894b1581ba123a589c6c709061be4377853f0dee2c3448a8935123e2c2c3e388f70a022c3c3f78af314da03844098b1100ca25ca588c9d9072d2c3e06e8a6c961b1bdc3e388f70df2247c377893505960c5c2718aeb03d2078c3f7881301ba2c1a585c7c711ee120c25a84b909a624543f78af315d5)) (q (ReplayFast.packedGroup 6 0x29425d4c00917512f160db81bf09fd2f0e31986d89783013c0e581428bbb014c2ee8260977f0c640a1813d009e2a325dec04904b902f623e810d01792eee42388530c622eae0048baa977300443c24bb788fa123a5dac013002200243d34bb3904222725bcc5d716f12ec63018baf80021d0c13c4bad83420674076817697570044009876c8d5b0d9435682d3063227d45d182f89753004c008899a974f004c00887869163004c4584ba3846a2e8a5d2ca8510420d7c2a086e8974708c45464ba18766124a392c4470e4a0f6a5cfc6ad05f12e7632e85b09737246c2ea882c826b06d40618134973301dc14c4b9788e2160a5cac4710cf92e4e32e860c97232d3c0084b83892e2bae060834a95bb1ecc263878a959f1fcc26d88e293032b3c4c087e0959f130c26d87e692e3136426a87e092a3019423780b691a305ac50c48cd859e0b44383416f82de2862464c383069123162c38692918326e404e8165069922f63fa820b101d22e616582fa916b239c1418287001222c60088792915b00ac0404879853e0a64311862f00260024116485d86f62542420c89915d5026e04a809a90431acc5c140158f8e0052400c7bb10b91f7e3e588408f671e3c3ef47af8f3e20823d3c79b10011e4e3d988b48f171edc3c547898f861e223c3c7930f0d1e163df87848f031f3c3c0477d8f2a1df23b6c7990ed91d9e3d48766884b1ebc21247598f5a1d621d4c04307510e763d2839c889f01044b843e3889e0f8a1efc44f07bd0f8622783e087b7111c1ed43d9888e0f621ebc44707ad0f6e1d083da87b30e841ec43d787420f5a212c7a70849004e00984248013002421240118022109200ac8c90029217645e80149083233400a47df8fbe0052410c8790029200642e80148f1722e400a4789918a00523c3c80100291e1646080148f03234400a477d904200523b6c84100291d9e45680148eb322c400a441f883e00521d4c3a900290e761ce8014882b105400a43a7874e0052387c7590e1d1d463ac87508e671d6439944118efa1042046c77d011900063be80008e131e14384473d8f0e1cf2395c7870e551d863c387608e5f1e2c3b347038f161c0a38dc7890e351c8e3c487808e3f1e2439744118eda1042046c72301191c6e38d808c8e1b1c7c04640018e1a0002384c70900011c3e387800093a70cb44e94ac1959e2b72546c03715192a4e06e8ac094d70e945494a31899229aa500c4b914d926ee2298a00835b0c94518409b813606b2217c9bb085d2e0e25d8b829533134c54c44418a6a11024bdc33512f52be62f28af8964f07a44ee48939132224a502c4ed14092b0e2df8a0293eb0b4c4fa49d18bde27424d4c5ed1351090601c8240823700dc08d423f807208fa327c44b0c9d0ef61cf83bc8a9f11242a7454b8892152a2a6c4490a990efe1cf83be87770e7c1dd4059806a016202bc03500ad015601a805487b700ec1ed43d980760f621ebc03b07ad1176222845c823f00dc08f411d806e047255cc5e9157111de2268476879b0e9c1e6406d807a01b2035c03d00d511d6226847488e711342394131807e04c209ac03f026904be01f812e826700fc0994971856e25c2129c04104a51996229866484a3010412842558082095249dcb27127515962288564879f0e9c1e7466388a6198a333c4530ccd159e22885668ac711442b143e387520f8a1efc3a907bd19a6229866887c30ea41f0406f807a01ba50bc2bb1585052601e8148831b063450b4989807e26225c7c46d01392e362c285a89717228c2e4889497130de41cc4b878aae15f25c2c3dd0b612e0e23c8b81822a127a202c3dd08091c86390808c929b0b2c4a649c98a2627225bfc47d0d252b2606e8ac896fb045417e4b7b84960b0a381c70300012de61d883ea96ef08e412e4b75874a1a4a5b9c5d50bb6249a5b8c28505352dae32485a896c72594063898d03352d861d883e896bf0ec42cf4b5d89962a22579c3590a262a9a568c68f0b352876095830a93d3166c4c1c68f05c925ce2ab846b09c615ea398c28306911c16032897282bf057c00087050e61104e1a38298828f104c0a38a1d0fa9051e0a3841313061fdc07083590a0227a250ec14708262872042c06315a2056c21f8029010927a62698b609307260c1cb81e313d128764c184830d8e2bcc50e498386f22a6a209c1471306104a29dc12d0615104e36384830a7614045ae8b630dde104c56f8b5f0ae21ba45b54b6f861209244b64b6b8fe6134c06e8b6186462a9a5afc6c709062d745b184130a760e64188832916c22da429e843116d62d7a5b6c2cd16452d7e2808b5e96d712d425c84d30b02155c3f34b5f95be2d7c06e8aa696d313e43744b5f8fa22d7c3ed4b618dde2d82209c4130a760e5c5928b6512da14f413f8b67887a10fc14f496b89a625aa5b2c03f00820c3a5b1c36d06f21bbc3f988a901ba0c8c4b24b61906e22a440b832116bf03844b24b5d8d8e120c5798b5a96a71bdc5a94b5b86560e6a5a2c65b0cf1260e0a38b4513052d6619183210fa52d5e01f8041060d2d5637787ce958f22645634b45928a1bdc1bc8b4516a71bbc49a4b4596aa0d5435d83790a021b54377860f11fe0de43e7836d168a2d4c1bb4b5586da05e444c87a3114a224c1bb862316a701dc23886790c160a7a5a8c06902b52d3e1438348969b) (ReplayFast.packedGroup 6 0x1b2440f88a30d4a043c1af837906f621d44b6831b047230442c0884109de31a43ed4c118dde22a437b88a50df2227c2a986e318c5043e37b88a50df2227c37788a913e222542f688a108d61b2445185f3103e30442a085590aa6155c44e810f18c719e452cc83d11322c64656410f8972161435287a3113216ec3d08891112e192432d896d013a0e6404f8a590fb627f42d48bef158608dc106810e982311ac44c87a30dd62ece329865b12da2ffc2c085011082224c2778a0101ae1f6a4f8c6f9113e1bdc45289f10fb627cc52cc31106560cc419a887510b6207c58982cb1142178445182e312d203841af8a5893e327c466389f10b761bbc45486f7114a0c9c1978875103e304445085e111462ecc36a868b0d0e318a5d9c6ef11521bdc45286f9113e140428987fd03c62eca608c4cf0dde22a437b88a50df2227c44c87a318ba140428987fd107a078c6084cc78622216c66388a113f30ec44fc4cc790b603741888137099e1bbc45486f7114a1be444f85ef066e0de4553851314b325143fe49f18dde22a437b88a514b2207c19289f110b603745918a47059607045c4887493e31bdc45286ef1152331c32b86ef11521be444f8ccb13e21bac3fe85570a26035c500889c999722643d1837b199325b41cd4cc78dee229452c83e50d3a17d252cc5bb0bde17a44508a59114533161658a848a9b1de42a64cc386f625b24aec23504622572660c1bd025d32fe17e85ab021632f61e984b09977037462b4cb78d62045426283d5196d324e18c8c92997331ac38e4cb785fa32d634884a0996718541028952996304fc657c0cb01b61c0a656c635175132ae56882e09953077c1bb8392994f0ec44c14ca58416167a651c5d10416096a650c5f912a509c6011802d04e1327e10f807d054631d614c8a938c120a3a355c5bd0d56193453f4a4189b617641d88a93040e2904346847b18e9327625884ab037a02fc0974c9b87aa16b264cc85b041622825f2c479093918463088be4992f1a342d34c9581aa135a5dac20b1769324e3488683174532461658b22991f0f542d341098e1e1d72081c103000a0422646c1df0735322e000835c991308e45be4c8785821992642c2670459260e06e8982990710dc2d14c8185fa0be438481a718ff1cb408e4c7d8d0611e423e85ab18f71c0c3af83d698f3083c1724c7782ce0d2a5b7cb6f073131d6602859893070c7c105898304161672639c46b081131b629184650b05265e195812918da265a5c7c57d0b0615645c74c718a2e154c2be4c6f8092034c0a14a0986560ddc184830b049e2822089c47f0902254a087c113021e2572636c32b03d201941bb839898d70b5416b870298d3045417f4af588d22bd2633c5570955319632f86e698c70c6435882390b5219245fb82f898bf2ab432b8c5e98c3089c29f4c5f894a1baa62ec3b10bae316e2cc868d0919316625d89aa94db12ec5364c57899a2a4262ac2d306ca25a21b1c57f07fa15f21b0c36306c21c32629c62d0c3e2ea2628c0830341313e49188e31232311623584e30b05305623e8490976722643d18bb3188a0e5a5d9c541182a155c5d98874989b195433c4c4b809204fa1dec75d0779312615982ab04b530461cb837b13b230444b14c478b0e166251bc2d3146d31164b189d8980f0b4c0888c0698871a342d54c418ca61b9261fc3e911a530f63b485890e0d306e2ab8c1a86b71c1c3a6835a98770ee41068a5098730b4c3bf4c3785a625a23bfc3650689187630e84110efd30d60528142986711ec2464c3180a60faa617c4db11a930b61bc830a9857203407680fd100130a602983ec984f0e8c1cf848c984b069c0d283449847289c3ce4bef8b122fba610cbd917ce263a60fc8ef117e1ef44c74c1d86f227aa60dc4e30af9306632585a6982f0c9c1cd47458e8a0b225d1c2f917460bea60ac37918270c9c1ca4c118ab2154c04e80771759303e024820d04c1303634e89289817072409e4c0980fe110a603c36305f5301630c86110b2e1dbc387847d01961242473c8fb0026002400887de8e33239c38c4c038db2183c34a86991142216c06e8bf3165627a2478c63711e1300602781c702852eee5dd8bfd8c6618f45dc46378c5618dc5dcc8f700260024008801491e3249c4788631002600245dc4be997fa18cc5f449fd8d4e27f25ffc46b0afd2ff6429862b109d2fee41c863d0c52218a5fcc6a910b12fde1af86e697eb0da41b3871c97e7183c31c88a117e3082c4f44bef840a166a5f6c20b12ad152e385854a8033096c00c825e96eb014c12e487796ea0b4c43b4beb8b1a16aa5f4c639124d1d3e0248142800300043a747778856124a385c48f085212422a5c70b0eee145227bc4f70a952f9e1d1839f092113de23d84f7091d1cd639a81cc96eb0e8c5ba482785b208142c48afd0d251df6413877c97cb18643b4477d8012004c008877c97c703040824be18c22161c2cd48b188f6140c2474719801222c2380c7010e312f7e117810b061d2f762688bc697b711e45374ba780122e9a5ecc037006a04fa5dac5850b86166a3b9c45d0e1e1dca431c86317692f5e303866497ab21fc009800900221eba537c4cd01ae29ba5e9c3ab0b392f461d8859c979f140c284876e979b1c343b083d897971ac411c85c30b0a16aa5e4c0dd06320b925e3c5d70762))) (q (q (ReplayFast.packedGroup 6 0x19a2668c5850b7a16a2653c06904e93286033827498a706d4098404b81b2012c0a14c3d8aa61ba2608c6510b712fce0368158974f0554011815896e3009c1e84b6f8a2629b25b4c5d7194d08b6002800f04592d76211860b069e030c0b94b4d81c203543f242178446085c1d485b4900f201c5d34ae38dfa1bcc49145b78bd60f742db4abf85720af40ff4a41883e1e2c1d4803f0965282e008801307521e2c2ab84b309561394097499d89d226724e6c62316e1224610582d101920b92420c4910d1a16620bec597180a11ec248410f908205f4453810f113e1bf445288910be62d3441e863316d12246087889f02fa229c44a8a5519bd1e8e2c38c3c8243048407547a182521384258417d9822043e08783230fb607a4571410f82fa043c453417d82fa16ec2e985cf112a229423589cc82fb1e843ed817d09a6337a3d0c8410d570cd44f9417d908222643d180d5157e081c107883d0d2e226c3d0817d05c60b2c43a832916de0e6c1ba896c82fb1a5c44d80d502fa1aac44e47a191321e8444888970a0214a428c848f09262ea423e847b076e3282355c697113622643d08891112e1b645e1863d0c5222945d48a410aa222542718c53141622a41e983dd0d56228a55fc2e50d2e1a3c348889b0b36298c247484190821f6c06a881f04160c842ea82e906b2229c06a83210d2e20f444d896b0a022fcc36c4841903e210444a8abf11363344087c359021d2afe10585d501c227761d88abe9083082c1908841113e1be44538b5d13ba337a66ec65313811a2e4e3837b0d152d76420889f0df2229c2868cde93bb03845ae49978dfe1d6c1dd484189de07a444c87a319ba0d6441e88a70d2e226c07088410b06277423688a516221bcc45448418d2e226c27781e911321e8c28085290a3228045d4889d108218a445486f3114a11ac1cb8581037e19e44cb865507193386330837b0dcd337608788a719ba337e34b889a99bb082c19080e105d127364e6883c99b7082c1744cd9899614345544cd787ba319a66ac15b035e055a669c10f114d334634b88a6999f03341714ccd85c21a3c2ce4ccb840e1c1a664c2a30532188c1474c6983be31a2663c6511709330e197826c995b194433a4c69839e0272601c19b033210fc04147658c5e088457c82a300561a6c21d83cc8d171b24345876496d31b645b4867c82fb11e426988990f4629b4537850102fa227c36c8bc30c72229445085cf180604f440f810b022a21d419489b71991314e44c87a318a615fc2368b1098a722643d181c112da07a4629837b0fb621d44f5831d113a131c08a813d01aa1a6442d4b4d969a31a445386ef1152194c33d4c698c4219f25a6c8990f4611ac237889f0dea22a44ec8b4c96d322643d1846108d611bc5d4889f0dea22a44ec8b688c0b18142f98b3698c7076c4a74c538f4627045d98329103e0c9c42d832b0fb60c441bc86e9113206cc62988a718c6227c37e88a50cae196c32988a3013a172c0ef80ad0ffa035441e8bf303f5318e44c87a30aa615c44b686d90cbe2ea431e883c98a72ecc193885b15be078c608c6f9113d2ece1bc839294b3155c372468b8cae1b940df86e6821f1be444f86f7114a1bbc454810f0d16183c52c4b959886127252cc7a311320e5c4b6865b0cf215d4375497585962a8a345c60f11321e8c1af837906f6276443a896d08e22e5435486790b76192432986570dc6228c4b1868b1136051c42d8ae31126207c197839a912725a411c868f0b511a2e44c85230a2e2ea2087c6ef11521bdc45286f9113e22643d1810f11361a2c4518657138e27642388a5918c51a2e087889b0dde22a437b88a50df2227c44c87a30b4a25d4345831111262ecc32d896d07312ece44986eb11260c4444c87a3073207a44b685750fb62ecc33d831d0bea21d45c5c2490611224e18888990f460de41bd89d910ea25b418d831d062e207c3ed885b09d6018c07d815a8d171e8c44c86f9113e1bdc45286ef1152043c44d85a5112622745c5868b0aa6318c23889d90dcd1a2e087889b0dde22a437b88a50df2227c44c87a30dd60d7c1bc837b13b221d44b6847112c6160428084eb0daa1f6c3458a849717043c44d89750f46226437c889f0dee229437788a90b4a224c44e889507aa2e2c35286490b4e161434d88a0976722643d18a590cf222646294a598aa6145c3758cc30afd25d63d188990df2227c37b88a50dde22a4087889b09d211ac4ba857b0b06154c4b6865b18c525d637b88a50df2227c235810f113613a43d188990dde22a42918517161a2ea42c0865314b22b82449c55709ba12ac1f0846b0b022c342bd410f821e1bbc45486f7114a1be444f88930aa625d42358a590cf925d62ab889d08f212e435385590a8222544ba8a1111462b561ea849c92eb22643d1847113b22d1c04e4893821e1bbc45486f7114a1be444f88990f462ecc449847115a9224e44a84830dde22a437b88a50df2227c44c87a3142219ec4518b8b07c21924329865b0d4a25b42bf85810a02051c449885b12ea0d7c1bc887518222174272881f113a08e464d4c118d4a225426784830fb613c406b831d0966042c54382fa92eb25d44f584f09767043c37788a90dee229437c889f11321e8c2358bb30cf527c606b8a6c821f1bbc45486f7114a1be444f88990f4627c444a85f308d6) (ReplayFast.packedGroup 6 0x1c32229c21f1a89113610f80290545107610e8aa48837106c47b844d08a619e220dc41b083a2eec47d86ef08a3114447f4a03863631524f2c20b06260972464c3131651230605c82fc8cc70b5c08682fc8b7b0b4c5cf42a1991a26e41c9414b9576052a10cc90501ba1faa0a5c283173216f40a581f98c6a0a7a0a5c28303f223242de84190cc60db40a541f98b7a1064150800d13ca0a0c5cc821b1a7e2af414f829916ce183c31a82010432198c0a589b903be068406381f91116280c44341f99ab207e44358d01151507e65f6886f19ca21b20a5c2831732003414c821903f216f414f843316ce355c003800f19da0b0c4608c69016e06840a581048b7b0a0c5cc829f1aba16f2501cce7111116f64f280130c46183c5cc8283157a086c4938abb053216f4496820114050bfe07982ec85ef0bfc34282f69abb1bdc1504abb85062e644f282a115760a6410c8d5c9acf20a42ea89049acb0ec443d4d63876223826b0c479022a12826afc68f0d020be255fcc2701a21c0a389c6ff0e250a865cc828313ca0a8455f8d611aaa0a7a55fc9330c6e0a7a150cb99050627946af82a104322afa6afcd551a11355e4f2828317321a7c34b8d57157621e46af89331ac31bcc69f89369abf0a0c5cc89e50d3e355c55d8d5d90f234fc5a94b9997321cc255dc2471575355e6ab87309ab70a7c14c860f0402166a6abcb990506355c1008298928320cc4a0886e9aaf1a7c5cc8abf13ca0a0c10d8d570c1e0a7a6acc82f106633944184d578d2e34fc5a989331252339449745c797da222210dc21b0b8e0a8255fc28306922e644f28abf10f1171e31385c69733003403b89b8957f0a0c006821517320d3c55f81b70139355631e8629002521e614f863510f1171e31d80128b7b16f42e889250b8e249a2e8c5c30ba224b22dec82f106616f44184a9d80a22a726a9c19b033e02b40414b9f86ca2e7a6a8c0df119927960b589e48e77067403b8b1082fb037463c817d05c9177606d8c3a858b032c5db42418bb6014c2ee825d19ca167c5f782c5076a1c0c39d82409a9f21fc44586990dee22326a6c20105d934fe1b983489a6b0dbc1a6496f9a6a223243fc83b10fe078c442896f178634fa699c27d05312eb633d84330ce921fe43f88ed111e25bc41d8bc30dde223243fc96f10762f0c446879f10fe34cc43a896f10762f0c4468bad10b2031c1cd8d4b86222592699c1a100ee352a5d6c83b12de2f0c446879f10fe0e5c5d6819d00ee27646994bad907625bc5e1888d0f3e21fc0db8bad1a972c446994bad80ee2eb427e89631a6928462f08a109a93174c6a3c3b1099e21026a0c16b033934be31086d8990b194c375496f92de34cc64281e3072e35043cf887f0ca627646978b1c9a8b01f41514d43809e0502144c36f05120d22699c6ef111d34be311883a990b221437c896f911a14b429a8d330a422f5434c86951a5e22143cf887f0dea223c3298ce90c1a1b9c41d828513b225bc4b08c850ce9350628d852b17a934ce21e8d329a7f1be44464d3d84ce19d269dc27f053134e60b5834a9a6f18241a44d358df22212697cd2f0c6620ea697cd2f000a1e7c43f86d91a0a14845ea883b00fa0a7c1518281005a31a40cc8397036e05da697cd2f107534ce2908d318c422f52697c633178601f46828521053e0a1c5ea411f8e421cb408f4d2d8412080c383461f8c5a187c4734d2b86560c2a694c55709ca15f2693c219044a1f7a55dc215157534961898d0d85961ac411c82fc9a1318d431188e699ff0a1c31186510c19331e0b584fe997318cc42b4c7d866a018c0a843a3874631f2323c323153d02f606580bc8c83190420c864698fb1a3463e4ba386322e8a5e4c2cb179100d601a8cb899270e7c67f4315862a22e249fc6b3127d257601c895c971f0e8c64948938d62224a597cb2f171d325e3578c96996f0ca46864997873e265a64fc007193d317e2f08c5e82270e8c08949b599f226d2448c31f1121085e2f28216947318d451c4a9f859a2a7a05ec2d701792ff618c8cb693fb12e44fe472580761c9204dc09101352eae1928d089753179c66346378c522ff2312c6250c6d211e4238baa913322645d448ad887622b21f1c04307c50f8602183e09a4706840cd807d02ce1e0268ac8ff0012345260cc47b08fa1c3c60c4d2183fa094a60cc7630ede0f5c60c4cb9809e012465c4d1f84fe0d2268ec4f90acd17062c285c117a1346e143834e898304542608c0a996f08e465b4d198a2e148c0094d17876a083c2ce4d1591fe004c00887809a2718a436c444380ea0014017802505260d2c05b8443031205ca253c4a9094e100264bcc970941342e1268d0a9a230db41844d0f89660fd42574d0d872632341bb4d0b8bca16d2684c323103505f6103817c87bf010c1ef4d0784920dfc1844d058a6a1b62681c323063a2162680c82f10d60c4c4434a5381ae294a541c5c10b0a2a0a22dc45b07dd33fe1d783b512a533f61cd839306f631a2678c41919e133ee37386e5037e158a67cc03f00820c321c4c24907120c2267bc0bf0615310e62184a099eb1aec36a4c5390aa0d5441c40c38186314a679c22304e933c6211853899df10e41e84ced87220b0c6344ceb86da0e4a674c37b168d339e30b8ce58b0a16f42cd445188a611443724ce391160c544374cdf8c0e)) (q (ReplayFast.packedGroup 6 0x373c3cf82db0dca27ac670865d0cae0dcc4ec887510fe0d4c3fd4dcf8d2e32ec44683590ff5372634b890c99af138c66b4db193b21baa65dc4dd03c6149c5c34c5786f21ba2617cb2311012b262698c2e93bf1bdc48a49478a2e277a49cc65d0b7121fe29689470db21a542bf8467015e190c0d0819d193e2f8a33fc24111ae1a94354867f1b8a222233fc6a911ae09046e786a918ae19fc6e48ac88cff1aa462b88d704821a0c6d888810cfe32ec446467f98ae1aa412088d709b236c4440879f0d061a0433f868519c237541af837313b221d441d83530d2a1fec443887f18d201dc49c8b151ab6140413b873b02ba0d126eacce10d521e7c58b86830dd2158404e839703be29bc3fd4ac9959222026e9c5210a6a2f524bcc9790139315e62b86a50d5237244444dd18d4a1a9c4894c5791ae09043548c571b9f36c44424c578df21aa462b8dc98482235c6e2c37906520e4a6e0cb171b6309341bc832906112f4e5e989270ba6237a6cec16b1aa9356634b892e98af1a5c4464bd38bb2173c46d4451890611446ac48d78d461f3c5218a67048209341948d111152191c65b881684831a8c12088370d4e1aa4415881d06f227ac120882d0df2090441684d90d4620dc354881d06f21a9c41586a510621a0c34288351b461ba42ad877d11ae1a5c41480dd162a0b94660863d14bd235e12086951069090662b8d9d1b622f4c46b86a50d52051c1208379162e222444085570a2e35ee4ef865d0dc909060a389eb0481346637b890893bf148c26e8d19001200441d484aa84831a9c120890091af315c5e98db111ae0de41bd86a9162e1e7c2ab896d0afa13746bd48d798ae2f4c6ce8db111ae27ac4ef4d798dee249a4efc6a7122235e448048d793d6090635486a70d4a30f458b87b5116e244c4888da3041636a46b880d50192202c0f189df11ae09046d64bd39b62315c35186851256082c6e08bd30a4e29ec40b4dc18d4636c44958d7912192f4e35186a7123213745e942418c2e09025e9c5d504161a141728681018e2f4c24b4db18d52315c6d88d9d1b92051c6e089eb06f237126e0c6a71b82148c4804dc98d52315c6d88d9d1b920de41be837b162e1e7c2ab896d013a258c6e6c6f7111537266ce8c571b621a9c35289eb12261bdc6d64dc58d36220203cc0790341277e29184e913bd36c635186a71232290c5338d9d18ae1a6c48680dd028e371440b81e31b621f3c1bb8b530bc211c44b1867b0cfa1544328862d1a2937163428b069b63251462b4d9d98ae36746e286a70d5236c43548dc90aae1a5c4f5837906fa0dec44388810f3e2da44b6809d10f611b46e5c4e30b01372635386851222082c34b8a3d1201371662b8d9d0d461a1449b892b04161a5c51e890c9b3b37146ce4dc786a620526e2c6a90d4e1a546d84dc18d4e1a9458b891306f2270461e865d1b5136c64468c1d122d36a6004801100261e2a6cec6a31b231a5449b4d5580220024009880098af36746aa8d9101ba1aa43528db10d06315a6c8c0dd0d461a0c62b89229aab36746d48d55090636426aacda91b3a03746aa8d71125135566d48dc11b3a134c06e86a90d4e1a0c3428d711222221c1bc89c10dd219742ad82e5162a330428086d90c7a355400880090f0936a66d48695124136a66e086a91b8a1a546d44dc58d4a370e34a892e9b5336a44464dc19b3a037435189370d2a35c44954dbf8df2242a6dec647113d36ee2ef85d511b536e61aa82e09b5736d44974d9d9b3a36ac48186a5120e1aa44408da71b6f1bf44844db58df224726d9c87f111536b63538b171b4e24526d5cdab1b3a1aa43528dad1b6324744428da71b5f1bdc48f43a78022004c1d34dad8df236ae6ce86a90d4a1a5c490888d125e36a66cf8da78cae27026d2c011002600243c44da38cba27026d0c0d50fed367e37e89329b3b1a8c48686a31246366e34b8d998df224da6cbc5e707ba2ab26cac65714b1364e32b85e70ce5364635289071af224926c7c3c7092d1d9e00987669b1b177c2ed88de9b170e2c37486e70ac2362632d809c9b0f0f842554d8592522da44854d83924614b440b4d818cae16ca660cb2b1031106e66084aa8543106c150414b8836052a6aac41b1aa921e620d887899fb106c67e473b88361cea68cc41b1a31086e20d821a9417106c5054cb7883632da654c41b195131a620d8c688d17106c3454a0988362822004c41b0011004620d80109723106c5c840138836004a1bbc41b06ed0e2e20d838a9623106c58849ed883627b24ecc41b13b12c3620d8b0c93a7106c4e949b5883626d24b6c41b12d9273e20d89ce93b7106c4ed438188360e024dcc41b1371217620d885c813b106c04e49478836251a6bfc1bf037612ba6bec199034213ec0bb4d7b903a221c4408d7981ba35c26bbc07f05322d9c01681a09aeb087c13780270046125a6b9c0b304e535c63428b049adf042c4ea4d6d884614746ac4d6b97d2215431789329ad324bc42a8cff126535761e284969ab3242c40a85310a3e239a228c5330a3a14bc403441b883611426abc31d15093546387876288371bcc20d48ad915a0a8a6a2c11506293406063896499db0d6438b4ce592ba0bf25cfc0e117d92e660ed8390965335441744abb81a20b8a47fc58903ed23ee0fe825091ef14b436c471781aa0ba202bc0570e2e) (ReplayFast.packedGroup 6 0x8044df4e65840225aa1e6c43b0799398e34c886e9cc3052c41d477187861dc24e5c3330be6272a72fcd6911cd30ce2828c329cbb0ec472dc4cf0ba62d7c16f884094cb183c57e8a649cb31bbc4944e578016000c3d949cb80d2272a72ac2f905f608f411d8a8c9ca7032405d813c9ca30b4c54247718c5a168a22ec71b0ee21172727c23304b932d608a8cb49c9b03fc0d04e4b8c6a19f2693cd2710a939261e78496996b32d45424d8f81f2363a08dc709023523de31988f680a301340284e478a62147c6fd4e458b9216fc46d403b807600e42d54e0b8c3616626fcc1a50176047a6fbc6951bdf1a64435494388f2250a221c41708852afe0718abe860f13241834b5f8ba62d7a4b5c32312d530663588df6880b17ac2024a05886210cc36c49438d06306235fc6b31bdd110e04884428d6b1ad435f44ed89da281225ec6af09791e8e1948942874b0e943d14d238296348a6fbc5c31bf137763598df6880b139c2024d458d66351218ac079062912de35784b6948700ec5214a838d5e2a0a6b6c32b1bb931f60f28c7c917301e445c4b0b80f22c2a3d3c0f30f4d35ae2b48e0a9a13163c6b548fb890635b217fc33105fd18ae3198d088c3f18ac30f43cf88760f3a15bc2b711f5390e16882e2825b00fc096809c9c8331ac17d4e3f8216054a35fc6bd0d7e152e344854a9c73052c71c4bdf97be050271ec63b0c4e218a339c60f0ce51d9e00880090ecd29de2948a769c7718f45ea4e27902a03b47134e39833606840b3807d002908fe0fa823e9c6f0e7c1d285989c6b014c12f4e33891e1a342d44ca18be6328404e4e3180c6056a3d3c0e70f4d38be1d083a50b4d12de23c84b715a929862118a609c5b188c6aa4e2b8042124a713ce2710290f3601583cc823f00dc08f474f81b61d3a562c229158938a6317867c9c4f03f43ef4e258bd219a2711c0530bbe0982710cb67087e2d0c70fc2bb03f5152e2a58a8e9c3b175c1834e1b857619a270cc6310db1385e3a6835c92ab081c4aa4775808a09ba28ac7070eea145270ac629050e0a6a6a0c5211a81384e1db84929c2322c44a94e0f8a6a14846eb4e0d8dde1fc255dc2d11575382e26c8b2d0fc9382607480f70f01381e7038aca80a301444ae4e078ebe0f62702c215048e09ba4ffc5d313fd380e199821d05fd29fe2df8a7e9c03132c2e98306982b038c63c4b9581a2305225ec4bd0b9a0f545ca4dfd869237f41a74dff8792168a5dbc0d1176d37f60db8172895b049c2564dfb82ce346c0084df984722e326f6c20d1bd937de11c8a829beb00dc01c82f6879f00ac1e74df39aa20f626f8c3b7161210b42cf4bcd82d62f326f7c2f905f6045c4ae4ded8772167258bc84f0762210a075c0eb01f20ea2502c0690be628144eb89bc86ff2c5c1bf4de7878a17b41ff4de18c1e32926e9c42b132d374624080b90941370610a826a9b471bbc4974bd18b0a2f426bdc6ef106935c62908d549a430adc6904d318dde242a08dc72d0235333e286840284a714d468a41fd83fa094a638c3d51005307601e8dc083fb0c3c0fe8348979b14840cd4b579afa06dc0cc4253861e0d2415b82529653043c45047a781e21e9a1bfcd2d06fd2c5e1688cce9487111c5e649d38dde21c21cac6ef10290dfe59482e0860f0ec459f8a4e8483093c1bf830e80f301e46e886a50d52222412087ed0252290c1bc8d2a80f31aa41208079060e0e543ec86ab10390e566f38307183a0e546f386a704821f9c4b7c3790e0b284c4e94395860e01e46f386a704821f4c382882a860f1aa4183839512dd27ee1f589fb00a90e5603c8de70d520c1c58b881d110a0e5437e888a9367378437443958cae17a45d68dd91a6219d2183cde700f21aa41208d711b460de46d38129060e20cc37e882c80f3379c353839500f226cc1bc8da713d6277c48b49b380f2379c1ca86a904822c5c3ec888d0aae13940f48b87028e22046388d7a872b1aa403c896f0d4e01e46f682411ba6379c1bc832b16ae04a44d983949bdb243c37c89169ba71fa46d6c6f90fe1368e3538dad0dfa243a6b8c7d90fd2369c43fc6fd0fdd01e66f68de719c20c8412b86a90d0201e46f58695110e17541058697110235c407087fb10fe166c43d860f07ba1b646e98b9311f624e203ccded1bce338419086a904821f641bc8da30dd219fc2b08dd70d2e1a545b287eb013a35c40638b4d0fa231a429a80789baf00240098dd69bdb379c3538241162e1f9c6f5c32b176537a6232857a9bcf299c35182410fe61f3c35389190252379c4d9c32b03a6093c4d94de78d4609043f98b5b14cd37965a98936860f0cb412683069bc711bc3644de18ac20272376c55b0dd9377e1e6807f086e06820e9c1e503a602726eec12913a9376e2f486749bb3156c3724dd780221eca6eac0090022004c3c24cc7964a331a505c0091415274e19689d28e0b04a42728557095d07660ec870493a733e41c589d29b9f0d7c32485410dd530be0328c2e9b83019404e4c2f83b2056a46bc05d02ae00b4135487f8d020ec42eb859c84830c8c120467f8ab61ba2120c67f0d4a1aa446b82411ba2307444442418cfe235c3548241026e1a146e0855718ae21fc61786a90482235c33f81371b82155c62b887f0d0a32ec55187fa90ff155c62b887f111a0d541ac887515d21fea43fc55718ae)))) (q (q (q (ReplayFast.packedGroup 6 0x19d44838da50c16399414d47898e0a0eb401a886d0f12228c1a98355102224bc4288c6317861fb42808533120e03745274789806a21b43e18705075a135447988c30f820ce464b87ed195220443c4890701ba0ec42648a4f172a332c2858e168f131e244284ca98f86325c3f683ad0df2294c0d6892e992f0cd45f94a43866a17cc3828569006a21b41c78a430132325c4518355125e21445e186330a4214d433a86551b49325e69c834905120aec5d68da494871f0c382803510da31a440886f906a624bc42888a30c66362404d809c936727644d94a1d8c8e2042382ca1d0fda1be44978705111200d443686971456241a50ec6f512621f0c19a8393073607944ec47898f861e242a48d350c6a188c0b58da48f13052c50e878902ce03bc723819a943b114c72186350c46147c6d2470586520e6c50e88110e0a1fb4194803510da191c67588a2943b0ca43e18ca88ed711bc04985f30cf6337c6c447058e0a0de472647058e0a393202ec05d19e51cde03b807d137231dc3c4454998d234d413f8187053d14ee317885088bb0b341a143ad924a1be46e142358a6607365e18850835b1a5c4834141804a02da01ac03514390266049809903d9047e314885081a71bf44964035806a0b6c74140358ed60cc43f6811f122600d44088b6f1b0d00d629d88890ed60cbc19887ed1a86047c48989450ad220c4188835f022a23cc46187c30f8211746ab82f7127e0b5c169823511460dcc4dc8931013e1524521872112ba00d40d687370282034c0e6411f823e298464b411f8a762224451811f06be0d944f58930823f14ec44488a305a612646a186f7125a1dac2b486a9065e20c419887ed062223cc3e187c10dde24c44b983e111ba25fc74a8053120e301c51b82fb05f204344f589d9013e047c1d64d438ed61bdc49683310fda131c48984db11ba1f0c4b98c96961b071c6a141c38222070c09e4a6186e627aa4b9cdcb161a25ca3b5c76b05b63a0c5308d878d3e241a650c1e30735298653088110726325c3e1837b18d20e6a530cca109a614ec444839306be23cc28980d71b0e20c42ea8a61013e3a2a6c3cca101ae144c269853b11120c74354839306be298424784930d220ec417c88dd045e019c4d2885099430b6c3f68e8313e636d2530c7c313b2325a50ec6991b551dae16d8df68a770c9c3e18bb312621bd448e8393182e0dd44b6430b8a262802096c30b025a14ec1c881eb0ed6287450c834914c205cc4c8828d082e361c65082a29c9b1bd4498467f8c4618d433f8da498eb027403b8c7512c1390e03e8e4c9c231bcc4984dff86b2256a656cd350339325e3778930956b0b346dc4725863a1a942e483d5192d151606d8a50897b179c656411f8e4a08e408f44578bbe1a9c11c83d5097a3a7455a85ad0a8a1a3c2c6858b1abe0bf415a811708ad324e1af88b894f30324721432d897239c20abc5cf06460374266896b041e081c74383b7176e3842075c06909c20cb409487a1138603ac0ab443b8be237fa1e8c4fd14f100ae015843b07a1263e03c82cd0d821a4a091c1230961115e54e898f0e3a115c381804d07d92fce1cd839303ca26e25d3cba717e511fe21884728227120423f81131926382a756c2fd05f2069c08e4e9793b23a5c58e43c19cfe0b821d3c3c707820e9a6e3cead15be371a756c87106ae1fe2755c6e71d530ae43064e358aae310270ecdd30b3932c608a84790942208417e8a85046208e411a81ab14860f640278cb10ebd33961698c0719c92f1e2eb85dd1c3a2f1c0658e8e9743036c5d04dcf8b9a38d25a3c9ed168e1ba40dc834a992f045422e8c971b9e128a332c3490cca1b9a68fc46f0cf5321e1b78d1e987b281c6438c3c9d4f0a1c14f4d3598d209fc69a4ea58cda2892321c4170846190a751c417084619122a3c4b908f237cc2a3876912a61d8408b83d9094137ce25c847913fa127408b8df29b8309146e04e298bde38a2264c3b10992174c52880d101c63a3c1834ea1804e09d274fc5e9155904c60d781309d3b1a9c1ea85c90b553a6e2ab8e951882251c4b98d9507c118b6316867c9d33185c4824c9f8126327a5c3c4dd170d3a5e37189629d2b13746334ccb841e332a749c699126d03f607e80ed0f013a461698d56972329dc61e86e917222642747c5090a06122c7354e8d8a56146c2124ca1994218fa745c5dd171e123a0cfc19f015a066a744c637177618844294e8781ba05f44204e858ab612ba6c3c4f31b0d3a0e497869910d937de492869d10d930366fb8c0d10e13a062808bc310992d1e04e89ed168d2dbe06b8b6e9b1311bc51d438b87163622687c4b31a1e0f822a5c6c30d8a152a6b2cd65110d384e2848e129cff0b2c1668874996b256c44548f19aaa188448f46258c4a23c4310892688bb1acc65a43eb8abe1ba21d6c3eb07da0eb422e4dcb88d6155c6e5438191461f0c1c088509cfb027c02c430987060c22728ce51114d2ffe5ff84f10af9199630582bb0cc939ee73686e89cf311ec2474e77902a14ac4904d279a4e0bb2725c4691c9539d62248e728f6b23a43da4e73888e2f944744d898dd21b9c2ac8d889ce31a9c5f2499189fa2642737c0c701fa28043c548b78d721a4a3dac8b70f6a263a736c541104109ee13d88fe9cd70e942ce4e6980ce02da659cc33074a167465985989ccf) (ReplayFast.packedGroup 6 0x1bbc3e388f70f950d8e1b1879903c6025400680030016109453b807f0f960674377817711da1e021b1c79903c60a5c063830d0d52010c020800d0006002c68987cb0dde1bdc3c087c712720e5c329803506e60e6c52c899b06221edc16988dd12ca1e6a14bc08f00060a5c20c83630f96344c6284363852e108c006800300161bbc3c0809500160e5c0cd837302ed0a5e18686a9012a0034001800b0f321fb44cd82d3033605741e88177052e1f2c37786bb0dee1e043e38a41072e24b41af839b006a23741a083550f350a5e3cc819b012a002c3f683d10afe35f418682ef011e010401e803f11ee1b6434c8889052e27841b1839b04de0cda135c041007a0cd4135492d8cae281a492c5ef0cf924763d48bfd0f29244e2828e78920f031c04b8095011e00f401f80e101aa267c3c784eb135923ce1a9894c91bb0c34006831106620cbc72b8c890f29230e01e803f09ca07a41988158914700f401f84e51359222621a847490db010c01f847909661eda3d3c1db007a003401f879b0f4e214619881509063096c050825c8fdb06840cd807f02d610923cfc05316ed171e06c8c788a7718a43cc43ad8a5e1092186c79f008200fc1d6878f06560c321d6c79f0b8e1fb429d83ad008200fc418879506520c32418c00d0016000c3c9879b064603741668695160a1efa408c6950f7d1fb634b85c68f831bcc3e3878997861e622e3c79f001a000c00587cb0dde1e041bc8b648a771e7c1938cf8875b1e7c04b8095011e010401f8ac706da0c3a0e6ca850f6e32ec5aa41ad80260a3a08fc3591625026e06083d0806b026c48e8851035a24bc53b803517861b644968629118500d608f809b123a06b449786ab10621a544928697120e00d4436852d102203844f9832b0b8d06b6428809b123a00d443687c30dde1bdc498892d035a051c48385170a463694329862315c22c746d841ad8dde24c43e181ad13b207320d6c1ad10a21bdc49686ef1262026c48e811f03d21f0c23889631632154c6d2863500f63a5c05b814f073107360e68907013624743778931023e07a46948913006a21b44a288110717038418541ad8dee24b437789310136247408f81e90f8606b20e6c6f7125a1bbc498809b123a047c0f487c309d606b60d68b9719d202720d6c5590af9062e37386e90316285c1a4418b801e26441a5411f831624b408f86f7125d047e08f81ac8317047c483809b123a062c0e681e310220e2c4448d59006a21b416587ed01aa1e24583438b813624740c581cd03c620443e1896d006a21b43f68647114627bc428418b831624c408f8907013624742928da2839b0e5c04d891d023e241c0c58931039a1374636857d0aa236946978da2839b0d7c3f6809b123a047c483899d006a21b43c487c3122607344b1837713720e2a0e6c913075a23741af87ed0316026c48e803510da1e243e181bf0ace108c0e6809d08e22c7433d8cc511120ca429d85f4875b0d7c3f6803510da1e241b78375071739fc5428888839b0b04334418b8136247408f8907006a21b43c487ed03160d7c1b983791cfe222474d8a851225062e04d891d006a21b43c487ed0f860e5c0e0896d03d6078c32d88110dd603542ab8913098e04f408a838b1111047e42887ed0136247401a886d0f120374269811f125e2bcc40881e312ca228c0a384830f860eb40c5411f8f82047c0e6809b123a24b44288a771187369461e8e108d6b121434986bd0d6a254c0bd80bc823f1f0408f86d88f83026c48e87ed09a600d443680dd0f1223cc46187c10a0214a428c8da50bf21a5449289559512124c73c8bb7041e25524b3c5d51512298c4f448dd813624743e188dd11460e6c1c981eb1371237601a886d0fda026c48e8ca11439062e0d0818b19591e263f68035064621b239bc06902520a344db81d28e0b0dcc33246f1866e104e1b68348875b052c3e1873684eb01a419a82748703332c3a6428d89ce2b5a0c5c10301a603040c58105005a104c1cb40d3830a34d204dc09b01a508d64dc8c8712f1026e01a886d0e0a20c4190809b114608d4408803510da0d4c16683ad0e0a259c4184235806a21b404d88a3059a0eb4382883104160c8411a8db9125d08d63828831075a00d443683210136228c166820b11e61f0c3e08235120e132446e885105ca03743f681db03b20e5c4ec8e4c8137026c47689310e0a20c414688dd006a21b41d6820b11e61f0426489070d2e1bc4497409b8f86026c15081db03be0e02146c7c30e0a026c146878913720e4c1c0c09b06721c1401a8381066d1e2601a81df0ed70e6c1cb836d066d0a3604d87c3051a214233fc9b912f10a360ed81d913720e5a04dc811006a21b41d687051062082c3e1809b12620a346758bf311121fb4165831314f50a3601a886d075a1c14418820b051a1fb4377892f0d2e241c286896a851b00d443683ad0e0a20c4105832b11121be4497895701c206b204dc705075a163c2b48373072e00d43e18b471a7e0d2c04d8ce90dce1ba4056860b09fa26442b1800f045a0a3433f82a28e0b15a43e1878911ba17cc38288a30ed61be449788510d2e2f0c3198cf11b1219d46438b470cd11dae3e1870511461e2446e82a114860e5c476876b13711c163c488dd0be61c1401a886d06a60d54408892f10a2318c5e186330fda140429985210a6a)) (q (ReplayFast.packedGroup 6 0x125c4c88185072d15ce1b986370ae60e5a31bc8dd136213f448f86370d2e1a6c32046378c6e241e37c893291bb237443786991a7e2474483869d0c81241e13f8906923b2bfc49948dd92122374409891d12662ba457f491d86e631dc42980030e6218dc00a816b0a4201f465648dd86e62474445817901c22c6c1ac893310a62fa4496891517da20cc1c988dd0a1a247c6438906925b0dcc4d7818b0ab618da48ecd37143224744998c5709fa2eea48ec85313de2bfc483c00312da23b246ec33513e21fba461c31312b5228e1eb8bea90db177448982c512a5217674c89088887000c218843d00fa05940c48d770546252413f84430139214643a8e610ff520466d987fa8fdb137c25547cf81aa302a20dc41b09611ece53184928f271ecc26986970f251f2e32d837b0dd51c1654786d4806b24b401a45a58b4a1c123e3c5a51c3504b62d2812c897b12f401a47c39d3e00d2332c5a50cc91f066c080348f7f16945eb47bb8b4a343a3dbca7100691eb668580348f53381401a41fd8b4a07f2120c24100691e9e4c580348f4b335c01a47a39bc600d23cdcddb00691e6659880348f2b364c01a478f9b2e00d23c4cd9500691e1e6d38034880b101401a476d8f4600d23b2c5a51a4117462d285d08d9333fc01a468b942200d22dbc5b7006919a66088034842f085c01a466199c200d232ec765006919665c280348caf2ea401a4651938e00d22fac68b006917ae62f80348bd3282401a45e7967a00d22f2cb930069178e5ce80348bc32ae401a45b996f600d22dac5a512fd16ce57c80348b631b2401a45af955a00d229dc9c50069093e12780348497092c01a451d8b5e00d2123c24700690f761ee803488ff196401a44758cc200d2227c65d006910963288034849b093401a43e38b4a21721f0c5e900690eb62f28034861b17ac01a43078b4a17d2145c5e3006909ae2f3803484ab169422741cd8b4a095204bc5b9006902562d98034811f16d401a40438b6200d2020c657006900fe2d283e2807b169433440338b4a0f82006c5e10069002e1b986e680070034001800b00661f2c37786f90f021eec0208501007e010c21285230f26051c01e879b14021edc4618557012a21b42474043808200cc3e586f70f8e1be43dd800d0006002c37787810ca6010c33c856f1881010e01987cb0dee1f1c3118798807f002c020850100661f2c37c87bb001a000c28b84f90f262904500803d80661f2c02081470f361be43dd8003001600340e68787007a00fc06380d70f1e07a4428404180661f2c37b87c70df21eec006800300161bbc3c08043008209ac04789390cae24b433c84650849023e01e804100160034001808f0eda00cc3e5830d0d520a2c04b879b134a1e5437b87c704d61be43dd803504720c1c3db83ad0d1e16a474e86490f5211ac33c43ad811e0c34354803d0082002c00680030eda025c3cd89a50f2a0c1c3db803512d223741b1c35f07250a2e01987cb0dee1f1c005800d000609ac37787810b760a2c59e87c2860f00d401987cb0df21eec006800300161bbc3c0830d14c227ac4cd829786be30da145c0330f961bdc3e386f90f7616ec2e489a70f5109ae3cc80330f961bdc3e386f90f760034001800b0dde1e040e68787061a010401e86230c6a18bc21287bf0aa624b45208035012e1e6c4d2879504722a0c3d48b2708d6395c2bd84e916de1e4a04bc0330f961be43dd8003001600340e68787061a0c5c1ac890712b5025601987cb0df21eec006800300161bbc3c08043096a319c56e408f80661f2c37c87bb061a0c4418e89f30f1d00ce047853b0db21a64006800b000602543dd85250f26140404785f9039a1e1c18687a50f5a00cc3cd8107062e241c20187b71146395c26989551021025604781cd0ad21a5c678408f801a000c005828b012a200437e808f0f8d025628c85290849023e1358425001a002c001828b052e1e4c28c88010dea1e0404a81cd142a1e1c1868097011e1a643cd82cb062e0384171835313622b1a135c00d0016000c14582970f261404218843d0a5220041b1867d075a1e542f785f30f7e1ea41d88003001600340e687871342035c183878f040209aa1d6c003001600340e68787061a1a6434a879b173e1efa1b1c5bb0cf90a5e28e83ac85170a2c3e087ce8517000c005800d039a1e1c1868097012a023c3c487c70dfa1eec34c879b062e1a5c3c9894d06a62b1c3b68373172226c20e6c00d0006002c0e688010df21bf437a87cb0f8e1e041b1878f05160a5c3c4428b812e023c021800d007e108c3108d2f0ca618343738cfb06e612c4273828b08fe2c621b1c00d0006002c0e688010df21f2c34b879309961bf43e3830d0f4a1eb4019831d0f12140414b85f90d321a543cd87bf01ba255214bc5210a6a10920e6c1cd0a56023c0018e8d0a5a1f2c006800b0dde1e0437b87c70a4e1e4c0a3879b0f4e395c14b80830ca629643db81e30a020c3404a88211cde15046be837319090a5e3298a590f6e010c0208939006a0c3401e8b19134a11ac48e41cd811e0034001800b03c60a5c3cc8363082e1fb43c085530afa15fc0e687c708ea1bdc27484ef0f961a6408241cd80160d8c001800d0f321fb43c08553148212640f1857d052e0c345e183970f960d7c1b9839b13360c440a682d31cae07345ff47ed8de6) (ReplayFast.packedGroup 6 0x92405f830502020e44226802902620a640968a928007000c43480e9165a1a7c48140e98192213418889b7083a269407b80e91002090c0e9839a800712d4064800312060c8c18b87e9110a06bc075893d007e03241888069024221346e084ed100203e41e38d8f13d611dc20041af896a06bc3b6893c835f09340648311025229a44e188d71001000e24180c9062e2cb40018884819302646d7809908ba227c4268a0708ba227c064880d142e0cbc19a81af10d1285e50b80930c6e117444f80c9101a21344f087e90c8e21a41cd800f015a332250bc63708ba227c064880d11ba257c43481af142b0cd44f0497599d2262a21ac43508e518de4ec892288bb1174434832f01321bbc491849b86e60e4a22ec97f1336221404c80c9101a0d644ba87e88193032444f80991b5e098e04c81ff11da28420ffc84d0a9225b431a86231b39032604c8daf13b2248c42681ff072e24e43e5809907260cbc4348355128a221435481cf05a61aec63187e902f222ec3dc8c0704c609dc140845d0936243c2b1811512b613d417e80d90192198411d815e893721342ad8d55138a099c51c4263909a07fc1cb8939048a246c4ec89230cb61f2c4a2888507261aa404c82d30d7616e416185bf0b0a08bc13186930b560bf451c829b0936188c487855b1aa90916110862f0bde0a6c15d867483ff285404c824503fe18dc4344a1581320914426829900ee2374508c6ef124509161af8945110a0b4c04c86bb04ee0ae449c839b065e21a41aa833e83ff2134197821d083a05e46158a1107220a640ff8077045e091446e88850b7a248a508c939032234ca31bc2011569067e0cf8637033519961c18664941317cc6534a078402087455a886893e708bc66149ed8a261c124e7cce9139e062a007c007001e2a9434f810093d7079471849e187360e4c0f288dc93b70d7c1b9896905a6227a4ecc6ef01311db618680690ed9273e49c88ec938f0ad432749c598ca196c5d68d54924333a404e47c1801a1f02092c125174d026649080990d3221a2091c3dd024526e602086e4936f1a7c0348b3b12050fae46e83eb013925fe1948cea92ab109430648f187c21884468c4250ce9181603181588133026434b8920838f050c09f81c7151903ae07580330f411226166835305c106be32387e88133026444284890646240c06e88d11515026604c882d09120c8c48184d301ba24840d7891f0bb62344302863891a3026441689b9124118e652f8a888c0b183c5f8891b0c7221320d7c82d0646240c26980dd0cd626e44e38a89101a0b9428082cd0db2227c31888d111e102662448903124202643028885128a0ca44068ceb1b7904be09781bb035e0e5a302c32301ba134c30247a987c60d2a302c7b9117623ac4ab82010d2a246c4268bc30c66140414d895509262a3c13b85870762165c30288d88133122419189031242247c4db888515c602641af837d11ba0dec1b98c91113e027c165832309a6037403c87b9117623ac1a98695109a203448d85cf1d0e255c60a83b10402395446c897f061a019c3d44099813239ec4874099864603744ad89570402095c09b86e70dd2156c4e283970cbe02646aa8a7510992716165832309a603743dc88bb11d60e5c0e08695123605f44ab8c15153204f472e8207022a0434487870313161c5473e49b7923e371457144898fd2122441689b7110a0cd449dcb5b07260dd40e94003866a24ec0018b3a936f0cd4631880d136e2c6c48149b786a625ac44f4489924226dc244891e937b0cac5c4448984ae1fa434a8b9b123626e41908903138a24ec4de80e1091220324deca8b05ca22141668d6d113d12264dc891b04ae2e6c4de80c70912110465289bf0c1e195c6b886d8938b0c844dc89bd0f7222ec47589c7101a271430786210c622fbc2cf859b13d2355400f83b70b0e034427a8952938f26e40708e81151127164dc86d90a022a240718d050db214846aa87e903b60f944dc87b911d60e6c195888500ae12f24dec8d916760ec45af8a6514a126de49089b71373082c34a891a936f19ac3f4890312421bcc491832105b626dc44f82cd05ca213406380e10d2a20340ed8441137235542908ab3125926e612b8629072e237403b8961045a2d5a4dbc3731bd622144ab80c701c220340ed8441179a35542d287989367042c45c49b18296152400a80ef1c71174616d858f128220cc5e4883306260b6c2c78941151620cc2e882db0b1e25045e880e31066174416d858f128223d43e2805784720c4c165807905fa23240d38a2513ca0aa40508056933f061434b8736933b003c141814b1bf91cde5a98932830b0614452400380061cda069c00301a508d600182348543000c150467f800619fa4cdc003192d262e00189b28a93000c2a44973800625ca096c003025925fe0018c7492f3000c656496d800634d21d3c003074d25ae0018bf289db000c27641d38006074a4b1c0031b1525260018cfc8e77000c39d4945800632da49cc00318d117d600185f49263000c59745e9800617a220fc003083d24be00189bc8843000c2104415800610521bbc00306ed24b60018b10923b000c4f648dd80062762320c00312d918de00189ce8ae7000c4ed43e3800626e20c9c00307c50276001809c830b0dcc374837311ba26c40c984fd177210f421c85731706))) (q (q (ReplayFast.packedGroup 6 0x1e241ef85ae81d7092426780eb11c909261318447088a1a5447785d307d20ec4084c69711c903a637a80e911fa00d4412805507c21be447c85e70c662112026c5d316c100d6223844500f2177c06487e3078e0fb41f48045009a00d447283b11cea23bc1248695064223e413188fd02122ad41f3ca61112d04262ab84e5064201e412c84af021604a4550887c806b01e419088af08161eac2248447090603ac47e83e7000613ac01a849d09461a44240810b086a082c1018108886b0b9406389ac87f31a5c47c43e78d2e03e21e3c445088e03243f184b509aa130c267800311ca00d447e80eb8d2e098a01ac05511d2155c257812911d2155c257812701d623d401a8e351416251c6f440eb8dee23e40f480ea8193177c064410982120efa02ac05500061be41e388f881f31be447c40e98dfa23d202ac0e90b0a23bc21a88f500aa26a4422405581d2161447783e711fa10d447a80f907f21634346868f115e021c3d584490896111c22280790066234c2e4809911d23a5447284cf05c216b41718b2315760fb400e870304b21c5402a40f9908a1134402835901f1113647b88f906aa2ba444b443581d21614477869507fb1bdc47c43f987ce23f41908323062e20943f1896f10f90f9e13183c781d21614182c69511dd0a8637988f481d301e407488ef0b7e01c2074c07901d223d42e2807081d714945c340e981d2209403c80710b92234c075869504c71bbc47c40eb80f223f412480eb0fc61a6c47284d312e639d2124c0030df203e634a88f881d717bc277806918e6269c2d0827481d301e42e580708193136c614409989862b52038c4470896169a001c003105a03e448d80710d3e21a410580eb01d2247c06480990dde248c328878706e6227c73f8db88487082c67641ff814a1d2416440eb81d603e634d807081d703ac01988d912361614001882d0b860264074891f00e2032447588bb0f721a9418380f910d2082c5da8d170b3a183c30d861503fe2214121825d046619d433e86490b4e0f5448787a10fd222444a984f5142203a448f865312c611a46aa4243800620b4064891b01d6236407c88690416170c2c2859d03fe221402981210fd107fe51183e7179503ae48d80e9123e01c404c80eb0d3e21a4121835906aa203444f81ff06da0e5a121c1210fd2090c44f8003105a0264064820b1569090e074891f000620b4064836d07260e5c19381ff10d220341058716835f33a40e94121865624ea075c91b00e2221407581210d3e21a20c1c6491831048609b8003105a0f9447587b90416170c4df8957003e015a075c91b01f203ac43440f98d3e01c2075c885000620b404c82db066e047c0648003105a20344a482a10242248a038c07101d2247a038c0f901d601c44068903109a02640ed818310d218dc0a3804111da0e5c46e873b1566039c1e886e4830720340ed813186620e6a090cc55113d03e607580710c6e203407c88850192000c41681db13b60e5a07cc1db137903ae0758071101a026407c89390cc2284207cc903165a03e444f80710fd22034001882d11d622ec4ec892312920e5c1af837911ba221419b809f0d520b4c34e891b173617745d140f980e2098c40640eb8132284448180c90fd2000c41686a5165a01c4406809911d61ee44a48121110a276c11c80f9072e1a3c07581c105fa143c282874f021a29aa090c0c901320c9c1bc8869072e03744b281ff113d03e648187e90192000c41685cb0d4a2134038880d13b608e41cb85ab0b5224e40ff83d30c921f2c44f854105a6208417e890f02161bb42588c65138a355427983fd07f218d45a18c0881d71a342c28b1512361a7443440718132240c001882d0a2603ac434807106ae227c4ec892300e60dcc3f48b2d0ca20e4c06b86a50b960c9c4428239001619247194071920603ac43480710fd20264377892300e70cc44f040718132144c0bc884d01ae1bbc49180f900e6080403880410016227c35d86d50c1e04c4151407180e6080404c851301ae2134269812100e20a8c307870480e71a7448d80990a26032406b817901f216ec500890f09a61bbc4918003105a23ac45d8a51076e0ee41d888d90f1e04845178c0112261854380807282630264377892300e2048413580410cf202bc21a4121819202643778923000620b40c181c1182e0e5c4ed888481f3134c42680f9044e18bc6308985115903e604c86ef12462134001882d11d622ec3dc891b1736280448780f90082179c6ec8bad1c5903e6352858509261c14215860f0c2a21b433a823316d503ae04c89030a260d6407080eb0fd2032407bc4d3154d03ae04c8359019203ac4a6888481d702641ac80e10a26032407580f70bda2cec55340f7909a03ac31789d90cea248c32d81d3137903ae04c835901c20324001882d19b6246a064c311000620b4192831b0fd224ec442400f86ee0e4a001c0c90006203400787e9063a2514442400f8006318c406400381322844007896f000503a637b80988007003c00180c9109a0264442831710d2107406380fb1206144c34e891b149a23644e58dae801f03243f4800f063a2212007c7e902f20324188884d01320c8c434821d083a003c0748023100202fc07540e98132213406487e9064621a4188869f043a05e4007869d083a1b1c4d280e901d730b450840e9849a) (ReplayFast.packedGroup 6 0x1cea3f4cdc90fc70c9449a84d310ae18cc34a892b0d3221cc06e820b0c711ee60f583968f6b0a14314829a8f5b18a471d41c788be145c5ea4035806a071a02bc03500ad1ad601a86b488af00d422b4113806a044a2a3c0350a8d184601a861082af00d40ab457d806a15f23d5c035178d152e01a854a8f4b00d474747a1806a32ca3cfc03512a51e3e01a8e6a8af300d42bc4789806a37e2028c03500a10e9601a83a48d7f00d435f4787806a250a0bec03502f91dbe01a8bce8edb00d44ae4769806a2e3a393c0350e4d1d6601a8c0486c300d41b04735806a1cd23a4c03517451cbe01a8bf48c3b00d430e4721806a3082208c03508211c7601a872e8e3700d43b74711806a1c42386c0350e411bb601a871c811b00d404646ad806a1c6a355c0350ed11a0601a870c8ce700d45df45c3806a1ab2297c0351519135e2868a8888cf233470b44498dea178a223c09108ce154c29584e50acd1116232852a887307a42a8440f8f5a093453483de823700dc0d2811a881b202459187d0881714bc36c432d8de61fba179cae705c1098e06b832509ad03e634782f30b5503a603b83e281170d5c4f6408988ee021e27284aa80e3075c04e405583d20e62026c46d03d6000a01ac03500aa2184207840d0816022c0448087009a1a7460f404d80e200d607488f90d5600d413188e5081e1034205808b0112021c02684b50972132c26787b511a60f74135846b065a101c5b884390cf9013601a88ef04c62394223844501f2013446940f981f203a438b88f881f31bb422485c301f2234a2e1c03511de098c2e188e488931d2401a88ef04c6239434086a3089223f446980410ba60ec433985988e9300d4477826311ca111c22285bb04d62d8446946ed888e11141d586ed0b7609ac61f46ed8cf603a447c80410dd91c5e37c846a889309ac207840d0816022c04480870d461a9c47e87b507ba16ba196c26b04c62394207840d0816022c04480870972132c19687b481f303e4235826b04c623942248e730b630f7427183fe865b0f74271846b07fd00d619688d3006a1a7443043fd88ee12aa196c0e90e2e103c043808b0112102c206832d0f6a03a447c878f0d550cb6196826384c603e607480f884c71a7c43083fd11ea00d4469846b00aa098c2d888fc8e7711ac150852907ba195c1d383fe8e4b0c94522426381d2098a038c5bf0b0a1a94038471784c623f2380c46508be14b2376c6ef11f91aae37b88f487fb03a41fe46418aa202d4296463788ee31022f1c44d0db10cb619688e48bb311ac33e45c5864e2eca2e1c447088a0132196c449088e0cb2074c0e90d3221822d3c44d1c31168623b86e48b0714b429581b303d6160604e847f0cf515fe27781e90a550c6618c8cb08afb0c64672457b8d6637ca2bcc6b11ca9152e35d854a898b131439244c9806a132204cc6af013115de2e6879e8aeb0dcc4e745718d5e2b522b7c31f192915b619a89ea8247139c091456986520e6a2b2c09303a5158e19c8dc68ab317bc59c44f38ad213ca0f6c56903d914e62b485388a6f15a429b44738ad211ca2abc5690ac915562b485628007160400145538afe000a2a8c57d000514b62bd80028a57160c00141e783ce000a0f5c1eb000507460e8800283ab075400141d783ae000a294c5510005146e28d80028a33146400145178a2e000a0f4c1e90005137626e800289cb139400144e389c6000a277c4ef0005149e2bc80028a4b15dc001446788ce000a238c4710005148e2ba800288db11b4001446b88d6000a282c571000513b62b7800289d7156400144e98aaa000a24ec553000511de2ab800288cb1194001445f8a46000a22ec52b0005113629480028897117c00144358a4e000a0eec1dd000507860f0800287f314b400143ed8ada000a1f3c4eb00050c16292800283c7078c00142a189d2000a124c8ed19d224e2084c43d190503a6084803511a6015403c82a1000603a413588f50de623f433086410492140429485190a5a0c14402844f08061b942ab88e881d3015401a88d30542000c084807901d223d437988fd0cc2190412485010a5214b4402840311d2146418283dd0bc509264988c1b096a39d2074c055006a234c1508003021203a4412832100f211ac1f383ed08fe19041fc83050a5218c4682869517862c9c4028cc10492038431c43f98a322c9c62282491ce90fb6235867a87cf109450640e98d2a03a2182c013002200243ac40e981d2000c02a803511a60a8637e88f50bea1bd447e40e9860a00d44698449088e1aac3f182a101d2138c27488e91ce22392150c32312fe251444b8a9f100903a607486ab0fc60c8c01a88d310fa0b2c1f382a1100a0354171803511a603a435587e310fa0f9c150880500aa0c341a98897072e0f8c033846d016e10242c1852500550f9e32081e3100a03541e38353108a321c44b43c78646256a150c52d0b0611ac15043058d5609263f184d3021103ae1ee808e81d31a5c47280e9097223a401a88d311fa01543d240e9806a234c34b88e511fa015422480790f4a39ca01ac035104a03a400180eb0d561f8a075c24911ca133c0748003089201e419180dd1ce603ac47c826312ca0f9c47e40eb849223942678445088e03ac2ec83e907620c12124c0eb0dee0fe2075c0e9000600d441283e500aa23d41f080eb11fa)) (q (ReplayFast.packedGroup 6 0x14c63e685310d3221cc65c8697121a1b6428083f90d2a24ac264820b106e318c5998a4e8e871a6443945318d3221cc3a1853110ad1d0e190885d106d14c647185310c421a5449587430a66243444d846f046a22a41668c150fd220dc2f98c630cea1fcc3058b4b14791fa647185310c421a5449584bd0b7e19ac3e6820b0fd2015c436489b8a62188425e8695125619ac51d8679106e19243f48c1910db1fcc090888e90c311ac0ee84ef0a5521760178873062e251444745318e86094e290825281ef03541ac851301ed147e0a583e300ee0dbc49c80fd068e059c0b587811aee345207ec14b033225e407e88730a3e3454298853510b9147e6a0851f10bb24dc38bc1471219185e324867e8acb0f546e880e4805f00bc29ec69f121900be01787f309a614f434e892a8a7b15941d88699126e238c37b89350a7a163c01787f30906185c40b8b6f12321be43f64617865e0e6c2f089388a7b15941d888e30d3224dc42e853d0c1e185c49a86f90bb114f637b89350a7a192438b867a90bb17cc5a94565805e1fcc42e8565102d217606b889b092515961978699126e1594063885c8acb124c285833383c60e6a017c69f121a1a74199886111c601a443684b5099623bc2f9856508d622ec0178ea0917733bc33e486d90c2238c034886d075623ac45d856511df2d4c74945658be611ac204428d851a04a42b248eb90c2238c27788bb8df23a4a2b2c565136921b643088e30d3e243443688eb11763a4a475c33300d216ec34e892b0b7e23ac47782471c1233540ad8565013923be2dd8069066609ca475c24b04e522ee27784e70a16296c48c486d90da205c34e892b0d3e243419988bb091a124c0638d4d15f922ee34f890d1137144c749486190c23a4a2cfc4cf0ba60ec42cc8d470b3e311c3468589003a033c246870f0a0e144438d486d9c06215a430c69f121a133c34e892b0762215c34f890d1c06107440b80c70a26124a42ec41d10ad1f1e010801f05d11d0e5e1885683b3175434a892a8307183c484804710ca2434440858f1626095c023886511021d0c44d835319d220244248939072e0e6c0c188dd066e19d40ec83068e870dcc0c186e68e7b08bc04a467f8b92323a322c1e1013901c627180708c3712744dc45ff839e0dc41cb45e78bce01045d6867b0c8a11c446e87988bcb1464226871880e311ac23b804d0f9601c4001453d8b7e161435285a9158608044f944118be627da1dac5f31581098604f8578847f15442188002808f011c42441f586e6257a0dcc8dd032307ac1cd408d86ee07ac2b440479326011c193839b072619fc1bb407b886e14f2028c65b0139011e4408d19008e0d7c03d404780a2011c0dc889b12be20a40c88c55121901ee028808d008e06e444d82d300f6183c442839b065e25a4414408d808e06e444d82d300f6089c10e885d10520c6c62a890d15ca0642023c1b911360144023835f06ca023448641918df221b2046c07b0d3a194442e405180f6183c188831b10c1011e03d80470cd623aa023c1b91136011c1ab880905a61aa4459807b05f21aec30789090d3a24143e3861b0c2a0f844148a37046201441a2827704f20a7c3a1807f082213d438c86ef0bca2432028c1b911360b4c35488b30f6201ec0c888bb05f2242430787c707c220a4118826b11aa1a7448282fb034a02ec02886ef121a010403986790fca11546ab80c907de0f6c1da8d50808f06e444d82d30d5222cc3d8807b032222ec17c82fb0d76183c19f8341034a02ec0fa82ad0bfe2ebc13c87410e861cf4046823f008e1bdc484869d120a1f1c106826b04c2235405483b507dd22ee03d88bb11d71a7442e48bb80f6183c3e3826b15921f9444bc331115a0e6a3e3c5e71175064603d860f0b761f1c484869d112e06446b3486983d623741c94861905208744af8885073501ee03d8699121621840dc889b10d224240c888290df21bbc48680730fca0c94436837911020b4c472486d872e1ee443648e586be23744b48471008219e2442c2a3053602b40d84191843a0cbc20e82a3073600a40568191010121a634c86f7121501ee34c890b0dee01ea0d8c1b110d11f1e2e788e480f7242434c890b10c201ec33c86f908c901ee20c81b90d32242c43088e900f623bc14d88eb0f8e1be444248eb8d3223ac48548ef8d32242c1008227120a2b0c475c041117523a670f829e912f225c472c69d1209225e2e98a7311a921864c98d190dde243437c887d093a218444b888491b3138c29641b9932622ec0dc89ae91af04544bb48d383ae07ac04e41b9932606e445dc6ef121906e600586e3069606e44c98d3f11da09fc04e867f8df207aa144cd2f0a720a2433f418383062412457c471000522b637c81e8913f078c1cb489783d6225c40485530a32242c280860f0dde2434476889b06ae33d244bc1e30a36154a442c8dd10da0e5a43ec6350c461c62436c1d7013a196c3e5849d0a462c6433c86350e3121a615c809c90c319c423888dd0dd517662f985d8909b11dc374484580ce09ba1e3c359078d20b61cd839303d60f8a412c4c71201067e0b5819e824b0244092480d82520cac0f4815900ca0ddc52540fb81f60cc40aa48058596082c58f480183c6305a3f6c46b04d6138c1ee85810b6214ac2038aef16e116060f581d70b011cee1ee87ed04d6) (q (ReplayFast.packedGroup 6 0x15442f58b168b230dd441d807110962b4c54243eb8dee214c3778857049220f41ba883b10320c6c4b24193849220f2098c1dd0261014637b83751076164430a884f00a20c5c4f440518b221854427885307d61f5430785fb0bde17f454d8193142625ec02886748bfb164430a8a070bf70dd441d85910bfa17ec40c86cd0c2a213c429860f15361cae020800d0ce91b3635485cb130d187623584ef000516de16b8b7e8b231bbc2c8459583d20e6a2c8c6cd0a16215c42983eb0faa0dd441d86a9107e1e5c489877713ce2a4450086ab0c3a0eac1d883b90b2a1644348847d10961d8439588430e0e0f5c2db8ead0b560c6c20288188b6f0dd441d822f046208ec40c80410b6d1b3636686cb151d1b3641f885712261ddc355861d07d61f54366883d0f2a20e44e5c1e902611e561ba883b17da206419a81e915991b362c783eb0faa183c41f87970f2a210c58b86cd152a174c528883908fa332a3cac37510760b4c42986a908d61e542c280710d2611e442546cd8b1e210c58b85d314a2124c10085130c270bfc3fb43eb87d6244c36643eb8bf2184c4e583ab0dde215c4f3885318b2124c425850107d51b363778777107e215c37b88530c3a163c37c86cd1402124c4258071162d299637b8852940f0dd441d884f0c1e0eb434e883905960b8c4ab86d304022c0a4e5c615109e272c4f4c69d10710fae23b8a0d0f9611c423283eb108d272e30a884f0c26214c2fd85fd0c1e0dd441d86a912ae08042d185bb0bde00344c388188eef143c3bb437593d2215c37788550d2a27a442b86ef10aa281c1ba832710720cac3ea80dd0652206418889cb109e2cac4b349e9940e0dd4193883906561f5406e832910320c444e58a65109e2cac2ea89e905d22a2430786d10c722152532ca6510a61bdc534c69510a929965038375064e20e419587d5062215d441e8b6d0d2a314a51cc5df147129861668a3c94b31be442a49cb940e12d426984cb13950dd61c9837910ae0dd437a8a4b91a60e6a522ccf705d9290e500884a94831be41c44a39864a2dd2503c849140e288e34f883887130e244da4a1d8d2e270a4c2c24d061a2612503c84913da281c54d4a1783c610d448f44278856109c1f74a07940e2124508c85314171bdc4f64a079092281c5054a0d8f96234c2a94a0b8d2e21541bc80790d36194467489c1109e19243298585108e1be4328884d11a6117c48f884b0cfe210a503c8490d2e21541bc86e90df212724fbc697109127ce25c884a93db1a5c42a49eb8dee21523e3c6f310a50b461708ccd19560b3c16887c71ba5276e34f884893b30e0c0fe49cf88d614b2123c30d048d272e25c84cf0faa212c4068842938b1bf442949c38dde21524d3c2a1134d26de21486d4936b234c1cc49ad88de39a24d4c4dd0961269e2f9846b0bb219ec1ff8ea30c0e0e9a0dac1b509fd26161948ab706ed25e624e85190aa502160f38063016e056c04281970a55153638e854c92df25bc02a856709f20ddc238852a92e71bcc484496f83d201544578376810b0214295496d8dea215a4b1c06909de05624b0c6a51885257627c855492a71bcc6f249478de624aa4a1c6fd127b1bd449a493b862e22e21fec4dd07f907560f381d5013924c6236809c9247113428c8bb8921f079c23680029207133c5534247848e03aa24ac5530aa211ac278419f8dea1b6c0cf83650d3e1a5c0f18435072e0b4c481890f0929247e150891b88d614aa487c43507ce03d42a884fd0335240e1cd849905de243c19b83e712061542487c2d3066a12566ab8494920706fc2b348fd85a60d946ab44958fae0d543f8419f8db6126437a819f0d2e1bbc453419f886a078c1cb85ff07c611c42a9852b0ace12540cf41d78dea151c3e8831d022a27d43fe88fd0ff222e41af83970f72075c04e8c870fed151e2a387f911fb1a641ca48f989de2d422a3c5470fea1bd4477c1e9129d151e2a386f31025151e18b88f9161608c446486ef102a23bc2a38bc30fed151e23c84b90f221ffc37a86a90a02113428c8a01091a201c07185f90d2a203c1d883b70a8d23e637a835f11ef07a41cb48ef91de202247ac3b116be298c58448ef8d2e0e5224fc6f7102912062408117093d23ae1988b9891771a546608c8703a60e5a3a2c331065e1f4a356c6ad0e89228e1948bb3102e226e37a808d865202341c9486d90b2353c3fd478186520934688471786aa0d6437dc8571152008c40b45498c5e1e6a28fc20901b22a2a221c11502221a04297876111450a466358e4105f20434118870282db1ea40b6809c844b0edc3cf40fd80ea0a8a074c20b1511034e1f183968047052c011841908460a1c6fd878100fa3a9c14c86290c46089449b893510e6034c38b86fb0869034e0a580230832108c6fd8781050e01f414c8ea70c4624d43148937005a348c37d81e2804703a407e80d3004634540b5897903f301dc3d44023829601fc0ce816702ca1e040168d7700460a8c13f8433016e027207ec0e91a4625b40f185491272061c0b5827f1a2a07e431e89350df624da074c44312da0a4421e8d1509f203f466380e9033103f6221896d032e03f2148c29112c20f8c43642918a3e110c1a682911135110e0b584431a29226e2a480fc8887052c0b384430f0121b60a582a300fa31dc3c0485d841a2ef23f4c0791541) (ReplayFast.packedGroup 6 0x1b2c2b288188d970dd441d848710722c4c345c695109d1596089884906ea20ec2438839062e0b2c17180e101ba1fdc3ea81db066a1592339c317022621244a68a2b0fee318c3ea457389c611dc426804d11b910e62438839022621240a380510c2a12d4269847708721f52243c11310921a6442a82c300a2185442184b509a612e43ea884b066207a4243885708ee01342b944878d32270a221c6fd17d10fae37e8e888593134c1ba883b063a07040f1813d01ae1fda124c1c909b20c7463782118baa0c74354823918322f2c33183d70ebe0a443818c6b056a081417e8831088507ce63786728227044c51141f191a6154429584eb1261044e34b8a1d10ae044c34d88550df21bdc42982c90226215437c86f710a6287442b83eb0d36213c1ba883b007e2c4c4d38818833f16fc2e785f510a5044e50e885706ea20ec18b82cb1086121c34b88551416214c089819f0faa0b8c06a82490fed044e50e88570d2e21540898a0b10a60dd441d82cb0df2194422f851711ba211c23886370d160f7c3e18cc105e5044e34b88550dee0dd441d83171086121c4ad869710aa287442b88530226067c1248da10fa9044e50e885710a60dd441d82cb062e210c24382e112b6007434b88550d9607c422f85170fee211c06685f90c6e194c42583751076172441f879703e61b9437386ff0a820d7c39c80991192084434681128d971a5c52c43eb89be11ac23b86370e020fac296461589960142309c90f123917f64f980508bf72edc3818abf1c56255a13dc2cb0fd22c2c0d386ed0d021cfc3818ccb04f517ae1dd801f0036050a299c46b00050bfe4b488188457288c42440259072276c41c805109a61f54079802511d505460a8819f108606ee34b88550df21bdc50b885282a314cc52c8434810b0c5c4d98150804b20e4012869f1092021434c8854804b20e4198869d05fe12d40128843099e121c424402583b6056c0128155037630bc03483e3180608ac5198d7d082e020a2f3c37510761a54631884f17da20622d7c0f3107203d442480c71032164442785af00a229a22d7c0c701ea03cc41c8591109e0dd441d8317109212e4267884b108628b4585459186ea2fb441d457583b60cd437a88570acb32342b9419f94221a5c0cf435b9d121b620cfc8550df21e5c1ba883b06b6212c42a869b109e288c16584870ba60c5c0cf82e10dde215c103895b003a031c589881907ca0f7c09b883f07ce125c1d582490f861fdc1ea80cd0e2627ea0cfc85506ea20ec1ac81930fee067c42b450b8a8202621adc69710aa2994270869706b62152262c1e5016d0d6e37c86ef06b6215c238848b91ba21321adc6f90dde0d6c296448793da2a6c16188490986212c26d87d509aa12d41f28477095600cc23b85a108ea113c0ea855108be0fae28b88468587133c02841938d8e0b6c1ac81930fed097602083e10dd616bc23b83de83e7081c34d884e83e300740bc837510760c5c0288849107e1e5c12e8a17108600cc0f9835f161622e40f8810b017226a407284c5109507ce00e83eb03e207cc42682c287d70dd441d86a9107e1e5c426884b098a159212ec25d06be194212ec37510760c5c3638b0b045e1f0466083e10bcd0926124883d0d76014442486f9018e0dd441d82cb04b90b0e74e884a84bb078c21a819b02ba0972028c6c706ea20ec02880c7010a20e416580dd01c21f543fb86f90dde1bdc0a381dd10ae214c124819b032620f40ae86bb04bb2b4c1a0419398a6064a06dc47f0585022e1af88dd1172042c63e408587d60dd441d808510320b6c02880c70d5220fc3cb80db04020074102825d0916121c1db85930b2e142c38382ed06621f5406b85750d26022c36a45758d6e1ae4355450b8196033c30987d484bb014406d801d0402021440c85d5107e1e5c098848d0a1e144c3d087f701960bfc3ea41318d1a11f42ba40db810a20642ea80510f2e2bf412e8c33091a143c28585130fee04c43ea80db01961e3a12ec58f04ba1b1c58b86ef10ae1be437b8853059309ac2f3425d86ea20ec042881906360144354883f0f2e08e42e58495002e0fac2c28c190aea121c1db825d19ce289456188311892185416487470e3a31ac45b45759c161e8212ec37510761aa4028808510320c6c11c85cb092a20fc00b879707d608143838755183219242c284870dde215c12e896905fa1a4c0d382b50d760daa12ec37510760b4c005883c802f005c00e825c892b0b5c46043eb8d3a213a1adc47710ad029e28785850b3237b436585b70f41022e1ba883b107e1e5c16982d506b5021619780510dde215c04580d7010a1f52045c9490fed02164f0885680a31be45328a9b06ea20ec3548051109611e404288d303d21f2c3ea854117010216028884b09060dd441d80850faa28042808e6d092902164a7808a80a311dc04586c706ea20ec03887cb11a6029c0288311063a0e643ea88dd09ca11c40424051908601441ba883b1a92213c4ad89e8814f15d41cd883d065e314a045c0510dee214c3778857014e1fdc04585751079097e235867a814f1bbc42b86f90dee214c40c817903c6092441e83eb10720e6c19887d5014e140422e851b108e18dc52140a786ea20ec169831b0d521e5c2c888430bbe014c51b8c07027e1c9408a8735014a029c425809f04be0fbc23b88dd0472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105e29f800485ff1db417b82ff05f904c62eb84d107621774098848c87d711542a9437584721ac44c389770b1a14ba1b2cc3710b50d167258004867b184c37442ff98d61cba164c46b04d616c2163c58507620edc3c341bb8376127a161c41d00090ab619183170fa208ae09087fa8377203c0c988a30ff6067c3798817142a1f4416986a90ffe1e442e38697101228f410081bb028a0704401839706be237417c809f045e15e418688448377067c06e84d30376200c09e811510161bf42b941bb8ffe1e440a281a38d2e20220cfc31703271a643fc41618c8e2ca20abc3291766055c4a2881682af04841948bb30fe600bc439897f0c8e22a20a8c4dd095504be020879a8227074432240518dea1fca012cadb1a061f5a002c05113ee0144012815107f21b643078695109e044c0028843024e04ba0a8c051025e01444fb811301ba014400288430d2a213c093860f14ba1b620a2c4db02fa049a089c7d5000a0144012815110921a6441c884302261a544278b171cb6183c36c850107f2293c16f8e00824f03746a4405190aa044c02889eb10a6064c54d4051800a210c161822a804b001442182c710920b0c42a812f058e21243fb80e1000a210c1618855099e1a544278b170ba6124434687b30b31001602888550df2014442a8a9b00a22154012883d02260dcc002883906b2227c3fb400593b6014442a80050bf90146002884b0d3220e434b884900a21bd40a280510f8e001442580510dea1a5c4248699107211ac093857f0fa9049e1ba883b1a8a04541648ad280a30144002884b0d2e212434c8839024e051628083f908061fda093c12700a2215c34b884906ea20ec34c8839062e0b2c002884b174a1f5427781e90a5607c4225837b18ca211a093c05110ae146424e86950db2190c2358a0c80a3215c34b8849000a212c1ba883b0d3220e418b82cb02261a544278ccf0fee2e943ea80510db2183c1f586430bea2b0c16f85e680a31a5c424837510761a6441c8317000a212c42b8695109e067c66787f705962e943ea8c1507ca044c3cb85010a6a1484500884705be014402b8c63103101463cc844f06fa257437240358a8615ea002c00509be212425a805110aa04bc00284e3022600d43fb8353107a1bd442b8373031500d60bc8005096a137c424805110aa139c3ea84e30d2a213c01a8127033e25b2093c0dd06ea20ec1658051063a044c354883f0f2e28f410782071c2622c409382c5151e332c3a6835d180e057c37a885705961ba41af88dd16160bec1a2809f055a14ba093c37510761aa418e82cb147a081c10780dd00a22154089883f0f2e140436c860f1082164c2428693024e1af43618857135e20f2093c79f0e3602f4399833d1ca6068c0b04035896a014442a8035082e0fac682403580a2215434a884f02f20dd441d82cb063a20fc3cb80350a02148442385f900bf305406e8a3d040e39e41628e130f3d00d602888550db200d42ad896c806b183c06e837510760b2c0288855063a044c354883f0f2e211c74485f90b9e055c51e85090a061dbc10782070ea221043cf835d0b2602f419e85b6800b001442a803515350096089835706aa00943fb40358376212400288550c2a15ca002c1270faa0dd441d831d0376212402f87f70d16035c26980350db2140424980050d32165c31c8838806b183c002c1bb1092017c3fb81270faa1a2c00285850b7e0dd441d86a90b3608042cc83b9076e051440c80d709a6044c41f87970d3220e41658207006a29bc24785730a0e1ad442b403586ea20ec18e80d709a60f9441f879707461e1c117823d10a600d42f98774800b051440c81bb00be1fdc093868b0b1e044c1ba83dd061a1a6441c8353107a14ec20d8989000a1ea4033842e828b06ec424805f0fee049c3ea868b01ae0dd441d8bed025d049e02f87f70226049c41e8353025d049e4cd805f03761a5440c87f7109e049c097c6991071049e42480e10b21017e02f835f028a1f540ed839680bf1a6441c805f0216159202fc05f0d2a148436c86430d3220e409387d510c20dd441d8317059615d417f853a824f105c09b81271d0a12bc42b86f50a51049e1ba8989025e001405f8d5280bf0dd441d869910720c5c16586a900be1f540a28959024d05161af889f037621242698699107203741ba883b062e0b2c34a884f02f21b1c089883f0f2e051442b836506d20d743a6874b0e3e0b944588161017a332a0a2c35f06ea20ec34a884f03761a6441c884901ba134c18b86a9033e1b9c3248397038224e409e866105ea2e32093c12703c624e437a885719d22712093c05f0faa049c2b983f910ae10e436c412786ea20ec34a884f03761a6441c8849062e0b2c41f86f510ae28f4107853b0af2020e04f892c80bf076c093814500be0cd42ba896280bf076c2d7844102a6019402f808303420fe437a892d10ad05160ed8ad2824f0dd441d869910720c5c0858127090e0cd40a288190882211c2b2835f0ce61b641fc8d0d07ba1e642ab84aa8ce70d7c1ba883b0c0e1b9c42b83651a6e20f22b2c375127620ea243c1db073510e63798e88837706ec163c7f702261a7c34b883906b2215213dcca3092a005c163827a8227044c4e1848710720dd441d868b162619cc40c411390ae044c4248439109612e402885648873215c21c856590aa) (ReplayFast.packedGroup 6 0xf1403d44bf922e1a5448843ff8dee02a62bb82f1015200fc02b80210472172c35485ad0b1e175c25f8375132a13bc235850907fe379c28083ab161221922ebc02100ae07a4354831b0b9608e464d88df10de13bc198869b12121b3434782fd0216055406380f30616204a2d6c2f1097e163660c886a8aef0bc443384bf8b96008418d889306be0cc41c944b185960b844ad82090e25125623585ed0cf91166313863b1771115e56988c885e323241af805711ee0082054c0570472172c35480a9122e24cc64d88e108d6306449485ed0bad02a60548c1905e2249a1dfc5c112010dd64338c9b10bd02a6054827518321a5402b8697120a37bc36c850107f2100c40740a98d2a306448840578152132c25f86f900ae240434b891685bf011c432405780ae042c11c85cb063625da02bc0a9096a08e42e586a9197a16b200bc20b002e015a109c5cb0636224a054c21301521bf437c82f0842702a418d85cb112608e44bb81a7006e19ac15482010d2a084a154c25b10620aa43564213800a1be4054862f05be0c6c2e5889306be008410982db05360e5c0ed81d30ac609fc45342df81521b342c5858d0d1a1a3c11c831b0b9625dc01b86a91c5e008409b82df11860b8424a801704021c0c38787291d5a115c37c86fd1a120bc434a88e10d3617b448585a30ede2ac2178c69512650b7e60c86f91819084e60c8c0c835f1be449440a98152306418d85cb11260d7c01086fd124e06bc1cb40a998321bd449540218bea0efc16f84d905e208e42e5831b0d52198c4bb8e2f0d9a16b44498037021604442c683d30c8a0aa439783d707ca008434d84f30d2a12c448b4021863608e42e589770bea1aa471783bf05be13642d68663006e0444366858d11261914154872f07ae15dc029868705e2163c10980a908b200841ba43bf8472172c18d88d685bf17d431e86f705e2163c11c85cb06361aa433189771c5e1b342d68893006e1a1c2c6821309b60f5c3af87030a3e1a7420e42138636172c11c80370c8a0aa4088821307ae1d7c3b187030e22012400b8c3484270aa408880370472172c18d85770d5a02a602980a501521c941f780170e1e1bfc3ae87390426037416f83bf085626da31ec2f10d36172c11c85f505e218f418d86a90d6a232c3e4890b0d9a1a342c6858b0cc6224c4bb85ad06be044432282a90e42227c40a472181ae3004247870b0a0e1c8235ac69505e118f634d84d30d2a242a178c6b5183208e418d85cb12ee224c178825705de303431e82db066d1cbe3af87630e061c4400b8bc08e3f134c34b8901121a15cc56446b58bea1bbc37c86cd04720c6c354868f0b0a24ac6af82fd06be045442689108c8b373c00c8c7a8c7b0d8c4b445f58c7a17d43f8871f0e5e1ad43eb82cb06362bec322472f8d6a0bbc12b833706661f4238fc5f51b591c6e24a80e48d6b306435a4713892a320235ac69d0fd51a2e37b87ee8c8b1a6c3f2463d98321faa2facc190d2a1faa143c2870009126631e8e2117850146173887f0d2e1a543f584990c8a1a2c17382890f1a1f9426487e10bea0142144c7e505ce35ac14487f31766337418883270fae2b0c30786d90c72383c56c42898b0a2b0c30786d90d1614043e982e71ad617543f28b591512038457e87d1131e383c29a85210fb60a241b681df072d19165a4868a89330b9c6e28050837306e44af43e987360cb60f5800e85cf1a643eb86b50fb22b6c173832d0fe50b9e16582e70fde1a543f585cf0d2e1f9403c871b0dca1ba4160835f11a60bec08584990fce15cc25784b30fc212d41e9803307620fa422784550c8a154a24cc71b0dd2001437282c111a6237434b84990e2614644bc86410e3b11b4278471b893a11dc3f380050e270b2c34b87e50e361f445a68403129a0b94280835304021b643ed8e150e251c6e1fc8d130db21c4e31e8dd68d6b1a5c3f2832d0fe61ad43f38c570a820de44e089fd02160c3c15f870191a60e5a196c2e706591b2e4c287b68d6b11dc62b46298c520012173c2e70af11ac6235826b0b0119ce56d808d16b10b9e345830507f21f443588b4d05b619cc32286210d2a2d2433c860b0caa234c1cd86f105ce1f6a358c3f90fa20c145a686730c8a18843f285010cfa17642f787e10fd6133c526467388d61f8418287e507f21f4428084cf0d321a543eb87eb169a293231bc6370af2191450784ed188118de31b8d2f0c6e19cc372866f0db119ce31b849d1c32375a31bc50107f21f4418287e50c8a18dc33987e68d171a643eb46738d32100c3eb46458a32191230bc3790b0a185c37346358c6a0012322c44d1bad18ce57a80048c2b1bf427146138c7a00122fec3d51539179e277804c8baf19f42dbc62f000916be11788448b231a9453f442f88d610ba2bccbc3000909d63198004844317c411082748aeb182c1a44227844e00122b2c115195e381a2abc51b090d150e37a85188977045425d813e8a7f18cc44283928a1311ac2bf41f983c6146c0b581f90339140e009800900220ea226fc6b1197d13461108004893f19ec5d684731ae6024c059841f93ae073220ac415083e14da243c487089a39da243c8e707f2201a220c4eb000510e619a8054885f0754001428d82520cac695828d00ca0dda20ec4d310ca1a5c26d885f098e219c26c89d30ae621ca20dcb4f0009)) (q (ReplayFast.packedGroup 6 0x1210ec2950009085613e800483f70a1400241f58c4e00120dcc293000901f603e800483570a0c002418b83f600120c2c29d0009052e14f800480ff01fc002412d8c760012088c29b000903061518004814f188c00240a5842a0012015c2290009006600c86990fde241c4e5402989e612ba00cc0c10032222c2e28b528033242400a883309a6231c3e286a90052172c00c80a502620ec405340198f8a231c00a8833064a1aa411c85cb0cc60084269802b12d2357c17b82d50b56045408883d70c8a1d7c15580190e0500ae3e288c7002a20cc19286a90472172c01084d3056a00ac08a811100320844052c69d124d00663a78019014a1ab2015c2390cc60bf416a802b195e312c381402b856a1d4c3af868f05a616ac1eb88210dbe06ac1b540298d8e1cdc484801510660c940158915104215040148ba4805724242698015106600ac409812d11be014c6c686f903c611dc0a583b317420fbc28083ea8197032c557414b88ee00a400a88330d52231c0a5809f0915052e569874880530b4c014412d8d520054419832509a6231c3e283e50202245437c85728203045418c8acb05aa0b5c1ec85650ebe12ec0248702805724245a986f90a26035c00a8833064a134c46387c50d3a249c5b989f1122a11dc61d802b0386300424782c509261da43b687050b2e0aa2015c357005326bc4524015825a24cc34c81010fde06e4014878111160c7409689330672005443782cb0056250c0c2837306961b640c5869709f6242429c843f0546080451e402b837200a43c0888b10de0b2c08087ef002a204c06a812d12661a5c48484d3029607d41af836f07c6234c10e86d90d2a1404493802b149a237a015c1010fde0c74014830d00ce11b405b802b0b620cca10ec12d12661a5c484860f037200a43c0888b059604043f7831d025a24cc34a89271376049c46f830d0cb20cca0fac12d126606e434b890910de04043f7802903ea183c34a89271376049c46f830d012a092c38041f5825a24cc0dc86d90836248a0a5c1b9025a24cc0148339030a0dcc36c8799124504b608087ef005206e400a881316a61e040fa886f19c60d641df402980521fbc080c33512d606e2014c21d12661bbc0dc802910de0054409821d126604b41ac89350cca0efa014c1b9025a052c493821d126604dc00a8813118e0cbc02f82ed00521a7c063888b1212134c2898a01122a123c2498691077208d41a4834b15d609544c4899102021eec138412d8296087409b81b9002a0c44191831d10de222c02f802986da0bb4522869f020227546838a19005204b4061414b82960c8c34e886e8297087449981b9002a204c37c8b5303ea21bc1ac814b077f005440980d5196908760dc821d0b4a24d210ec21d062206e446386970d321a54484886f124e25fc44586f5059630541b2c005190e234c1cb823586be09841f1421d8372126c49a86f5105906e60dc83bf002a204c4528365043a1bd450a8934843b08740dc8235077f1a7c4374235846a005440980d511de1fba11ac317114a0054409835305a60b8a0dcc8a5002a204c484821d05a606e411a438989ca15421bac5b300090cce542891483730ccc197869903721cda1b2c6470fdd08d611a886e86671a64483423586a60384514421d802a204c452888b02421fbc323886f043a1a6449986f90295087644d893482970ca41bc838881831a64499405f843a001200ac0150666250c4a4801598c61fbc188832f065221bc44582cb002a242411a893301820e3c49c81e3127a017c36c8c650dd22eec2a0855b10422452060c397046a24cc63187ef002a2424197886f0652222c188835f0182250c1fc86d90d2a183c493812711be331448a84e30aa214a474440c1846a24cc0a5832f10de318c3f7801512120ca444582cb062223741be805f018201de03b800480bf134c46387c50a020fe429a8521177217e434a805f124d030636c8695033a0684060810502ee327c321423582962294197886f18c61fbc00a890901ba352a0c4c2350009052e00a8909065e21bc63187ef029624cc2ff8189071e0dcc1f1894307f21b6434a860f124e049c46f806708da02dc295855300ee138c321856683130ce444f83971286061436c81890695052e37c8b5303c623b200ac3650672267c0a580050672267c00a8e471361052e2298004802b052c229801486cb1a5c452832f10de0ca444582cb062224cc1aa8a7d1266001437c843503c6068403b892d16a509fe13f800485670acc15a8b0a802f0b2c03c8a270472005c5f642998532001210fc21f000903ee326802080db10743eb4027826e0b4c17e810b04ae0d9416f81e907ce009c07d87f8804f0f9c21a80f50a56125c0a983f70166009c036436585a60bbc6118965156a0824101871a85e3137423b84ae84271bac23b889f00af1f4408a880a804300840ac833100ae07a4109835f0731056660c82f100ae01ec18d815910e61bbc6064159909a0d7c1b98364817f0b2c258820305c102a60ac80bf02b501ee1ff8057004208e42e586a900f602a464d891681530f942e580a903d20e6c19883748153172c64d84bf0d2e082c1df407b8152001437983ff007e015c01081e9072e0e6c1af833100f61a54464858c80f707a4470893709de23741bd8c1908da179c03280b703e224a424e840100ee) (ReplayFast.packedGroup 6 0x1e0c05f89c70c023a72000c6950ffe203c0c0881302be0ce434c87f90422266c4bf82ad0fa21fec2fa8a3d0402081c10783b304ea15e400083ff046a0c54592880684231a643fc815f0302204c40785bf09061fd445e83210b82200c561860f0db214040d88211089a132c54480dd0fa2005c11542119586183c36c8b250a72201c23585750cf106c61af836d11921fea0afc18110261ff410887f503621f440af832903260c8c1668a3d040214fc1cd415f8302204c2bc8181102609d42808211101e060440981b10fa2134c3fa815f0d321fe406e849314020ec440588031b1225d20afc80f0302204c10881b10fa2134c3fd819f0a020b143fe86a5180e0b4c2c287ff0f22205c36085bd0d2608ec23d81930d820b4c2e38a3d02be08043bf8277022106c63fa8121066a09d42bc8393142a0e6c59a81b10936052c10f8aaa84231ff40c088130422205c12287fb06360084169864917ee25a2122ccdd18ae15e424c84f9100d084612b87fd0302204c407848314061fec14b86f50d3204843fc82890ce629820c0c80f0d4a06043fa81bb0ffa266c4bf87d10ff60914668823b0422134c2c285bf0ffe1e442ce8ac30a8a0b1c30786d90d32140458a87f884231fd43fe897f0ff61a941228cd104760844000c7fd12fe1fec4cd87d1063a134c36387ff0f2223b434c81c10ff20374515820f027a0d740868000848b1924326800b102d060640781810ff6091414bc20b03250916010831b1d4a2b0a0c0c18102421f420c0c2570cd60c940c082118de6205a0c0cbb30cca0c9c3fe87f9059a22f451e413985820752098c2030a5d0406456839715be0dcc3778716805f106422886f908bd00a601489370df200a449b8245125600bc41b8325020221cc38b820b05d22ad406a86fa820306040148937048a00bc41b892b0baa070446787cd0202140434f890d09a6177409888e3052e205c60b8b6f111e246410887ec8203040440b853d030200a449b8245005e20dc49581c1119e1f342898b6f0262313a080c029126e091401788371256175419288cf0f9a2004533888f0d3e243408083e5076204c4029850f1592177406587a0805f06040e08397005224dc0178873011a223c1658717064601e40c0835f05f604e43134245848a00a449b84d30592035c34e887306462bca164c817005224dc34e8873064603743114297805e20dc4008a670202223a122c69b121900a60148742830300a44398e930df2060211bc5d5064a084411c885c830300a4439869f005221cc0178837121a060440b84d3064a1d3c122862c8203078c11b84d3064a233c3e688e30202313c48c845d0a36195c68a4245805e20dc48681e31002223c11b8a6709a60c9446787cd05a61a741cb892b06be0a446ab87490ebe24641ed804f0fda2de44714237864a008c1cb8297115106060148873005e20dc33587e3126e134c19280d70a260c2c5238c01028604f424784931232238c02286830d1a0eac271846b0592102420085cb0bda0f4c49585ab179608dc12c878915861b3c0c040298cd6091438b89370a62205c1a9869504ea15e4454892b0d2e0ffc48687e3106e0c5401485d90a32238c68a83b108a6399c1d94029848a1c5c49b8531102e09d42bc835311520ffc3358697121a1f8c41b8315005214e218ac419140a2d0c712867c8053091438b89370a62205c1a988a90cd609d434b890d0fc620dc4bf888f0af204dc59284f906be0f8c6a283151b1224640858028848b09146cc8531102e17e441b80d50646191c4ad88a912fe223a2fcc2450cd617e46cd890c8c5f1a5c49b462392ca18b22fcc7e31b3109162fc83230cd6091448680dd0c4620dc3f1893715e62db437d462d804622a2311c245121a28ac31145ff88ca18b2122c5ff125616dc1918695126e091440b80d512ca256c17488a9111e08041b6839711a609fc08842458d2a24dc19182db026e10d401188a91a02078c1cd83970c56066c03b81b706ee027412283368bff0c8c2c78697126e17fc40b843503c6008c1cb88a906be0b3435d8b628bff03542ff462b83c60682313c32312b6188e046888e8bc3137428b85290aa2234c25580330bc117e6269890d0d3617e409b8acf09b2134c4868a17102e17fe495832312b60ba40b0888f041620b419488368bf304dc56784d909a6243406a8a17102d17d616588108b9b18d43be412583d204944b7441f8b9a323a061c34b01862762139c41f04e50f1e06a83c68baf005441945c582421fca2d9c1fb0c19033e23e80cf091d16c63078bee8b5b0ee416345458772151222cc66f0221001622c80048933126400242218442001229fc53f000907e60fc80048b4b21e400245979c7a00122c6ce210009008e01180048a93152400245778f5a00122b2c87d0009156658c800489e723a400244b18f6a001207ec0fd0009126e4428004891726740024245848a0012229c6c90009107632e800487ff321c00243eb9c5200121eccd3b00090f162ac8004877f346c00243b39c2a00121b7cac500090cce6ef800485ef35d400242d58c56001215acd1300090aa66ad800485471cc4002421b8436001214fc9cd00090a766648004853722d4002429596ce0012149cabd00090a165598004850727bc002428193a2001213ec9a3000909c64d2800480eb01d400242298502))) (q (q (ReplayFast.packedGroup 6 0x48434a86970fe624ac486820b1479067e09e8873021a008c050836d00021fcc20d802901aa24d44a985db0d2a1a5c495890d1876067a086c10d1285067e09e887301aa176c19088cf0f9a082c44882e50d1e0b3c466859b0b3a1c3c30786110c321d7427a8d150bc6064c2b784d9039217aa0c9c4cb01c222c2091c123126d060615086b1123504f634c8937112e048a097c1e30001048e3f9802916a5046649b8b53021b00a42e241018fe2394448b40c3821e207c197885a8107043c02bc20b0911009e19a8331103500060868245021a030c00086f9021900060808001101204f43fd86a9004e1fd4041835f06e60dec46e87fd11a60b4c17d810b02320bc402b411987ce0cd43024083804e1fd409e87fb0d52000440484390fa2020c2a0849d08ee202c02b84c709460464638825c82330a842358411076a07c2041c123101e000440487cb0dd6234c32480410b2204bc4058c71054214ca013c07b004e1ff203dc373072e234c13f8d3e804f046440a813d0ff61aa408080010ffe0b4c041884d0ca201ec11c8649004e084c17e4083827a1fec080835f11ca25a431a80a7010504f66748c5708ee202c35380011012337424e880708be0de4091880f11a6247c40186170ca104be1fe80710065048e000869b1011047622f8552806b198401a4101855a04043fc41198002068a086c00110121a5c40a407380e61282080c0010d3e2022041c181137100d646988ec80170c340348247024624ba000c035102a1bdc000881300161fd41f08035102a020c40b80410cf6194446e86f908e1020e01a8394803b09fc2dc400b806a2054000800b06220c9418d87d10ff617a40f28b890185002e04187f900161a74407400b902600d440a80010df21bbc40b86510002010400587fd0baa00d440a879106be0de446e87fb0f4611c435482d3100619e417d84cf0762183c619884118ba2d7c2cc80b90a1e00741d2408381061754080880e8107020c080c813006a20542db80010e56030e377881681571b4458a40a183d2287a041c32104ae00d440a880f117a2ad43fe80830fa204041708035102a0b2c51087fa81070c8426980dd14362fc43698a88806b000404180c3006a1fec34c87f90f021fd409087d10d2a134c06e880f117a259a01ac193021a00d440b8119010602ac2ea80c306721b1c3ff879105962c4c5f68c1501ba034409e836706d2028409787e88143082c17a811d13ca096c39680a10e1904f6585812f8462322a01ac001006a204c04183730ca1046600080351026043405580c301061ffc0eb88170ca226e41af891d0a82027c4fe811903260b2c60a86be806b1a643fc80c3015604345f680dd0fa217541058be101a20b2c60a86a901060ce400087ff0f2204bc4058547102e04f46f888f5100615ec01a84ef0a820cf209ec20b059616241188b0b03ee0abc13d4035806a1e7a097c6990ff2030c055810d17da03743e8820b0baa2bf404180010dfa04bc40184cf07622d7c531848c825f139416586a907ba048c29d84ab021626444f182fa821b1a5440740ab8fea020c4cd87f501061a643fc80ab0596030c19c86c709061ffc3c887d1081a134c06e82e50d2a0e5c40781c1027a0d74086838081570b2c04180c300020d7c1b983e3161622e440b822f021604bc17282010de6204c1f0826f015609d4060412f818e037463e87d08187030c0cf87fa8187030c3fa83210325030e4bf80838ffa1a643fc8695101e000404187f50376204c2bc827511e2163409788070a86205a041c2ad059a305403c87ff0f22082c51e82e105ca1f4406880c30e0e020c0d4881713ea08aa0d4cdeb03621fea061c5d5104e069c36087fb1bd6205a041c079059a0ab410585d505ca2bf40d480d1147a1f4460a8083018608aa041c7d10baa205c0418deb146e1fea0d4c6c31189020e3ff87910352020a0d8c0010cc21e4417d835f06c21ba404f8541131606c2041c7ff0f222ebc612808283531a1c36282250b39069e4138231067623fa041c7d10002205c33081d30ffe1e4438380830d01030e03c8a370416175416682e515fa034451e8c150ffe1e44360898f03ae27d44138587175e1c246128c7e8117080c16782e080e706a42a6400180022054377881700e6000437c881480e7022c3fc8001102a1bdc40980730fa2030c0d38393072e0c9c46987fb0f96196c2a08477042606c64fe880a834f0d7c1b988dd06f21ff40f587fb05a60e6c4b4832f0fe9060624e88068187000440a8311064a0c743fa87fb06f22902045c08b0ffa0ab4000881501861be4377899b102e02343e88373109a23b43fd84d301ba070402b813c8187000440a86ef01161ff43fa81b1055a000440a8791102e060406187fb0042343446486490566069c39381010421091637b881284230ab43e8821309a603745e040c3943208440fe80c302562644374418181161ff440b87f503620ab400088151576060409b8a2b0df21fec42680c28303205c3fa87fd055a1ffc3c887d104221fec165818105c234b43aa421188260cac3b2830883031a9401082391a1a232415980bf02320daa045c2ad000220540a382db09061ffc3c88563156a0b344b2840d16462aec37c80c703d21bbc40b86f7102626f43fd808b0a121fd40af88028117022c21c415f8d4a34b401082391192) (ReplayFast.packedGroup 6 0x8c0ee86ef11c1077634b8ac882b3093c04a407b89b6136425a807b08ee056456483fd006607740f8851708be1d9a0f8c6410aa2237446984750dd5077622785a082b313642b9807b89b21b6c263807b0e3e245a03dc1dd026e131c4c084d9096a01ec24e89cf13bd01ee25a84c709b2056409b8981048a01b419181dd03e20dec03d889d18ca0e9c6808496848b1a7c0ac41dd898e136409b898102b21a5c48b8245096a145c22f8da90dee24543dc846b03ba029c5a24245898e04dc4c0815909b212d446e837b08da01340f8849d08be36a42ac89de80f7136403d423584fe1c02108c6990c8e21620fbc88111062dbc3ec41e5845218320f1c529071106c623f8674835321ac6a3885e831b14a446c415989a620920aac0d701aa2192044c5190db101c603885190af101c604481550002188434c869700e21a5436c850103c607940d48397073606c40fb821105ce0484109818d071a06fc21783df045605641128880845718844aa82b70cd105660ac8307166d089642c84031105084e29284ef0cf219f41838424842304dc19b836d02c20b7c4f8886683ef188436c81a907360e5c1af81e30a021a540aa80010d321a5c038802303ee0b9c19b837706060db423886790cfa192421287bb0a8208440b0886484231a8c06b84d3151e1b820fbc6210db206a41cb81b10d2a055403881f683cb188434b81e310521a6440d86d90a021a540aa800100e206a41cb839b0362100c41581e505ce07de09084e5031a35fc1c6418d83520e5c1f1837108e219e433e84250c162d74183834f00ca06340a941e5903604dc3238aed066d078e31086d90d2a055400086970d3223c404688ef05ce340c0d4839703c6219444088b3120a2d34165816118f208d20f1c6210db206a41cd83970d3223bc17388f10bb200cc280869502aa000406b8a0103c619e433e860b04ce11620f1c47109da14941f184ab02c2219a0d8c6551d5106a64698527189905561fc8d2e811302242bc844d036102260aa8311011209d436385790d2a113424381a91baa038410581bb05ce0cac5f68bd48377134c06e863883530c142f241a3888a14ac235876682ab169c2bc81a30d3207a418283f90012004c00883a90112218c08383210126139452b815517aa042c649805483470c142f286c7090e1404008800900260224173879301ae0c9434c88631512191c4168695193102262d38088804f009c02a40898efa09d40088009002623bc17387930bb21d9c36386d90d2a140424383050bca375406b8a4c80e309d40dd807103d21a5c34c81a90d8e25e40f18501089a121c2f280130012004443183a901c2022450081a283c72d140388695141a1424275809d0cf219f402086e314260c1a038c0710db1075e323881e80e318dc0dd8b4511a625e4038869903521b1c226848710c61df44928dd50c8e23b4087407180e206ee23888dd0dd213ac49040938d8e140428c848703761792038c0710c6e1a6434b81a9168a234c4bc8093089a1794431876716d2075a049ca0d0a5611dc27840718d2e06a403885e50af101c62358b4511a625e403886370126078c1f6857883c706a43638a0d0a02121c4f881a2812711ac5a2809303bb02744698440812701c4235869903521b1c04981eb03e225e4280844d090e06ee0dd81a283b30ec466641d78d2a37520ddc40310c506c634c88628353194c37286210ca619e4275862108e23aac04e41a38a3211346d4417d803205f20cfc1790aad05f64378933028e24220afc6f710dd056e10f8298827b01e45fc41298df220d2091c5170ef9043630d802281eb077400040a18a563474001402981ea0002011c13d10e6028416588cf0f9a0c5c08687f3005224d4094815b0b1e048c0af80dd147a2fb4100820f106e0514471802302c20ffc1d988d30cce0e5c1af823516160c3439e4023827a21cc0508317059604343f98029126a056c2e7807902be28f406e84d30f9a233c0be88410b260514471820f040e04a40008023113e22a41af854b150a22e4349891902160b1c271853a82bf243434b8123821a048a0adc10d0fe600a449a892b0d2a254a094c10d0fe600a44a1410d82b624340948937021a20dc050813d10e6067c495815f0832108c31486d903462e7c6c141a38a7214c44a1419f825236420afc15b121a04f4439815f00020384086883717da02820afc129126e14c434a8253126a24ac36c860f0c26345427a810d106e04f4439820b02be056c48680a1119e1f344ab80e301a22f845f782251949057e0948937021a076441b415b8c5e04a60868837014204f44398717162624ac34d813d10e6043441b871701422c4c49586f916a616dc24a88e303d21bdc18b895b018e0b2c1708201026e233c3e6890d129a2aec0a3800102be18ac006807d0666105a092c3c90809043608688ee8017139c005408580c60212086c9431b36243437c8937014204f443983170a6200044cd88f311510286086813d10e61a540508837111e25fc2e28161128a000208cc43500010436050888f02421fcc01489530bad0286447810d023222a4050819f0fe6131c014871f1bc9046608c813d10e60c840868257059a068c49b8b5300521fcc19581e912ca0154063837702aa056c09480650249046609e8873096a067c45482cd0232068e09e88730642)) (q (ReplayFast.packedGroup 6 0x11fc1df83e1045609cc21e80710846101459083b5016a0c0424e447f84e611ac135867a877f0efc198847f045609cc21e80710cf6115429384710a4a029c1cb849908ee1bbc3f8883511c2032447383d315e1120656484cf0fc10efe13983be88ff09cc19783bf8cf6149c1cd422b814e0a5c21e85170a0609cc03882510456025c1f080b484e710f403886490c0e09cc193832f077e145c0e3877d0042094402043bf890209cc19783270c0e192421e83bf17aa11fc3be43bf808e0fcc240827306620cbc19386710c92183c28083bf0942134c06b86ef06ce234c2528a0111060ab424985b71ac9129626986ef01ae00841cb836b103e0d5c38244a18e8a00843ec448184e60cc419783270ce2181c3378649087a183c03887f111ce09c428b83f300821604023847701ae0ab44708d490b6e24a2139c2970cde12041398a4a88ff00841df42738c9201c423f83670dde09c641a8021111905261888271029219bc139848180be09b415f8a4a84e70524303866f090209c41888071004a015403180410dde122a031c2c1007a09cc0318498829312040a4802511de09c215ec4f90045052613883110736234c293867b02920af44af449d825e0e6a24cc37d06f6027224bc5f304bd12561f0802309da19ea245c88d062e21c20d4c1a905bd08ae086822a890f0d9c1d34481811a09c20eac1d5115e0272138c2710242272c0de4271890e1204138448796b21f5c24082970fb10b0e1b483c884e32eac1928297103905262f982c3029209c2240c31b063a1f4a23bc0470662140403884770dde11a406b87f088ef10f403883f3014e0942234c6ef085f280448b42518dde239a115c503008502d60208b4300820adc1da802306f613e41288013014e1832059c699085e010401180b309f215e2059c42f00820ed41be837b013a11a41b480b30a06004c021809707c20942059c071085e01041da837d004615541b4837b013a11a434b88f10c4234bc11586790332129425480b3016a0e6c19b815301e2039c23ac5b3084111a631884690cf1117643d88591102221c18287d8837b2b9c40d831b10b106d60de81b488b30e4c1cb81d3066d114e0908886889f080431c4447849e1b62220c16b143110ee19a81db073510d600080c1045a05da217c6f500e1107e1f686d8882309ac68f440d89ba062425743cf80ee06721deca7901ba286c59182090d221c3c248870b07790efe3778040850f0f3c0d041b7850e108c1df8349036e05ca11ec23d0e690b6616c83b4881300a408c8496869f06ac245816b069d10161c48023012e06241ef406780ce11b403b80b683a3154432081d10139100616281a083c307841f9855287fb029c33c42b986ce0ed20f6c35d0c1a0ed415c809d08e219e20bcc17903d906660bc8538820f05e4083408182f202020b9c17902e505d60bc8174820705e40814001833200020cec19d000107460e8800083c3078400043f987f200021fac45d00010fce28d8000839f073c000407780ee00020cac1950001065e0cb800080fb01f400040f181e2000207fc0ff0001077e0ef800083b7076c00040e781ce0002077c0ef000103b6076800081e703cc00043ed8a6a00020b5c16b0001063e0c7800082cb0594000416382c600020c3c187000105a60b4800082cf059c000438d8db60e3201ec6db00790f7636d856680471b9401143c98dd2008a1dac6e700450e9e3758022872b13ac0114389889e008a1c3c55f00450e1632f802287070e140114381870e008a1bec37d00450dee1bd802286f3156c01143738ac2008a1b8c47500450dae1b9802286d30de401143678cb6008a1aec65300450106020802286271b8c01142d98706008a0d3c2d9034d02fe18980be86331acc18c42919bea0a4200bc313002d0d0620c858c867b0c845f8433b899a1eaa052c0a509610ce64cd88ba86671abc33f432d8e761fb218ac6af083d022e190808a861b13bc217430b863e147a07bc32301ed03e634280f88613136c392411b802a174205dc0bb02350c1619189f886070c9471142fd80be0a6217ac3290d950bc620c849885d31acc24042e189de2032129c58f04a50b262f68770800b16dc0024223844610ea163c015128101ee26d807a858b02bc4444093860a024a15ac0711cc502fe03c80be822f045c69642b185622ec2089c11300010abe24e802281bf037c066879e843f0c9c1c94037806e00e43f4879c83f301d410f80c0831311dc01140a19332253a048ca15004500d601a81a512520b6c12b82ef07fe234c1cd83370312000407089570402034c4698071062e02441cb83b306be199c585822f012a025c2fb83dd07e60fd4050418987fe234c0fc83f9056a06242238dd483bb1bf449341a5862e1bdc37c81dd124e120c16d890505de095c0388929034a21a44cc8336834b0b2c45f88ed072e22841af88dd06aa1aec4b28b0b11720d0404f8abb01c606943b64285850a01c44a38926850b2414157886b05960c6c162800105c6031c10c8285133224b2162c94d10d50abe435831b07f20c14000894d120906860d080008337066c00042ad89c614a40014297864e0cb460b428988de19f213dc3f70ced097615b860c84a7189430f8932849f1484000407f80fe00020cfc19f0001091e03888e083e309c451a829883bb1bbc011407b80f6) (ReplayFast.packedGroup 6 0x1bd41da429f920a132c2058453086202242118419053e21aa205c40b124e01c448287eb09a610c44358323043202242118419053f15e40cc844f031d065e1ae8674831f0a7c08880c1045206540cb818f00ee01f404e839716021082205c6fd081611261fc86d888171b643f58905011210c4435850108160d4c4508e650765102e3f58501120a134c218886b06462aa2044c0891baa11242058904889302246ea841f086221ac22485e30a1a132c37e892709521fac19181bb0af2080421f80c0895310c443580e108a618e4553835311420ce61b5833888a710c4435831708a50226254843110d612b44438089088e1a5c48280e10a1a1b6427c83c909960c5c1b588a106a62a9a256c4a9058613e436c44a98dea0222252c2af058503b607681a0886310c434c8928821b043429544318dde10c224ac3130aa510c621887eb08c70cc423184990725118e198897c88631bbc37c843108c60e3c1af832f105e0c9c443836b093222841698d571222062437b8927090f11bc238847f8aa602d433c44638df235e41cb812f08c624445b7847e88c704bc0e08431065e20bc23188db0612035c23f4463865e20bc193888708d6138c23180b5014e18d429685291ba911fe34f890488ef0e5c291867888df1924010804088d304941c0809d03be0e5a017c02f00fe06820b2c7a902ca0272231c46b065a2924010431d863a1aa45be400f8736077c00744318df210c221ec1df013910c61c9839b11a61bbc1bd40ed825e03b42a983d103390e061c08430824b0e0c092443182ca0d2a1eec35f07690efe1af849906d60da4238885b10b2154c29582d303120f9c4338d570fad0ebe0978396873b07a4001435188de19e21a7c36907690c361b4835d07690bd624c82a285db13941ca84ac85d703cc17642bd89320ed20a0c1890791010e021801107bd01d603a843d0862050406040fd80ee0da41c8832b0fe2106c1a78a1902ce05ac3ef88e7057a23840158d8501fe11440d0402b805604b407e42bd80b6118c05b42a380820ed2143c1db16b509ce667890a84bf0c84041425986d20e62078c07d01e2068210fc369043d049613f834881d7048419487f10646191c3e78d6f114d002e41a88e11252002c110883511c217c40758259122d002e494883511c208bc126888d0016245c11087f1022a1fc418e8124801724a430a824d111a002c3f8831d045e14ec08581258fd21a74438400b824a002a12cc7f105ea223412c84c70d4e35841e9808e84b31a6c485425180ee01f41f182a30fbe059c3d4422b823213740978e49034105261438408821b004c001867909f20f7418940df8b1e0c1c0388013166e09c2039c6750027004c05a82d4802701cc27c801303d2187205ac6ef008d004e02386ef0a2e183c2808071002501ce28b80470c1e140403880730dde004e2db801280e7145c02380711a62011c0388e0d08d60fcc02381490c1e140406b8073092e19ec26986ef00e220d43e4846b07ca16ec13585ed125211a456182ad0bba08140e08143091e09641d14073808e1bbc1f984fb00e209cc438807305820aec3238351114d01ce02385010dde01c41f980d708d6234c156842e808f011c1b38009016a13e418683f30a2e01c4139846b00e60b0c1568003096a037c16f890b11020f1c3f240df8a02037c48b8871161e1fc206fc501028e219c4f887d6816b011c13986070cde0024235843d00e2239c5608863054202660a38718808f0af4053804680e7234c1bd80b4808f01cc004843d0c1e375412f826b0be61df4561820b10c6011c05a839680e7002423585ed0cf500262db8149087a183c28080710012004c03988db120a133c04c860704e6375443589c907e502660398009120a236c0088911013212dc2a08022813310f408680a71ba901ce0398e450ba636ec0208495104501ce0538073087a026415e87668133002403988d500e21404307801304e6051c42f407380e214043078009002601cc25a807b0986133c3f2890103d20624001867108e212641d340738292183c2808e3701320ec41d782df0f6201cc2cd82070aca13d427c83f305860d6444086d51bfe1adc06f40738c1e140403940998c1e140462d859905be01ce34386d50aca0d641f9401391c224a448585d3099e0ec462d40098a2e002416a40118312008a004c0991b76046428b843d014e37542818009002600443b381510f1601cc1ac8863052e08ac6ee8bd480e710f428b80090026140c0a880110f160e743078501145e1b5410586870d121adc35c88630b3201cc11540998232145c21e860f0a02029c16a8dd50a06002400980110ece1df40a8839d0f16174c04c86d50d0e1a2435b86b90b3201cc020849481330d641ab886311320cbc41640738d4e130c1ea83af00e602620a8c18902a102d6282848711a5011e14b8273092e02d4128882d008e01c4525837b0dde0a764468a03114d09460388d7b02ef064424c40b5871e02d41be836b09320dec05a82730d3e10f403880a7057a05da0fbc6a503ee08e454382f882ef2c84009801100ee0a740bb82eb000102d634f846b08ee0ab437782d4808f029c05a843d00e20944115804708fe0efc0068071139602d430783f30dde0c063f8892911c2035c6a440b588fe0efc1f08273087a0c0414b80b5021a128628180968603)))) (q (q (q (ReplayFast.packedGroup 6 0x154c02085010026071c33e82df060e035c27181f6826b11c415783130c660ff45ea4065893207ac04f836b06be0c942ea86a900ca37d424388a505a6301c51b86ad181e231c3a440658d520d7c19285d51bea019416986bb180e28dc3568c0f10ee1d22076c1eb026a01dc4088409003211bc2388679008e03b2221c49903d604dc16d8b4088630a0c3804413896a013403d40658a82062444e84c7022a24fa02bc0650822015c14283d11119104640e87d307a30cac0f4825880af019402b87d90dee1fbc03988d303b30d9c1a7407386d20e5a02bc031139601cc02b88f6838f222c1ae81c680af0dac1b48875037a015c42c407383b20e4c195807283b30da4039c6f7102101960188073106a0a140f4806503b20e5a0f6c3890769076614289cb10e20c6c1b5808280cb00c441a89cb10e2082c0f482ef026a242c0328396836f0e541e4406583d212641e88077033e01942f388e10762133c2e0838903b10196280818909da245c05b84b900ca358c52d407380e6272c3e986f70fde11bc09188d306f60e9c23b82af014e18d46eb4123872e06dc24c4073882201cc3e986f703d20f9c2eb811f03ce07b41d3855106ba048a0f6c1e7072a0abc3be80a703d9079e22f8444823f07a41be81e7093101ce01880730dee0bbc0de8413023e1066437841588de0ed2209c36b093207ac041840888230bbc0de8073082220a440d87d30a2603841ac81470dee240c2eb85091045104617781bd00e6104437b839703d2234c3f287d70fde0d9c1c583a703121f9a208c031093207ac37b88050811079e23881e703120432204c86f08de11c431983fd08fe0abc43142b788da15fa039c2ef026a01cc15b874509390ade0978397025e126424e83310dee006423781b788e218cc1fe847f055e375a039c2ef026a04bc15b840905de04bc37b80210c920e5c09a812f093201dc1cd833707a205f40db8072856f04bc15b84099052206c3e9814707a20e5a1fbc6f70bad0f46097836b09320dec0e8839a856f04bc37b8397025e0bbc1b5849906f601dc1cd833703a20fcc1fa817d0b4a11bc23882b707fa12820e8c07703420f3c073814d07a2074209ac12f0d3e2d0408c812f07ce00a40a484090a56066c1fb813488170dac23443ff86d60e5a1d9c04107c219ea0f3c1e7115d0e4637b8014870701043cd43818c06193a1aac69911c105fe1d88a9702fe2c2218fc35d00210af626982958416259a09cc1890022154409c83c8850b0b9c3f8421d95a228f20ecc50114b6004448b41b98d3e1a5c43841af841617540ec4153824a0e0404e41358aa2054c0c48134834b0e0c15c417188220bd2018c1af00610286194836d0372341c4694031814200c472c40b5865209641b483291716234a050c0b5014204843f58171086221ac19481a3905a058205ac887086221ac18b8031125205c41ac895b014205c4218886b018e035407087eb120a0cd44cc83e7073215b424c40a1886221ac018892902e220bc37b8927034a0da405a87eb01ee241410e83e5054211ac1e480a1055e0d9c1ae88d31baa117c0d1421d82e210c443580d511b62bdc18440b586560152050c031125219e405a80a70c6a028429641a5910e00c4494843110d605c41e387eb110e20bc0188929086221ac0d2890513320f9c37b892708de0874295847105790876009867909da008a042c35f010a12620b8c171035f00c40d7407580ee0684000816b02ce14dc14a80750356105210cc0c7033506e61948390836f25441834171825e0e5c0188929025e05c445081b9120a046437781b6829304641f38029029106e60188929086221ac0a386ef072e06de1af8031125210c443583550d760b3424c898d079d05c6097803112520e5c0b7c6ef06d502861578dd4811305ac1e7819d07c608741a640318062110c0444031886221ac018808d110e028456d80890c52184c6ea86970a3208640b8816f12b505c603886f3124d05be218886b055e0f2427f836b09320dec45081eb06a605a403b81a1020a056e003828f02b5016e1b583b4806b03745364031806a20bc044843110d62fa431486131baa1a5c482805b0fd6086418f895b16da221c45080310765016e21880890d2e2fa401a882f0242221c37e8284806b02245f48035110e1bf40db4031920a10c443580dd026e2864209828302de11040b881b9043a06ac04e810304c626843c288db0756016c01841b7811218a43098dd507662fa201ac431105e02240db83ff026e2fa417783370dfa022434b890517d209d4218886b006a058424e43ff811218a43098dd517d21fac37e81e38a3207a40f141b7811218a43098dd50d2e24145f4882f086221ac19088bf0f7a244425c81b7058a221c37e83b38de61292162c0dd05960c6402984ba836f02245f487eb0dfa06da14fc4fd079e08b624c839683bb12641e441b78242221c218886b105e022431486131baa1a5c4828be904ea14640f4803511420d4c37982af0aa2154c27782c5034205341cd4035886221ac1ff80350f7e1062044c697086221ac482840b08a6077422480891336048445088f3110d022620581dd086221ac417844901120484443828506a622840db822d0765077614f81dc883303ec1eec3dd11910a7e482840b086221ac059829f01c20484443843b105e0084464864906be) (ReplayFast.packedGroup 6 0xc340c141958062095c001818b0dfa21bc13a841f088e048c19b830d10c5062e2ea8139014a082c2e08051002e1f62099c09b031602cc0ed81330062030c2ea8257000624243e282c710de132c14a80c701c603443d28afd091a0edc0ca86d7049e0fb45dc818f03d906563e2835b0db213d430783a50b35062e09080310186000c0c586fd012d063e1b5837d093201dc21a40979212025c437418b8242076c12b866b04ea20441cb846f03c1030e0018211000607cc018818b103620a43e980c30402083413a8579021a046c0c7841f088e06b4088418b8dfa175c13a8579021a046c0dd818b00ee065411641bb8376048a0f9c00303e60846059820c83e7000c0f9820d8dfa175a0f9c43b03b609d420f8447072e07cc3be41f9853e0e1c21e41f78c920f720f9c35d03c319d4062c0c5060d06ee0c7835d1a7906a6135828905e906460e7843c82eb01040b888e0828b077c17a41398646014401241338876076c18882590379048e1c9839b03be126208dc36b034a0e5c1e481b3087904361bd82b88207138426f40ed872625f424c40a386ce028a062c3510931028e195836903a60e6202cc7150ef201642a780a30ad5030e1918ac30c1e06ea057c3b9041e26fa052c0dd0579026e37e8002812f046c44540578996038426b405580a62f7c51c404786e20ed2001c003072605dc001c04700060cd4173832f04ae01c4018869700aa06240a0836b09320dec1c780570db219042a9860f0c52138c0578bd302b6024c06181550c8e06a2049c3cf17c6068202bc055028212641be836b06be062434b833505ce0ca4197825706220fe428c844d0186040c0ba86d703f204f410882d305f6191c08588630966031405283a880ab0cd4173832f04ae01541cb83af11a6019406180570db2184c31483c9055e191c4314057811e0e9c1c2805680ab1a5c19a82e706520cbc12b836b06fa12641c781330126030c081809700aa0cd434b832f06d612641c7809302060ca41be81330a3205d402b862903f203140528420812f12641be836b06be0abc1898175012e1b6430986290aee3a446d440978dae03140fc847500ad024e1fc807300ab190438e85528007011c001832b064e0b9c0238369069e12941618397011e04bc46986d905060e14309816110c5000e023800300a9023e28283968007000c47b4057889a024a001c0470006015634c833680070cc409b804700e21a5c1c7837b09320dac1af83110062015409280570bce17dc04b808f09ca004409c8003015e1b5c25584f300661474202408f8d2e008c324808e812f1044440885910f60d4c0d7408f87be04f4169808f10520b7c105835305e5023e16982f911e608bc40d8021011d015e34b835f0a820624157831300ae22042bb8a5f0449015e34b80571052020c16f4057824a0b4c09e805709720be45f288f3045e0f4c40d8969012d015e415808310cd01561fc81d0808f015c05a80ed00aa015c023895f075e20b41cc887103d2026a076c05502ed026e0b087f080ab015c023888d065e0cd43f88055075e21c4032816080ab011c02b83350fe20cbc438836b02c20e3c24c835f008e015c197887105960cd43f8807700aa11c46ab80b7122e09a40c4831f068a07844734055871e12641af804700ae0cbc43882cb066a1fc418880310d52232c3e480151aae245c0c4809b08da238417d814501d9011e02b80b5008e015c37b8015024626d402a839906ce04bc1d385230cf20e9c157895f07fa0432091c0570dee00540238335065e0ebc1cb88d306ce0e9c23b82af014e043631a88631bae0f1c5ea4065846a0d22023c065008e12640f5805706f60da41b5810d08e211fc2a9835d002619f40918190824b043c42d4123802617641af803104ae0cbc19a80c304ce0d0435d8357022209dc0d6833f0a2e0b4c22e4065808e12640f5805706fa0dec1b5807700ca0434238831f0aa6004c0c5410d8722015a04dc0770aa602dc1fa826501820a64304863e80cb23bc03b81eb072211c44d6810d0aa604642784047893206441b48189062612640f5805706fa0dac018825706220cbc19a80650136030c1ab86f7002a11c424b8679021a13c402383bf1cfe2a8a04dc057065e12640f5836b00e60464350407380ee0f3c04d81a080cb0cd4189849903d61bdc091801480af0194039821f10e20da402b83af08620582039c05700ca20d4018888d00e60f2435483250baa232c1af836b0932229c04f841305a6355c48b874905f608342a280ed821610344854073911a1aa441a8325119615040c48917098e045449f82e906be0ebc1cb8125161a07044538c6f0af9019602b80650dee175c03980ed074e0d9c38040ed86be0dac1b48499103e20740f5847105a6154c001847f0026010433e83071aae138c41540738dee175c0398397055e234c29183670cf20ff42e64073855e126418984710c660ff43be406580ae1bdc032821f00e6234c07681d910dd03b601880570dee01941b483af064a090a032c03100ca0f24157839711a6148c076888b06ce19e41fe863517a903b61cb88d3054a07041d780ed083207dc34f83250baa0b7c00c851301ae11bc23b8c270b6207ca0fbc189048904961cb812511a503b61e383ae80cb0c94018813706be0dac24c81eb088603b4032888b08e204d4209847f0006)) (q (ReplayFast.packedGroup 6 0x23f445340978062082c06380ff01de2fb417287af059a214200ec01d012b1bcc001409184a20682042c0f5029100f600181bf09da0e341608678803b000c37785d700e220d447780710d3e21c400187f1011a2234165801d007a021448b8d57063a23f41af822f114e1c0411a80da810b0f8426e80910bc2021416a88d08123117c2328582810b01c42f088e6807b00c403888710fe2223400186a311c201ec16588cb0b0a00f448b811507aa0ccc6ab86df094500f626e8033007a3274115403d859600c419185c706ca058200ec071011a223434f8871000611ac02882a10be6176424b801305aa18d405381810a5614b401e81eb0a520afc15d8917007e0bdc00e84070102099414c407d8dde000a03cc2791871017e37a800280b7027413f834c80ab0c8c10e4051825e046448f404986f20f22017c1870699007e1b584148037028c1a7400f86ce19d2001c00f0df2000a007c0030062003c34c801b003e00bc10f888c805f0124177802e8093264c46587c904c62f6c4708249030500be6cf888d0816229c4c982d30d520c9426c85d511961f2401788e1063208dc0b8402f8bba28dc1d8833b00a60814065845b0a5e15f200fc00f0d32118c3f8401b801e1a6441a805f065e257c1cd836b0932126c05680b105fa18240f8401786be2a12007c0030062006c241869710e21f24007801f0baa0c84105801709b2072406a8050802f1fc44388017111a0cac4b5825e802f21c4105825705de0b2c00b82f306a6049437e836b00470a8c499401785961fc419085d50b0a08e400b8ddd0206245a00bc5d5002d007e00d869710e2007c191848b02421fc200fc01b0d2e20d400788710006007c26c80d500460584100836b01aa04dc41a8393072e0ca444686fd0982175c48b83c903660de40bc82d5015a0302011ca8b00b5007e00d8697106a02443f8400f8062006c34b88710006007c3f883230046082c448807d111a01242e382e5001e031c446836909b207b403c8a3906060a9c017805480f3060c470400f8fe201f444684d9001d012616688a702a6077c07e400f90e21fc4191820b06d2120c0078049072e070402a404990e2082c3f88323158601e44df842b0b0a22442ea87c905a2021402480d905ba0eec4cb875b04661c8c12d85a911fe0aac336838080930b9409f82cf0092265a042c8710fe2224410582570f92042c04285c705ca265c09d8e4e810b21c4166830f114e1d94378407d84ae0bbc19b8122805f114446587c90382072c0e2802f0342066c37688e700fa05a438181ef0fbd008e00d8697106a007c0018031010a367c41a817500820ecc1c1811b07ca10cc16a814508e623ec0398022810b367c43887f10646048c194888d0596232c2e381ba80770e2404a401f8062006c34b8871005200ec41a820b064217540ed813711961f242418287111a255c042835f09322c2c45c8077046202e40d080e511f6007c6f0818e810b076c1cb405986be0df41bd88b9183a38fa01dc1db02420cd43ab8085111900761b18d448037000c01880c3003621c4485801d0fe20c8c01d8003099a00c441a805900b703ac446405991961f2426683230a1a0b2c60a8035039203844d08a3d0762081c2fd81430386064c02c401d90e20074190803b8416015a00ec87101c220d4090833509162234165803b05c60d4c092836b0eae074c1b8801c807720d4265850d01c2232c3e485bf13420ec454488e1091e080410385ad1412175a00dc0c3000600c40628d6b0036175401d88650fca1ec45a6813904160724028c891067a0b94637856f0d1e0b3c70e403b8062030c062801b04ae000c01d836900a20b0c19280a514622f6c42f88670dfa0de41b9886f026615e408683970332027405882f108c210dc25381fc8077000c018801b1ad6009401d80b301362d3414a403b8062095c0c5809710b1006e001801b10ca20a43f28b4d02ae220437e85d704ea15e44ab816104020dac1a480c1164a10fc14d401b8006006c028815710360844161815706d22f6c0eb882b069607f4095837906e605ca00dc00300620844012813d0a1a35ac2c285bf0076309c067805b0fae21640aa81c913e2050c5298a6f03862684458801b0d2201640d48703076a08ec5b5405b8a1a35ac09e80250b7e033c613858500762d346678aa7151229540578353040e1c0c092875f07ae1644324805a818b030c0018121012206540768859012e02cc04dc6fd10dd025e01880210136192404b82750cea03141da40ed8062065407681210006082c02b81e1016636da0f0c0030062082c02b888103ee00820cac09101da000c018881b032a20a2076c31101d9065628684cb01c22a9c544835306720492061c0030062030c485887111961f240ca87f1064607842ea820b1306286c51e83b903e70b3423341e190e21fc4485883502460ca437e85d703c205d41c1860f024d0786438888d0596242c3f88323119628f410781bb83520e5c0e781df057202720d4c35f04c212620cac7c9026e10ec41a820b050e1754264888d11c2005c0c1c6fd126605c6020817082670b540d440c38062030c12b81330306048c19b8369058607b402381bb062201440ca80a50e32184c20f41bb849e07e20cacbfb083e218a0c1c003026600c4061819510ca082c561860f083e111c38c86fd1212) (ReplayFast.packedGroup 6 0x2444734109873e0e84455807b0211043619b88a706d60e4a084c5df1861017e02f8014820705ac0ce405d8dde00f2015c3c71039000602e8000803b00ac000400b803a002a080c01d077903fe164800081fb094c00040f5924a0002079c5ff000103be268800081db088400040e9803a12fa072c2270001038e1ba8000800b001400040df8436000206dc597000103662a4800081af103c00040d382120002068c3ad0001033e3d3800081970a2c00040c59aba0002006c00d0001030e20e8000817b088c00040b987d60002059c01d181902c61e28000815f0dbc00040ad9a120002053c2170001029620b8000812f0a04000409584fa0002048c1f5000102362f68000810704b4000407d8796000203cc5a3000101962db800080bf17bc00040558d2a0002028c3c30001013e2f88000807b1bcc49940358d3a0002018c36b075d00be34d8000803b163c0004017839e077c1f1809d04fe00bc0a5400180be0002001c12f075e0f8c03b83cf012606841a3802d053100060018001003a34c400e8051000300d40008321002e0c4418d83e910d9000600186ef0001006600c886e8003005c097803500620254000804f126600f4416806504a2034c105847112a21314470814f0b8214ac6b4819e809f000404a8017025e00d401880710d320ad41fc86d9058e025c3078e8916be028c277855117da13f410c403d8002025401880350baa095c00b8933114e272c1d7828710e2082c0278501033e004c01e8213073a11ac47084cf07622cfc4ee404f806200d400080951266272c438820b002e000c14388110d82232c3e4812f0baa1a8c28488e1076206bc4ee80c701a2038c0d3819b0e0e28dc2ce815d0e82161c03c4001812a005c0978031006a175400186a3050a134c2ee80831196013c03e805504a202141d780d310220d7c04f87490d1e0aa40d583471c4e0002041c0a50569013e01880350baa0a14269801d00061a8c2ee8095002e04bc46588a7126601f404283af182e0d7c408829d02020a442e18e910fda1d7c02783db16f20d5203ec0310416175426985dd01ba28fc50d8bd903e501964388251066203cc00081671a4d0156097836d0836067c609807c806b000c3778017025e015401880950bae0214038883511de0a1426980dd006a020c046812701a6028c03b89ac806b0374038803500ca245c05184e308d617cc29582ad1581023600b88ef050a0374269812f0ad20e5c00180310a02020c09380a308d6125c2ec855305820b54274838c810701c446587c90c1e10b42ec88e10ba60ec44ee8491040e083c23d847d0a2901f609788710db202245fd405580061bbc00b8699106a0cbc24e40178006005c00e8d31003a005c028c00300e225ca00bc07d006201542ea8257002e014400186a3003a0a1426980d7064a17745ec8c0117ce020c1f2809500321a6414b846b111a070c04682d50122004c0c6891681230c6408a82d705fd023633e867904d61924138408380a20a1406b84d3006201542ea832517ce30045ec85dd002e0d541d8805317ba01946a48a9507de109c102808308fa1dca041c051050a035c269803100aa17541928be717b2177400b850706aa2f742cf82050eb1015603e805480cb134c5264055802e015434c8835012a0cbc2eb839314960b0424b405580a20a1406b801700620d542e989dd0d32080441a830112be0cbc307849b0735005e03e805100620a1426980d7002e0c9402a809501d2021202ac051050a005c01885d501ae140404a8085067a2fb40b0860f0db20194446401780a20a1406b8083002e02542eb807108d620d451d801305aa06342174017810602542eb808500e220d42358a3b0c1e01c446587c900a202441428031011a223416580550b7e1ac41968397002e245a02ac2cb0a22141c06b84d300061a8c0188055041e081c515884102f612142c980bd0d261af43cf4091850a340c0468baa8107014414280d709a600c40418095149a028a041c051050a035c26980030d4600c42838511012a175c04280a300e20c8c18285d3076220d43e488cb060227741a9817f092202343078201041e081c088810f0d1211f4446879f0e0e08d40e189ff0ef60d7c27b86e080a3272c00186ef00a2095c04181210379020e01880510baa000c379808501c2082c04189dd0a02028c2018091012e22341708916812f01c4090888a812303845f68030810b0ad4438408380621754070820b13ba028c2848933052a1b6425c8e8903c62452028c00300731bbc37985d700e223bc41a401d80061bbc0018039003a046404285090de6014200ec0030dde025401c81e907ce007412b805100e2079c041850908d6145c00988e70cf212f4324812104e1020e01c808306561652041c095003a06e4018825f00a200e40f483e703ce01c400e825700620e5c1f184710a56145c06f8e5e80a31a5c499403980061bbc0dc80030dde025401c869712660144018801d04ae2d64048808300cb0db40324091850a007412b82db066e068a01cc095050a007412b8b590122028c01c80c701aa046409781a100ee0ddc1d740398062082c51c8039012e0b92051c24711bd025e01885d504161a3c2ce839f060628e41848d17054e23340ff4091803a0a1404a825716b20b6c001833703460464408812f012e08ac34b8091122e))) (q (q (ReplayFast.packedGroup 6 0x22340e08a808033005c014803c802f00d400c86ef005e1bdc00b4001801a07a42778003009e0cd4000402d801a07a427780030312154411f80891641005e0058003002e00fc00e890910de0e2c48a400180d223e4000805c803b003427780030a1211ac0468aef073a13e459040198dee00bc001801d0052006407b87ee803b003400e8908802f003427180168053003400e4017831201340ee400d806a1be400b800d0df200d4146800b10e20f943e48003111a122c017890b0996143407080ed106a172c11c80570412080c1d1848e801b00d400686f9002f245c4388003005e09ca006c6f9006a002c3f884d9000621c4191800d002e1bd41b48647114e07f408587ce802f13640758002801b000c3f8887101aa0c8c446800d0dea1bf40778016801b002c446832309b2232c41a82711a4a0acc545830b178204c2001c003008e0104438800b001a000c014890b09de04bc076883506420124143888d04e2192401681030a0200440748a01018e01641da402d825e00b40494049801a007401e402989de00a408c80c48083003400e8003005e13bc37786f7008100b61b5802c808305f4081816f075d00b604783a6800700d4001800d003a24cc01680410de6010e1b483ae8083002c41a888d066e010a016c12f003a00f40334003801a010412b80a907ca00bc00e815f005a051c37786f70006016c00585cb0f8a222c3f788c70bea08e42698a3f0412080c1d180ab020100b600e802c808703ec0914041801a0fdc00ec08d00850036005800d01da007437c82711b3e1924032808d0ce9003601a800c801f003c04e400d801a007637c8d9f00ca023437a83690cea0e5c1b38190802f005402780ff002e012407e819711cd005e027835f093216bc585400d801600340118017066e1be44468835114e280c09140178016132c241804f01de007437c87f110e2037400b80d3021e239c05e811100f203040fd842104aa08a41d58077012a064404e83fb07e2058c0cd8c9d1356245a00bc0dd0996005c020800b01de02c403283ab0222030462c849304aa085403b89170a02025404e83fb024d005e211801700831bf400a4017801603bc02780b100ca044412a828f012a0aec13d400d8046120c020836d0882106c37c810f11ce005c00640418df2094402083370dea048a020c00b009e03bc14983d9039a09bc422806102da1f7a011c02f1b7d0076077804f01060142006c283143205940b38075003a0412005c055006a0034090800a801b0034017800b0082242c43887f10046014c05388e1106a098c32388a705b20dc401d4053819605c402989330c8e229c37e803a80470104005800d06d2008c0f6819f00e5008e1b486fd0045014e1b881588083002c0068369012200bc029807f0132010406180f70d1502661ac8cd91b7d024600583110f6e02a203fc099005e002c03f80ad014e046a03fc1710135014e005800d06d200bc02986f903da0244039c12f00160ffc02dc0730585014e37c8098805b00bc68c400d801a1bd4017800b01b202b405386ef121621c414288e1106a12045a680530c8e229c1b6813f02160904380400d8dea00bc00580d9015a00b44e986ef12160a1445382cd001a28f2016c02f06da1e04220805b090200b4377828511c220d406e8053019e04fa016c02f08820db409780db0836218c1fa802c80b72194220836d025e016c20d8719012200b603f81a1033a030401681670209029e12680d10652035c05340cf82160c3c1178a390402043c12880c0815b002c18880a901ae093406880a7814e09b2054cbab16b21f5a044c2af0bce0772005c055001501760548106801700d4005404781ca0cc4175400b8256002c056805d011206f4067888d005e242c4a68353008e229a067c0411b9a0d644a680c3805e010468c408980ba02b4005812b01122234245802f1216033c479803b114d0226044839080bb02b4005802f0256030c0de86ef1216223407082cb00ba0b94006c201007a00bc00680a580ca029202ec0cb00b902b6095887113a6026601786f701cd011e1b580470077234c1ff400b81be02b4005812b025e00bc07183ff02460cdc01d809100e6040c2a984ef01e102461f983f50132067a01dc389012200ea081c12f00e6154206fc0ad0016037a073c019008300340b8804081bf04ac09780e307fe048c19b80e701be01cc2a8855301e305342004073825e01cc24c83ae81cf0fcc1fa80db10c60e2401dc25d0075037e27782b70aa215fc24c82af08960452056c00b02561bbc3798933015a00340d880f30cea19f422c842508e2067c4738bc501390366065812b00bb010c02e409384a203c408181a101ce1f7c0d580de80b7020c048805b0e31010e23580650cf9010602080428113010406c400b8876030c005812b0062033c089802f01de0e5c04484990106024403b829902b606b41f980928187002c37980c30029019e1d780670931002e095800b002a11ac05c400b87ca095c37b800a80b70fcc02d40d381a614da095c0550dea1be40718d9e80a3014403c41258df221c2071c041001a019433a40cf86e2033a044c02f01de0494071405b82d602240ef81cf07c6016a093c55d036a12ba052c0a5024b0f34060411b90ca1f5c42f8a31103504560f68862819f092c067403b880a032c01d410f8106) (ReplayFast.packedGroup 5 0xc10480cd07aa0b0c2a0801709460ac405d8342805b0d64363864719a500ae1b4802a803b00340088013008500660068013002212941b48001001e001c3eb886f0016000442f80db075e05044338b6f07aa219406484550cf219241ae8367002e218c4698541023900460008013001a001c12b80a9066e00440058001006e008c019812306b220b473f83c105c603540668b4d0fc21f6401681510472162c74e80028023002c42f87d710de21645fe846f0022219a007c00b006626040a8801c8013000424c847101ea19ec0048494800f001c2eb8013001a003c3e9801906d20ebc323881f005706943804019802600342eb800f0fa6001c0158018801f019402f80b908e212640db800e800f002c2eb8013001a000442f881b00da172405a8013000e0062006c013001a00e437786f3010a0484005805504ae09c444686dd119100e600686ef0de6004c00080a304ae01544998039025e0ebc5a0837708e201dc05b80af00dd00e602a8871050a095c06a86470612229c0e0876a804704243ee400d802600e4379800c803f1f843238894803b01ec24087e4801b0004006807b0fc2133c01787e4801b003400986ef0016175c038800111c220d42e480078016019402f80b1017203bc33a80f30756115423883ef008a025c137832904aa0afc0e68185000e0202006c5d7002601c46bd80b908e2017c21d83af06ee0032009c6fd00aa004a00dc4570015004e37a8013003a006c483401d920e002c37a8013024a008c09b8001003a16d40de86f90f92232c470888d106a13541658239003e229c1a9896906fe02fc2fe8360805b002c69680210f060acc327401d8016000419a805f003a127c1b381d280470494483800b10220c5c2fa81db003a0e5c1af8969025100760058001066a017c1cc849f06ba018a009c00112e21bd40118483003a004c054802d024a04a44e4894b0ade1fc200ec0230906000400e86f911c21fc41318013025100b64838369072e07640c8401d8dea241c00cc123066e017c006c00d002700040094017801615c43468314802703bc00a805f01490036005800100ca02c407780c100fa044403b825500d609ba000c0550001000e3f386471139000601a800b003200ec00b88cb0f920034001887107a22234017890b005a004c00080e1122e24cc41a8271097211e43258491080610a428386ab1a4a045c4ab4013801600ec00b800d003a00fc046846b0cfa004c0c682d4807700d400b87f111961f24006800310e20c8c00c802f1216134c32388a706d6050448b803d106a0b144468283007500f63f8887101aa00a6453836b0282245c3f880a107fe)) (q (ReplayFast.packedGroup 4 0x141af801106b2232400485d7023e2c6c1f38828800b002c0088359000207a40198015000a21ec44580190c92006c2a081891106130c00b401b91160d9c00d8883071622041f381c70aa1006e27282ed03a9006603283a70cf20abc1ca847108ca2f540f2809c800b002c11c80210c920e9c1578189072a001400c88df001e245200cc67908e2119404e8019001e07946d4401983ca1d9a00ac009026e104458d802f1051004600481e9024620441d7836b09320dec0e881470232006c414400983d2017c19a801500120e62003c6f700162164000885f10de001c40d81bd047211bc00788670312139408f83a6801f002c2e486a507aa130c4b080f905f23a741af868d0a160e9a003c1e904ae017c0048026800700340098003050a001c05980b50002015402188e1106a03543238309003e229a003c007004a004c001828500020034007805510e2035432380290219001e00580130d4a0034000800f00060a14012805510e21f2446588e1111a001c73f88a7180e0ebc005835f093206a417c809f047a012a001c6f70005001e009803080070004009800d000e095c05480110032007400188df0fde03540168309003f07041ff400380160004007835901161a944e482ef004600cc015801f005a1e343f287db02a20b3435d848912ca) (q (ReplayFast.packedGroup 2 0x4c006800307a2002c0098003001a00040198005001206f40088007001d004600280551119003e0008055001623841388835122e192411c800e8013004c0068003066a05dc21c40078312021a002c0130006003437b8007001206f4005800103d200cc008800509320054445813508e2006c23f40158016) (ReplayFast.packedGroup 0 0x6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437688 : (runProg 6 (evenMask 217) (s2437688,get4 s2437688 0) p2437688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h58 h60 h64 h88 h94 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437688 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1866,(R u37 Z2712 37)⟩,⟨⟨(R Z295 u69 69),Z4041,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1053,(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,Z1372,Z2329,Z3318⟩,⟨(R Z675 u142 142),Z1591,(R Z2486 u128 128),Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,(R u101 Z1899 101),Z2781⟩,⟨⟨(R u7 Z340 7),Z4059,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1127 u94 94),(R Z2194 u171 171),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,(R u60 Z1409 60),Z2365,Z3386⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1672 1) 37),Z2586,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,(R u101 Z1941 101),Z2801⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),Z2230,(R u57 Z3118 57)⟩,⟨(R Z571 u140 140),(R Z1470 u157 157),Z2382,Z3521⟩,⟨Z758,Z1749,Z2650,Z3929⟩⟩,⟨⟨⟨Z183,Z4023,Z183,Z183⟩,(R Z996 u148 148),Z2049,Z2850⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,(R (R Z1310 u58 58) u154 154),Z2253,(R Z3237 u191 191)⟩,⟨(R Z623 u5 5),Z1564,Z2427,Z3645⟩,⟨Z799,Z1814,Z2674,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z315 7),Z4045,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1064,Z2132,(R u57 Z2924 57)⟩,⟨⟨Z492,Z4136,Z492,Z492⟩,(R (R Z1389 u89 89) u123 123),Z2340,Z3323⟩,⟨Z682,Z1597,(R u57 Z2497 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,(R u37 Z1910 37),Z2788⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),Z2214,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R u96 Z1425 96),Z2369,Z3424⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3916⟩⟩,⟨⟨⟨Z155,(R Z4008 u22 22),Z155,Z155⟩,Z948,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨Z443,Z4096,Z443,Z443⟩,(R (R Z1206 u22 22) u32 32),Z2234,(R u64 Z3162 64)⟩,⟨Z583,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2401,Z3547⟩,⟨Z771,Z1754,(R u60 Z2655 60),Z3935⟩⟩,⟨⟨⟨Z187,Z4027,Z187,Z187⟩,Z1016,Z2053,Z2858⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R (R Z1314 u58 58) u154 154),Z2260,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z632,Z1572,Z2435,Z3665⟩,⟨(R u96 Z803 96),(R Z1839 u164 164),Z2680,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u22 22),(R u37 (R Z1888 u5 5) 37),Z2754⟩,⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1108,(R (R Z2141 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,Z1394,Z2347,Z3328⟩,⟨Z689,(R u96 (R (R Z1653 u88 88) u94 94) 96),Z2547,Z3897⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z919,(R u101 Z1933 101),Z2793⟩,⟨⟨(R u71 Z365 71),Z4083,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,(R u96 Z1432 96),Z2373,Z3445⟩,⟨(R u71 Z739 71),Z1726,(R (R Z2641 u113 113) u123 123),Z3921⟩⟩,⟨⟨⟨Z160,(R Z4012 u22 22),Z160,Z160⟩,Z964,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,(R u57 Z1245 57),Z2238,(R u64 Z3174 64)⟩,⟨Z593,(R (R Z1499 u89 89) u125 125),Z2409,Z3604⟩,⟨Z788,Z1763,Z2660,Z3939⟩⟩,⟨⟨⟨Z247,Z4032,Z247,Z247⟩,Z1020,Z2057,Z2888⟩,⟨⟨Z477,Z4121,Z477,Z477⟩,Z1353,(R Z2273 u124 124),(R u64 Z3267 64)⟩,⟨Z644,(R u96 Z1582 96),Z2465,Z3689⟩,⟨(R u1 Z814 1),Z1848,Z2689,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3980 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,(R u101 Z1892 101),Z2765⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1123 u88 88) u94 94),Z2170,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1402,Z2358,Z3372⟩,⟨(R Z699 u94 94),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R Z2562 u58 58) u178 178),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3999 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),(R u60 Z2226 60),(R u57 Z3111 57)⟩,⟨Z547,Z1447,Z2377,Z3488⟩,⟨(R u71 Z746 71),Z1732,(R (R Z2646 u113 113) u123 123),Z3925⟩⟩,⟨⟨⟨Z164,Z4017,Z164,Z164⟩,Z973,Z2028,Z2839⟩,⟨⟨Z454,Z4107,Z454,Z454⟩,(R u57 Z1253 57),(R u60 Z2242 60),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z597,Z1519,Z2418,Z3613⟩,⟨Z795,Z1788,(R u60 Z2664 60),Z3943⟩⟩,⟨⟨⟨Z288,Z4037,Z288,Z288⟩,(R (R Z1046 u5 5) u22 22),(R u57 Z2067 57),(R (R Z2909 u88 88) u128 128)⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,(R Z1363 u155 155),(R u101 Z2304 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z652,(R u96 Z1586 96),Z2476,Z3752⟩,⟨(R u65 Z840 65),Z1858,Z2700,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3968,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,Z1867,(R u37 Z2716 37)⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z489,Z4133,Z489,Z489⟩,Z1373,Z2330,Z3319⟩,⟨(R Z678 u142 142),Z1592,(R Z2487 u128 128),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,(R u101 Z1901 101),Z2783⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1128 u88 88) u94 94),(R Z2195 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z523,Z4152,Z523,Z523⟩,(R u60 Z1410 60),Z2366,Z3388⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1677 1) 37),(R Z2590 u113 113),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4005 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,Z1957,Z2802⟩,⟨⟨(R u65 Z424 65),Z4093,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1177 u88 88),(R u60 Z2231 60),(R u57 Z3123 57)⟩,⟨(R Z572 u140 140),(R Z1472 u157 157),Z2383,Z3524⟩,⟨Z759,Z1750,Z2651,Z3930⟩⟩,⟨⟨⟨Z184,Z4024,Z184,Z184⟩,Z998,Z2050,Z2853⟩,⟨⟨Z460,Z4113,Z460,Z460⟩,(R (R Z1311 u58 58) u154 154),Z2254,Z3257⟩,⟨Z626,Z1565,Z2430,Z3651⟩,⟨(R u96 Z800 96),Z1817,Z2676,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z316 7),Z4046,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1070 u69 69),Z2135,(R u57 Z2925 57)⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,(R (R Z1390 u89 89) u123 123),Z2341,Z3324⟩,⟨Z683,Z1598,(R u57 Z2499 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,Z913,(R u37 Z1911 37),Z2790⟩,⟨⟨(R u71 Z361 71),Z4079,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨⟨Z535,Z4157,Z535,Z535⟩,(R u96 Z1426 96),Z2370,Z3425⟩,⟨(R u7 Z725 7),Z1712,(R Z2618 u179 179),Z3917⟩⟩,⟨⟨⟨Z156,(R Z4009 u22 22),Z156,Z156⟩,Z950,(R u37 (R u7 Z1974 7) 37),Z2807⟩,⟨⟨Z444,Z4099,Z444,Z444⟩,(R u57 Z1239 57),(R u60 Z2235 60),Z3166⟩,⟨Z586,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2404,Z3598⟩,⟨Z776,Z1758,(R u60 Z2656 60),Z3936⟩⟩,⟨⟨⟨Z189,Z4028,Z189,Z189⟩,(R Z1017 u88 88),Z2054,Z2859⟩,⟨⟨Z470,Z4118,Z470,Z470⟩,Z1328,Z2262,(R (R Z3262 u123 123) u128 128)⟩,⟨Z635,(R Z1577 u32 32),(R Z2457 u176 176),Z3666⟩,⟨(R u96 Z804 96),(R Z1842 u164 164),Z2683,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z889 u22 22),(R u101 Z1889 101),Z2755⟩,⟨⟨(R u71 Z321 71),Z4052,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1109,(R (R Z2143 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,Z1396,Z2348,Z3351⟩,⟨Z691,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z2551,Z3898⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,Z921,(R u101 Z1934 101),Z2794⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z544,Z4163,Z544,Z544⟩,Z1434,Z2374,Z3449⟩,⟨(R u71 Z740 71),Z1727,(R (R Z2642 u113 113) u123 123),Z3922⟩⟩,⟨⟨⟨Z161,(R Z4013 u22 22),Z161,Z161⟩,Z966,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z451,Z4103,Z451,Z451⟩,(R u57 Z1248 57),(R u60 Z2239 60),Z3178⟩,⟨Z594,Z1506,Z2411,Z3608⟩,⟨(R u96 Z790 96),Z1765,(R u60 Z2661 60),Z3940⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4033,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1021 u88 88),Z2059,(R Z2906 u128 128)⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,Z1355,(R Z2275 u124 124),(R u64 (R u60 Z3269 60) 64)⟩,⟨(R Z647 u69 69),(R u96 Z1583 96),Z2468,Z3696⟩,⟨(R u1 Z821 1),Z1850,Z2692,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u101 Z1895 101),Z2770⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1124 u88 88) u94 94),Z2185,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z514,Z4147,Z514,Z514⟩,(R u60 Z1403 60),Z2359,Z3382⟩,⟨(R Z701 u94 94),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R Z2563 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4000 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,(R u101 Z1938 101),Z2798⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),Z2227,(R u57 Z3112 57)⟩,⟨Z548,Z1456,Z2378,Z3500⟩,⟨(R u71 Z748 71),Z1734,Z2647,Z3926⟩⟩,⟨⟨⟨Z180,Z4018,Z180,Z180⟩,(R Z992 u148 148),Z2029,Z2841⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,Z1288,(R u60 Z2243 60),Z3211⟩,⟨Z598,(R (R Z1521 u22 22) u32 32),Z2420,Z3632⟩,⟨(R u96 Z796 96),Z1791,(R u60 Z2665 60),Z3944⟩⟩,⟨⟨⟨Z289,Z4038,Z289,Z289⟩,(R (R Z1047 u5 5) u22 22),(R u57 Z2070 57),(R (R Z2910 u88 88) u128 128)⟩,⟨⟨Z482,Z4129,Z482,Z482⟩,(R Z1364 u155 155),(R u101 Z2311 101),(R u64 Z3278 64)⟩,⟨Z662,(R u96 Z1588 96),(R Z2482 u128 128),Z3753⟩,⟨(R u65 Z843 65),Z1859,(R u37 Z2703 37),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1868,(R Z2722 u181 181)⟩,⟨⟨(R Z298 u69 69),Z4043,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1056,Z2122,(R u57 Z2922 57)⟩,⟨⟨Z490,Z4134,Z490,Z490⟩,Z1384,Z2335,Z3321⟩,⟨Z679,Z1594,(R u57 Z2490 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨(R u7 Z342 7),Z4061,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2201,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z525,Z4153,Z525,Z525⟩,(R u60 Z1414 60),Z2367,Z3390⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),Z2594,Z3913⟩⟩,⟨⟨⟨Z141,(R Z4006 u22 22),Z141,Z141⟩,Z945,(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4094,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1189,Z2232,(R u57 Z3124 57)⟩,⟨Z575,(R Z1473 u157 157),Z2389,Z3545⟩,⟨Z765,Z1752,(R u60 Z2652 60),Z3931⟩⟩,⟨⟨⟨Z185,Z4025,Z185,Z185⟩,Z1010,Z2051,Z2855⟩,⟨⟨Z462,Z4114,Z462,Z462⟩,(R (R Z1312 u58 58) u154 154),Z2256,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z628,Z1566,Z2432,Z3661⟩,⟨(R u96 Z801 96),Z1818,Z2677,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R u37 Z1879 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4048,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R (R Z2138 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R (R Z1391 u89 89) u123 123),Z2342,Z3325⟩,⟨Z685,Z1605,(R u57 Z2503 57),Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z914,(R u37 Z1913 37),Z2791⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1141 7),(R Z2218 u105 105),(R u57 Z3012 57)⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,Z1428,Z2371,Z3427⟩,⟨(R u71 Z733 71),Z1723,(R Z2619 u179 179),Z3919⟩⟩,⟨⟨⟨Z157,(R Z4010 u22 22),Z157,Z157⟩,Z952,(R u101 (R u71 Z1988 71) 101),Z2811⟩,⟨⟨Z446,Z4100,Z446,Z446⟩,(R u57 Z1242 57),Z2236,(R u64 Z3172 64)⟩,⟨Z588,(R (R Z1497 u94 94) u125 125),Z2406,Z3601⟩,⟨(R Z782 u32 32),Z1760,Z2657,Z3937⟩⟩,⟨⟨⟨Z190,Z4029,Z190,Z190⟩,(R Z1018 u88 88),Z2055,Z2863⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R (R Z1335 u89 89) u94 94),Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨Z637,(R u96 Z1580 96),Z2462,Z3668⟩,⟨Z806,(R Z1843 u164 164),Z2685,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u101 Z1890 101),Z2758⟩,⟨⟨(R u71 Z327 71),Z4053,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,(R u122 Z2159 122),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,Z1397,Z2353,Z3352⟩,⟨Z693,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2553,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3997,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,(R u101 Z1935 101),Z2795⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2223,(R u57 Z3106 57)⟩,⟨⟨Z545,Z4164,Z545,Z545⟩,(R u96 Z1437 96),Z2375,Z3469⟩,⟨(R u71 Z742 71),Z1728,(R (R Z2644 u113 113) u123 123),Z3923⟩⟩,⟨⟨⟨Z162,(R Z4015 u22 22),Z162,Z162⟩,Z969,Z2011,Z2836⟩,⟨⟨Z452,Z4105,Z452,Z452⟩,(R u57 Z1250 57),(R u60 Z2240 60),(R (R Z3183 u58 58) u190 190)⟩,⟨Z595,Z1507,Z2412,Z3609⟩,⟨Z791,Z1773,(R u60 Z2662 60),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z285,Z4034,Z285,Z285⟩,(R Z1022 u88 88),Z2060,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1358,Z2276,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z649 u69 69),(R u96 Z1584 96),Z2470,Z3745⟩,⟨(R u1 Z823 1),Z1852,(R Z2697 u124 124),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R u101 Z1896 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4057,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1125 u88 88),(R Z2191 u171 171),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,(R u60 Z1404 60),Z2361,Z3384⟩,⟨(R Z702 u94 94),Z1659,(R (R Z2565 u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4001 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,(R u101 Z1939 101),Z2799⟩,⟨⟨(R Z410 u137 137),Z4090,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1172 71),Z2228,(R u57 Z3116 57)⟩,⟨(R Z569 u140 140),Z1457,Z2380,Z3501⟩,⟨(R u71 Z749 71),Z1735,Z2648,Z3927⟩⟩,⟨⟨⟨Z181,Z4021,Z181,Z181⟩,(R Z994 u148 148),Z2035,Z2843⟩,⟨⟨Z456,Z4109,Z456,Z456⟩,Z1294,Z2250,(R u64 Z3220 64)⟩,⟨Z599,(R (R Z1524 u22 22) u32 32),Z2421,Z3641⟩,⟨Z797,Z1799,Z2666,Z3946⟩⟩,⟨⟨⟨Z290,Z4039,Z290,Z290⟩,Z1050,(R u57 Z2074 57),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z483,Z4130,Z483,Z483⟩,(R Z1365 u155 155),(R u101 Z2317 101),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z668,(R u96 Z1589 96),(R Z2484 u128 128),Z3756⟩,⟨(R u65 Z849 65),Z1861,(R u37 Z2706 37),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1869,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z306 7),Z4044,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,Z2126,(R u57 Z2923 57)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R Z1388 u89 89),Z2336,Z3322⟩,⟨Z680,Z1595,(R u57 Z2493 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,(R u37 Z1908 37),Z2786⟩,⟨⟨(R u7 Z343 7),Z4063,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),Z2203,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z526,Z4154,Z526,Z526⟩,(R u96 Z1421 96),Z2368,Z3412⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3914⟩⟩,⟨⟨⟨Z153,(R Z4007 u22 22),Z153,Z153⟩,Z947,(R u37 (R u7 Z1971 7) 37),Z2805⟩,⟨⟨Z440,Z4095,Z440,Z440⟩,Z1201,(R u60 Z2233 60),Z3158⟩,⟨Z580,Z1487,Z2394,Z3546⟩,⟨Z769,Z1753,Z2654,Z3932⟩⟩,⟨⟨⟨Z186,Z4026,Z186,Z186⟩,Z1011,Z2052,Z2856⟩,⟨⟨Z467,Z4115,Z467,Z467⟩,(R (R Z1313 u58 58) u154 154),Z2258,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z631,Z1571,Z2434,Z3663⟩,⟨Z802,Z1822,Z2679,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R u37 Z1880 37),Z2753⟩,⟨⟨(R u71 Z319 71),Z4049,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R (R Z2140 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R (R Z1393 u89 89) u123 123),Z2346,Z3327⟩,⟨Z687,(R u96 Z1638 96),Z2541,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u101 Z1932 101),Z2792⟩,⟨⟨(R u71 Z364 71),Z4081,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z540,Z4160,Z540,Z540⟩,(R u96 Z1431 96),Z2372,Z3441⟩,⟨(R u71 Z736 71),Z1724,Z2639,Z3920⟩⟩,⟨⟨⟨Z158,(R Z4011 u22 22),Z158,Z158⟩,Z961,(R u101 (R u71 Z1997 71) 101),Z2830⟩,⟨⟨Z447,Z4101,Z447,Z447⟩,(R u57 Z1244 57),(R u60 Z2237 60),(R u64 Z3173 64)⟩,⟨Z592,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2408,Z3603⟩,⟨(R u96 Z787 96),Z1761,(R u60 Z2658 60),Z3938⟩⟩,⟨⟨⟨Z191,Z4030,Z191,Z191⟩,(R Z1019 u88 88),Z2056,Z2886⟩,⟨⟨Z473,Z4120,Z473,Z473⟩,Z1341,Z2267,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z641,(R u96 Z1581 96),Z2463,Z3670⟩,⟨Z811,(R Z1844 u164 164),Z2686,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,(R u101 Z1891 101),Z2764⟩,⟨⟨(R u71 Z328 71),Z4054,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1121,(R Z2165 u105 105),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z509,Z4145,Z509,Z509⟩,(R u60 Z1398 60),Z2356,Z3353⟩,⟨Z696,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z2560,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3998,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,(R u101 Z1936 101),Z2796⟩,⟨⟨(R Z386 u88 88),Z4087,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u71 Z1167 71),Z2225,(R u57 Z3110 57)⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,(R Z1444 u124 124),Z2376,Z3472⟩,⟨(R u71 Z745 71),Z1729,(R Z2645 u123 123),Z3924⟩⟩,⟨⟨⟨Z163,(R Z4016 u22 22),Z163,Z163⟩,Z970,Z2022,Z2837⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,(R u57 Z1251 57),Z2241,(R u122 Z3201 122)⟩,⟨Z596,Z1510,Z2414,Z3610⟩,⟨(R u96 Z794 96),Z1787,Z2663,Z3942⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,Z1023,Z2061,(R Z2908 u88 88)⟩,⟨⟨Z480,Z4125,Z480,Z480⟩,(R Z1362 u155 155),(R u37 Z2278 37),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R Z651 u69 69),(R u96 Z1585 96),Z2472,Z3746⟩,⟨(R Z833 u145 145),Z1857,(R Z2699 u124 124),(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,(R u101 Z1898 101),Z2780⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,(R (R Z1126 u88 88) u94 94),(R Z2193 u171 171),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,Z1408,Z2362,Z3385⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4003 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,(R u101 Z1940 101),Z2800⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u60 Z2229 60),(R u57 Z3117 57)⟩,⟨(R Z570 u140 140),(R Z1469 u157 157),Z2381,Z3519⟩,⟨(R u71 Z751 71),Z1737,(R u60 Z2649 60),Z3928⟩⟩,⟨⟨⟨Z182,Z4022,Z182,Z182⟩,(R Z995 u148 148),Z2048,Z2847⟩,⟨⟨Z457,Z4110,Z457,Z457⟩,Z1305,Z2251,Z3231⟩,⟨(R Z621 u5 5),Z1553,Z2424,Z3644⟩,⟨(R u96 Z798 96),Z1813,(R u60 Z2667 60),Z3947⟩⟩,⟨⟨⟨Z293,Z4040,Z293,Z293⟩,Z1051,(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R Z1366 u155 155),(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨Z671,Z1590,(R Z2485 u128 128),Z3816⟩,⟨(R (R Z859 u89 89) u113 113),Z1865,(R u37 Z2710 37),Z3966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437688 ok2437688)
