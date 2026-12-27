import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2477102 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702699) (lf 4353927054535982596134) (lf 125357748158536)) (node (lf 14026940557) (lf 1423171021246398492) (lf 811091) (lf 14026940557)) (node (lf 102815008792731) (lf 7969930299079227113608) (lf 1572999) (lf 102815008792731)) (node (lf 55528088969221) (lf 5973286937) (lf 12886310956) (lf 55528088969221))) (node (node (lf 11074084997) (lf 106114751783081) (lf 860261) (lf 126458065109076)) (node (lf 5704425491) (lf 140200551866543) (lf 16980476124) (lf 5704425491)) (node (lf 720662262378037388) (lf 14832738501) (lf 85772107743256) (lf 720662262378037388)) (node (lf 56628540137507) (lf 1810525) (lf 116560447045686) (lf 56628540137507))) (node (node (lf 22541666230281) (lf 3355738132) (lf 16040960235) (lf 17047535718)) (node (lf 1237015) (lf 811075) (lf 3211535) (lf 1237015)) (node (lf 1318945) (lf 123709085556881) (lf 17046896664) (lf 1318945)) (node (lf 101716705222823) (lf 1826911) (lf 125356808634426) (lf 101716705222823))) (node (node (lf 95118293049477) (lf 106115288604825) (lf 1067481769849749676) (lf 95118293049477)) (node (lf 7896026205551422750854) (lf 56630687899719) (lf 3244381) (lf 7896026205551422750854)) (node (lf 123708011454617) (lf 4353854988144777773078) (lf 17046929436) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 1013430876934635680) (lf 14227767363) (lf 1053937981860438178)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 130857454854310) (lf 14227767375)) (node (lf 11879587985) (lf 106115691405495) (lf 2072805) (lf 11879587985)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 14227767303) (lf 120409073885339)) (node (lf 95119098552483) (lf 123709622509721) (lf 116559775957036) (lf 95119098552483))) (node (node (lf 13221666949) (lf 106114751733905) (lf 7047258153) (lf 125358687682646)) (node (lf 1677893637) (lf 7084410014100092207262) (lf 17114579134) (lf 1677893637)) (node (lf 990879889489035404) (lf 15906480269) (lf 102264782405656) (lf 990879889489035404)) (node (lf 100617059377319) (lf 123709890978005) (lf 126456051843126) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 30239992635415) (lf 1941613) (lf 92919001325701)) (node (lf 47832447000599) (lf 55530505183301) (lf 3309867) (lf 47832447000599)) (node (lf 123705863954589) (lf 6107603027) (lf 102265050841116) (lf 123705863954589)) (node (lf 8560118009301034123428) (lf 123710025162911) (lf 1572931) (lf 8560118009301034123428))) (node (node (lf 1187975) (lf 67624059232299) (lf 140203773485231) (lf 1187975)) (node (lf 396334361072549896) (lf 7896134315035445444742) (lf 3187075) (lf 396334361072549896)) (node (lf 11476983971) (lf 999917878962077846) (lf 12886278184) (lf 11476983971)) (node (lf 97318390292621) (lf 6913024035) (lf 1835203) (lf 97318390292621)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 7047274597) (lf 15301640271)) (node (lf 1543675923) (lf 106115691372719) (lf 974935) (lf 1543675923)) (node (lf 981886983952629915) (lf 1925315) (lf 1835143) (lf 981886983952629915)) (node (lf 125905692598437) (lf 123709622395033) (lf 126455380754476) (lf 125905692598437))) (node (node (lf 319495) (lf 417827) (lf 7047028777) (lf 15302656100)) (node (lf 5704425477) (lf 869299194036617376) (lf 3227907) (lf 5704425477)) (node (lf 10805829787) (lf 778319) (lf 109961363914776) (lf 10805829787)) (node (lf 127005875364007) (lf 123709890928845) (lf 12482797626) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 855785096552431766) (lf 139104127639781) (lf 110511187435657)) (node (lf 100615985504407) (lf 55531042021381) (lf 3178821) (lf 100615985504407)) (node (lf 88521223381137) (lf 46734814781461) (lf 109961632350236) (lf 88521223381137)) (node (lf 8560118009301034107016) (lf 140202699579551) (lf 1695936) (lf 8560118009301034107016))) (node (node (lf 1433735) (lf 12752216234) (lf 1144045712428351662) (lf 1433735)) (node (lf 119309428007061) (lf 44535120437257) (lf 10469212167) (lf 119309428007061)) (node (lf 55528088969251) (lf 1777753) (lf 116559507521576) (lf 55528088969251)) (node (lf 130303739076749) (lf 486445941139456068) (lf 2064451) (lf 130303739076749)))) (node (node (node (lf 2483101701) (lf 3288703017) (lf 860263) (lf 2080975)) (node (lf 84672462880915) (lf 140200686117023) (lf 7986667575) (lf 84672462880915)) (node (lf 88521223397525) (lf 7315497029) (lf 2064391) (lf 88521223397525)) (node (lf 1368103) (lf 14967087323) (lf 12886392886) (lf 1368103))) (node (node (lf 1368199) (lf 3959840803) (lf 128108608430249) (lf 126459138850916)) (node (lf 954848893111279762) (lf 869299194036617376) (lf 3326211) (lf 954848893111279762)) (node (lf 12819095707) (lf 1827023) (lf 15033630744) (lf 12819095707)) (node (lf 468400752277372964) (lf 123709890863261) (lf 13893058618) (lf 468400752277372964))) (node (node (lf 7379454313395251101828) (lf 104465886920854) (lf 139104127590573) (lf 7379454313395251101828)) (node (lf 118209782210711) (lf 125908377215173) (lf 3342663) (lf 118209782210711)) (node (lf 123705863938193) (lf 414379549934518292) (lf 15033663516) (lf 123705863938193)) (node (lf 102815948431523) (lf 1013431976714764496) (lf 15302393956) (lf 102815948431523))) (node (node (lf 2214731785) (lf 4094124077) (lf 974931) (lf 2214731785)) (node (lf 7969822186296669536392) (lf 128107668906183) (lf 12214919222) (lf 7969822186296669536392)) (node (lf 24741763391493) (lf 5973401625) (lf 16912810024) (lf 24741763391493)) (node (lf 1062946280693907596) (lf 15369543845) (lf 13422420040) (lf 1062946280693907596))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 4353900032388126785574) (lf 126457259802696)) (node (lf 10805715081) (lf 1564735) (lf 811059) (lf 10805715081)) (node (lf 120407194837147) (lf 8560226109437932765320) (lf 1597575) (lf 120407194837147)) (node (lf 3020201989) (lf 123709622509781) (lf 13087637548) (lf 3020201989))) (node (node (lf 13221568645) (lf 106114751766697) (lf 7047258185) (lf 16913170516)) (node (lf 15944596496389) (lf 140200551866527) (lf 140203773386943) (lf 15944596496389)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 92369177608216) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 51133398294557) (lf 117659958689846) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 32988704571412) (lf 15906726059) (lf 2081020)) (node (lf 30238247673875) (lf 1614019) (lf 3244303) (lf 30238247673875)) (node (lf 18143888220177) (lf 123709085524113) (lf 92369446043676) (lf 18143888220177)) (node (lf 97318121824393) (lf 123710025195735) (lf 126456320278586) (lf 97318121824393))) (node (node (lf 112711552966797) (lf 101717040758936) (lf 1957999) (lf 112711552966797)) (node (lf 1253401) (lf 98530627489893313900199942) (lf 3277149) (lf 1253401)) (node (lf 123708011454609) (lf 4353827965996922093590) (lf 94569274638376) (lf 123708011454609)) (node (lf 1053944579064422562) (lf 6913040483) (lf 14228676692) (lf 1053944579064422562)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 127558852591782) (lf 14228774996)) (node (lf 14027071633) (lf 106115691405487) (lf 2072789) (lf 14027071633)) (node (lf 102815008776339) (lf 1794253) (lf 14228185172) (lf 102815008776339)) (node (lf 125905424130211) (lf 119311441666201) (lf 117659287601196) (lf 125905424130211))) (node (node (lf 13221798021) (lf 797232803100295312) (lf 57731139051561) (lf 126458199326806)) (node (lf 46730922074117) (lf 9371810785588483047582) (lf 140203706269886) (lf 46730922074117)) (node (lf 2080595991) (lf 8707854109071898083468) (lf 12886147096) (lf 2080595991)) (node (lf 127005338443943) (lf 139103322218715) (lf 16912924726) (lf 127005338443943))) (node (node (lf 110511187370117) (lf 531458844581576742) (lf 7315742821) (lf 110511187370117)) (node (lf 47832446984211) (lf 55531042054213) (lf 3244349) (lf 47832446984211)) (node (lf 106113677910169) (lf 5704933395) (lf 12886179868) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 140202833862815) (lf 1597632) (lf 8560081976655523119240))) (node (node (lf 1302673) (lf 4501284809600976371738) (lf 140203773452463) (lf 1302673)) (node (lf 396334361072533512) (lf 8486430125394151096454) (lf 3219847) (lf 396334361072533512)) (node (lf 93469629776035) (lf 122060287959190) (lf 13087604776) (lf 93469629776035)) (node (lf 95119232770189) (lf 1876069) (lf 15301640259) (lf 95119232770189)))) (node (node (node (lf 1597603) (lf 16040583343) (lf 7047274597) (lf 2064463)) (node (lf 10134659219) (lf 106115691372703) (lf 974903) (lf 10134659219)) (node (lf 981886983952621714) (lf 1925339) (lf 15301640199) (lf 981886983952621714)) (node (lf 125905424130181) (lf 977398781112287384) (lf 16912842796) (lf 125905424130181))) (node (node (lf 581639) (lf 417811) (lf 7047028777) (lf 15436873830)) (node (lf 86321931657363) (lf 106115624272048) (lf 3252619) (lf 86321931657363)) (node (lf 10805829783) (lf 909391) (lf 10201194520) (lf 10805829783)) (node (lf 6715398561535624495238) (lf 139103322218709) (lf 13087752250) (lf 6715398561535624495238))) (node (node (lf 110512261177481) (lf 104465954168998) (lf 130307900350637) (lf 110512261177481)) (node (lf 118208171548823) (lf 97926090784102505085681668) (lf 3342661) (lf 118208171548823)) (node (lf 106113677893785) (lf 414379549934633028) (lf 13892812828) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 9371950412022486253726) (lf 14228652116) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 12752216218) (lf 7449976881) (lf 1433759)) (node (lf 6789122479188201341064) (lf 3837319128084159971396) (lf 10470088732) (lf 6789122479188201341064)) (node (lf 3020202019) (lf 5973401685) (lf 117659019165736) (lf 3020202019)) (node (lf 792728653582860428) (lf 486445941139456036) (lf 2064579) (lf 792728653582860428)))) (node (node (node (lf 2483200005) (lf 3288670225) (lf 7047274569) (lf 117661971955796)) (node (lf 1220629) (lf 105015911309487) (lf 8255266875) (lf 1220629)) (node (lf 88521223397517) (lf 14832771277) (lf 2064519) (lf 88521223397517)) (node (lf 30239321546787) (lf 14832853147) (lf 13087719478) (lf 30239321546787))) (node (node (lf 1630343) (lf 4093943829) (lf 128108474212521) (lf 16913301604)) (node (lf 954846693886673028) (lf 106115221553312) (lf 3211529) (lf 954846693886673028)) (node (lf 14966579355) (lf 1958095) (lf 125354526933016) (lf 14966579355)) (node (lf 468396903785332744) (lf 139103322218653) (lf 116560715481146) (lf 468396903785332744))) (node (node (lf 95117487743109) (lf 106115288719529) (lf 130307497500845) (lf 95117487743109)) (node (lf 7895918115861830975622) (lf 7822338331541218279556) (lf 3244363) (lf 7895918115861830975622)) (node (lf 123708011454621) (lf 990910679573102740) (lf 125354795368476) (lf 123708011454621)) (node (lf 129204227498147) (lf 1013431976714764448) (lf 15436611686) (lf 129204227498147))) (node (node (lf 5436088337) (lf 4094124061) (lf 974899) (lf 5436088337)) (node (lf 7969822190145161576584) (lf 114912455598217) (lf 12482723847) (lf 7969822190145161576584)) (node (lf 55528357437477) (lf 5973385289) (lf 17047027752) (lf 55528357437477)) (node (lf 1062944631225090188) (lf 1062977070777794724) (lf 116561655005256) (lf 1062944631225090188))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 4353927054535982366758) (lf 16913072200)) (node (lf 11879456905) (lf 34638576148527) (lf 679987) (lf 11879456905)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 13422878792) (lf 102814874558611)) (node (lf 6778363941) (lf 119311441764505) (lf 109962706092076) (lf 6778363941))) (node (node (lf 13221601413) (lf 97318390276241) (lf 7047258153) (lf 17047388244)) (node (lf 1946361877) (lf 140200551833775) (lf 17114710238) (lf 1946361877)) (node (lf 990879889489084564) (lf 15906611405) (lf 94568200896536) (lf 990879889489084564)) (node (lf 100616656707747) (lf 1567303803656044572) (lf 15033876534) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 4026826772) (lf 16040943787) (lf 40134926082057)) (node (lf 47830433718291) (lf 1630403) (lf 3178785) (lf 47830433718291)) (node (lf 1297054836638056464) (lf 941365585509941392) (lf 94568469331996) (lf 1297054836638056464)) (node (lf 101716168319113) (lf 140202833862875) (lf 16912957498) (lf 101716168319113))) (node (node (lf 918828891648401540) (lf 105565532782744) (lf 7449960551) (lf 918828891648401540)) (node (lf 396334361072549908) (lf 98531217785703672605851654) (lf 3318163) (lf 396334361072549908)) (node (lf 8264866511433774596240) (lf 4353854988144777674774) (lf 100066832859176) (lf 8264866511433774596240)) (node (lf 1417261) (lf 7181475939) (lf 14362894422) (lf 1417261)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 130857387475110) (lf 14362001487)) (node (lf 14027202705) (lf 106115691405471) (lf 1876181) (lf 14027202705)) (node (lf 120409073868947) (lf 1925325) (lf 14362402902) (lf 120409073868947)) (node (lf 125905692565667) (lf 123709622493385) (lf 15033794604) (lf 125905692565667))) (node (node (lf 73735) (lf 450611) (lf 860233) (lf 16913186902)) (node (lf 5704458261) (lf 106115691389105) (lf 3162371) (lf 5704458261)) (node (lf 4228112407) (lf 663631) (lf 10201096216) (lf 4228112407)) (node (lf 127005875314855) (lf 123709890977949) (lf 17047142454) (lf 127005875314855))) (node (node (lf 110512261111941) (lf 531458844581576726) (lf 7315693645) (lf 110512261111941)) (node (lf 100615582834835) (lf 55530236715013) (lf 3309885) (lf 100615582834835)) (node (lf 123705863954585) (lf 5839151123) (lf 10469531676) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 140202699612375) (lf 13423345736) (lf 8560118005452542083208))) (node (node (lf 1433745) (lf 105015911211163) (lf 1076488969238724782) (lf 1433745)) (node (lf 119307280507029) (lf 8486466157489704943750) (lf 10200743943) (lf 119307280507029)) (node (lf 1351717) (lf 118761685827734) (lf 109962437656616) (lf 1351717)) (node (lf 130303739125925) (lf 55531981545509) (lf 15302418532) (lf 130303739125925)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 57731273498697) (lf 2064591)) (node (lf 10403094675) (lf 140200686117047) (lf 7986798679) (lf 10403094675)) (node (lf 1286173) (lf 1053962173398220994) (lf 15301927012) (lf 1286173)) (node (lf 125905692565637) (lf 1794139) (lf 17047060524) (lf 125905692565637))) (node (node (lf 1122439) (lf 3959873587) (lf 128108608659657) (lf 2064608)) (node (lf 86321931657349) (lf 106115624272032) (lf 3285391) (lf 86321931657349)) (node (lf 12819112095) (lf 1712335) (lf 116558433779736) (lf 12819112095)) (node (lf 8486322024707295297670) (lf 123709890928797) (lf 109963645616186) (lf 8486322024707295297670))) (node (node (lf 110512261243017) (lf 104465954168982) (lf 139104127639725) (lf 110512261243017)) (node (lf 118209782161559) (lf 97926681079912863791333380) (lf 3211591) (lf 118209782161559)) (node (lf 123705863938201) (lf 414379549934632980) (lf 116558702215196) (lf 123705863938201)) (node (lf 10994736881380318609451) (lf 123710025212113) (lf 14362869846) (lf 10994736881380318609451))) (node (node (lf 927837191354318982) (lf 104466155389082) (lf 495455339618631728) (lf 927837191354318982)) (node (lf 7969714099905612644488) (lf 3837319124235667931144) (lf 11275395112) (lf 7969714099905612644488)) (node (lf 6778298403) (lf 48934106603545) (lf 15033761832) (lf 6778298403)) (node (lf 1062946280693907620) (lf 468429893160960036) (lf 2080835) (lf 1062946280693907620)))) (node (node (node (lf 4630814725) (lf 97318524526761) (lf 7047274537) (lf 15034122324)) (node (lf 1677893651) (lf 105015911309471) (lf 8255135803) (lf 1677893651)) (node (lf 121506840682651) (lf 15906513101) (lf 2080775) (lf 121506840682651)) (node (lf 30239724216359) (lf 14967070875) (lf 109963377180726) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 4026941476) (lf 128108407095464) (lf 17047519332)) (node (lf 954848892909928580) (lf 565315) (lf 3227913) (lf 954848892909928580)) (node (lf 14966841503) (lf 1712209) (lf 126454038577176) (lf 14966841503)) (node (lf 468400752277372936) (lf 139103053652125) (lf 117660227125306) (lf 468400752277372936))) (node (node (lf 95118293082253) (lf 106115288719513) (lf 139104127393965) (lf 95118293082253)) (node (lf 7896026202252887867526) (lf 8412634141899923931268) (lf 3260747) (lf 7896026202252887867526)) (node (lf 106113677861009) (lf 1761367) (lf 126454307012636) (lf 106113677861009)) (node (lf 129205167038635) (lf 1013431976714698912) (lf 2064576) (lf 129205167038635))) (node (node (lf 9731940489) (lf 33539064438813) (lf 1007715) (lf 9731940489)) (node (lf 7969822190145161560200) (lf 128107668971721) (lf 12483354682) (lf 7969822190145161560200)) (node (lf 2751766533) (lf 48933972287513) (lf 100067101294636) (lf 2751766533)) (node (lf 1062946280693858444) (lf 1892455) (lf 117661166649416) (lf 1062946280693858444))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 130857454854342) (lf 17047289928)) (node (lf 14026940553) (lf 34638576148511) (lf 549504032302579762) (lf 14026940553)) (node (lf 120407060603027) (lf 8560262142083443753096) (lf 1695879) (lf 120407060603027)) (node (lf 6778298373) (lf 123709622509769) (lf 13892943916) (lf 6778298373))) (node (node (lf 11074183301) (lf 106114751766673) (lf 7047258185) (lf 15034138710)) (node (lf 46731190542357) (lf 140200551833759) (lf 17114710206) (lf 46731190542357)) (node (lf 990879889489084556) (lf 14832738445) (lf 100065759117336) (lf 990879889489084556)) (node (lf 127004935774371) (lf 1567303803253391388) (lf 125356540198966) (lf 127004935774371))) (node (node (lf 79791760605864921497911300) (lf 1499191) (lf 130857723322538) (lf 79791760605864921497911300)) (node (lf 30238650343447) (lf 1613893) (lf 3195179) (lf 30238650343447)) (node (lf 106113677910173) (lf 5839167571) (lf 100066027552796) (lf 106113677910173)) (node (lf 6789194545579406164104) (lf 140202833862871) (lf 17047175226) (lf 6789194545579406164104))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 140203773485287) (lf 9961593105864873607174)) (node (lf 396330512580509704) (lf 127008023060679) (lf 3252619) (lf 396330512580509704)) (node (lf 3615787041520735256611) (lf 122060287959238) (lf 102265856147496) (lf 3615787041520735256611)) (node (lf 97318390292645) (lf 6778806307) (lf 1835075) (lf 97318390292645)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 1908841) (lf 1835087)) (node (lf 7674638256168252833928) (lf 140200686117051) (lf 974951) (lf 7674638256168252833928)) (node (lf 981871590655615122) (lf 1794243) (lf 1835015) (lf 981871590655615122)) (node (lf 95119098552453) (lf 123709622493337) (lf 125355869110316) (lf 95119098552453))) (node (node (lf 188423) (lf 483379) (lf 860201) (lf 17047404630)) (node (lf 5704491029) (lf 106115691389089) (lf 3195139) (lf 5704491029)) (node (lf 6375858207) (lf 647239) (lf 13087473688) (lf 6375858207)) (node (lf 127005875298467) (lf 139103053766813) (lf 12886425658) (lf 127005875298467))) (node (node (lf 92919001391241) (lf 531454995955236886) (lf 7315693613) (lf 92919001391241)) (node (lf 118207768879251) (lf 55531042086981) (lf 3350935) (lf 118207768879251)) (node (lf 123708011454623) (lf 1744981) (lf 13087506460) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 140202699612319) (lf 1572943) (lf 8560118009301034123400))) (node (node (lf 1302663) (lf 104466155389082) (lf 1144045712696787118) (lf 1302663)) (node (lf 88520954929289) (lf 1646665) (lf 10201653272) (lf 88520954929289)) (node (lf 2751766563) (lf 122060220711062) (lf 13892911144) (lf 2751766563)) (node (lf 130304007577741) (lf 59930162274341) (lf 15436636262) (lf 130304007577741)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 57731273498665) (lf 2080847)) (node (lf 10403111059) (lf 140200686117039) (lf 7986798647) (lf 10403111059)) (node (lf 51131384602653) (lf 6241755205) (lf 15436144742) (lf 51131384602653)) (node (lf 1026913085091496068) (lf 4501428942933745877018) (lf 102266795671606) (lf 1026913085091496068))) (node (node (lf 1237127) (lf 3691405331) (lf 128108608659625) (lf 2080992)) (node (lf 117108525703317) (lf 106115624206496) (lf 3293443) (lf 117108525703317)) (node (lf 10671579287) (lf 1695943) (lf 117657945423896) (lf 10671579287)) (node (lf 1384489) (lf 139103322218701) (lf 12482895930) (lf 1384489))) (node (node (lf 7379382255801213173892) (lf 101167352037526) (lf 139104127590605) (lf 7379382255801213173892)) (node (lf 118209782145171) (lf 125907840344261) (lf 3227975) (lf 118209782145171)) (node (lf 106113677893777) (lf 396363501956268052) (lf 117658213859356) (lf 106113677893777)) (node (lf 102816082665643) (lf 123710025212065) (lf 1835200) (lf 102816082665643))) (node (node (lf 1187857) (lf 12550750362) (lf 974947) (lf 1187857)) (node (lf 7969822190145161576596) (lf 3837319128084159971336) (lf 11543830572) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 5973401673) (lf 125355600674856) (lf 3020234789)) (node (lf 8707655931444491223180) (lf 486445941139210276) (lf 2080963) (lf 8707655931444491223180)))) (node (node (node (lf 10000343173) (lf 106114751783085) (lf 57731273269289) (lf 125358553464916)) (node (lf 46730922074131) (lf 140200551866551) (lf 16980484317) (lf 46730922074131)) (node (lf 121506572181645) (lf 14027432077) (lf 2080903) (lf 121506572181645)) (node (lf 56628540153895) (lf 122060556427418) (lf 13893025846) (lf 56628540153895))) (node (node (lf 40133852209157) (lf 4026941460) (lf 1925227) (lf 16913317990)) (node (lf 954848893111279748) (lf 581699) (lf 3162383) (lf 954848893111279748)) (node (lf 8191210140627843104918) (lf 123709085556937) (lf 16912678936) (lf 8191210140627843104918)) (node (lf 468400752277356552) (lf 9298154428528259072156) (lf 15033909306) (lf 468400752277356552))) (node (node (lf 112710479126669) (lf 101717107875993) (lf 1135037413930598604) (lf 112710479126669)) (node (lf 7896026205551489900678) (lf 1630279) (lf 3342667) (lf 7896026205551489900678)) (node (lf 123705863905425) (lf 4353854988144777773126) (lf 16912711708) (lf 123705863905425)) (node (lf 129205167055019) (lf 1013431976446263456) (lf 2080960) (lf 129205167055019))) (node (node (lf 11879456909) (lf 4094009373) (lf 1007699) (lf 11879456909)) (node (lf 1269787) (lf 8560262142083443769540) (lf 1572871) (lf 1269787)) (node (lf 6778331173) (lf 5973385241) (lf 102266124582956) (lf 6778331173)) (node (lf 4228243499) (lf 4353927054535982596166) (lf 15034024008) (lf 4228243499))))))
set_option maxRecDepth 524288 in
private def p2477102 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cee004873a8eb7004c00880090a051326227842283a7000426481d28e77004400983368e17004c00885b28e03004c00884e48a9f004c2a745fd833a17f2350c6e70a1a0a0c1e084a88bfb066c37645f782f606fa070c137012e03822f9c467088d17be144825d05621cec37245ed8e3e00422f4c5e90bfa14c22f4c377070214da2f2c1090d5d178e11882330961172e36281af099d166e14f827084df087c113826e8b070f94243426f8ce609bc03a456b8a8605fc2ad430f845a0932086c10d061d153e00884f28a5f16e4385450d89321a8200ac5110029142e28d859a89df13bc297450789f2160a281c5010ad513ce28585e289d714342a744e78a2e13aa272c4f309cd135e28a84e4899f147c26b44c389ea133a19bc4f709850c562838314858b00ec16242ed866e0bb2174c33705d10bae19b82ea85cb0cbc17242e3865e0b8a172c2bf05c90b8e15f82e2862b140c18a401380260c52004c009062900460088314802b17a400a459b8be60052297c52f0029160e2cd80148ad7172c00a454f8bca0052275c5ef0029139e2a7801489cb17b400a44d78bee0052267c56b0029130e2c18014861f0c3c00a42c5858a005225cc4cf097100062728000896f139c26b44af89d612ba033c4c300cd000625b8000897312e400046ed805e1bb2378c0ad0e011a8e1b986d68d430dd43ad468986fe1bc2335c3bd0d110fee21b83fa868b104c35042d584b619aa169c2bd05a9011e15e82d2805b00b402342e580660b92171c03305c50b6e19d86a285870b0c16d4059806a016202bc03500ad0cd619a834481b700dc06d40e1806e038206fc03701bd11b619d846c836700e40d941b5807206d216ec2c305b911be19d846e88e30cec23843d386720f4a176c2c505d90ba616282e885d70b1417540dd806e0372381c20d0e051d7e1a180748ebb0f8c200475b868e03241b0430585ce0c12257c4af00011d660cf81ba840b08b412541c381120812079c1c301e51d5e24183f281af035c12a475587e61d4e24182408ea30414139474f81820664127474d83b209c23a5c1db02d51d2612e82b481b3036412a474784ba09523a2c253035219523a1c39909510c9e192832703f11cde1bf87368e8300dc01c82588d03097c340473f806e00e412847058b721c1239ec05501f91cee06882548e7302b411f4737815a1baa34bc0af0c9d13a61478270898b1a5c39144bf80ce12fc27484c48e6b119c253473386720cd41ef470b89fa1c2c2de4731815a0d52397c17f0b1d1ad611686b48e5b0e6c139472b8922124c2d14729851e0ada393c115077d1c2e1c3870a8e4b098415d4651845a1942391c68500ea1c8610f82b68e3f0774138471d82fe19d21a8c48106a20fd238dc0cf06d50fee0c883fa8e3303541b5468184aa094c06886808e2f0a4c14880748e170f1c1ef83430e151c560c281770aed1c4e11686588cd308a43344711854a0a9c03a470f86860f7a386c0d501f51c2e34284a88e130d1c1b14707806e00ec1b7470589fa01d2381c44503c11c06165842d0dff0dec36546fd83b205aa0e7c053039d054602e8151025112b627484ad00011bee06180e6897b139c25e467184b619c237cc22305651ba605784df8dd208fa184c4df06111bde0bf8425037d1bd6116824e8de709ec11f466f84ae0954107866e8de302b4075430580aa0c12377c47f06a91bb606380c309651bae12086e9890a0d52373c0c909320932137c10104dd1b96113821f00e91b8e06480e48983130403346e1812a044a36fc22b056d1b7609d81128d7b117435e46db835a094a366c4130d991b6624083f28daf0d1c1aa46d581ae095a369c4930b59136e26d830886a70d1c1a946d181aa0db2211c2cb08460fda367c19903711b361f1844f07e51b2e1fa848106ad1b2606a82548d8f011407546c5891e1902361c0d504be0952360c0ad06ad1afe05682408d13054c2508329025113761c88688834b0694129417982f206fa25ac309096a137235ec06303f91aee0ce828504951ae6022838101cd1ade13c822f0cb11ad624b819f04951ace20b819f03711ac605682448d5f0a2413946ad82ba08a413082b88d57022403a46a981a60daa353c3c306cd1a9606880748d47022410380748d430f8c1f9469f868e0d8234ec48506ad1a6e0b082ba82ab0e440aa429d8d3201d4080829d04e51a660eb829b04e11a5e1e584a8827f040409f46958b2e09e42be469385420a8c03a4691878e12a2347c1d904ed05560aa80f48ce70a2c339468d83ae0a2c138468b82a605542eb4689867e0f82343c2b50d0b0a5c14c80748d070a2412a4681835201d233fc1ad039919f6173836c8cf7069412b4679852a129a33bc01505860b141824675845a0902339c28d00e919c60d4866c840b0814337c13500e919b614882508cd708840d481ce8cd3088403a4667851e09ca332c2e70815131e27584c68bc7178c00a45b38b6613f400a46638bb2058431846618276043a32fc437081117f61bc85fc8cbb125c2008483049d196e02e81fc8cb305dc11e4657830a08f232ac14f02c601d2329c2c706ad19460bf823c8967000403384af09d61302258c001096612c2327c22d047d193600083090962139c26d464b84da07e2324c159029201d2188c3110029191e1b084850499191621084190c71) (q (ReplayFast.packedGroup 6 0x764006868f00c6017400986730d2609dc09c829d055605ac10981f1088d1cee22e845500251cce22d80128d1f042434741c9815a1e3c0e482408e1702ac3be4709851609d2380c42705960dec21f46ff8212049a37ec04101d1077e14581df04e105f6221827082df05f40b784b08de30f1c1c483da8c8f062437e45f7885617da166c109073d0af615e82cc817f0c4c05f44b38932191a018c0310965028e39980a287df096c1f74047857a011a337c0070f4116d62da866e841f10dc107405784b6015a34fc22f0f15013621d804c8b970dcc34f45878b961b4a1a5c5870e750bb601d82ec85d700ec1754349825204940308105099d00ae30c800900550c261a4834b0972136418482e30ef11aae1cc83d2882b0f8c20a876283db077413b402b8c32004c00884ce80431154250400580b60014015802103ce07b4139808f06560474087469b835a0b52332c1ad087219921f7c5bd0f361c5a16ac437081507260ba83ee80af0b540d4822100ae00840e442e980760ba202bc06d00ae0b5206cc71701b201d232bc28904a50a6e0d4829b04a516f615982b504421b5a166c2c9059a19322dcc0c10e1116de2278185068916d601b803904ad16c60d482a504a510463bf8362826f09e42c94097812e04da026c04d0327064c0e8433b85120aca19cc33b0672129217cc3e30822100209bc13701b503ae20482f9081900fe054803f01d515fe1e284a88acf03dc00f80fa8aa710ac3a94197800a003c0cb4085839202140e642c5815e029429a420f8326062c162840a8417154c380413182621aaa0b5c20b041e05aa297c1770ac913f6116823c89f702bc351444d830a10843d3443f86ae12041f843ef87de11341a48356822f045c2df4355845a09fc32b42fd835a095a076c0ed04ad045e2e2842105fa14a408b837f0f690bf62d782fd06aa15fc13f8185048a02bc3da435584c2088c34d41178b5e0bf42dc84fd014a14bc0c28175030e15fc111848b0b760d5408b823f045a165c12d87450eb60a4432a41178b5e122c2dd80a5022e159c2de43558b7213ec2d885b707420edc1d5835506b21c2c1a58349059e10fa2b3c5af091616ec2dc84fb0b6216dc250845d08aa1c2c37883c30b6a1d0c2e3452f8482122c24184850b760fcc1aa84d1889213361d084a085fb0bf429480a50ace05fc21482450b8a029413f848b0afe16ec39b83a1099a128217ec56705fa16d426885bb09161712268c17f085202bc256c2cb0dfd0bf617e85be808f12b4268804685fb0e442d781610b7213f43d9827f0afe171424585bb015e14bc1f083db06860bf42e3452f891616ec0b083a10d4614bc2e347b788d60a5c25347b38b8a1ecc3dac48b0b751ece0bf80af048919fe12f867e8f0f0b9c3c347b184be034407d47af847a120c1fa47ad82ea12c23bbc17f07ed1b5e0ab814700e9045e1bf85b909fa1b5c1d081170b7e128422c85c108421ddc072856701820324111859704b619c432a82ba8e8716e427e827f0e8615fc1ee834309891d0e2dc84fd028219540b08743052e14a42cb86910b7a0de406480a501c91c960a987248e8719e414a84a90b8a16fc2dc84fd078a0f5c0ad865509421524234827f0e1611742bf4133852a0ad4159813305b502fe1cc8743017e12923d5c103073d12ce0ce819b09651ea6073809f015612ba3d3c757047904ce09982548ea70b2c3a947a5884a05fc0dc443f887e19323d1c01f004e07323d0c18f00c207f43afc1f30886078a0d7c1af04b11bc61c0842d05961bc40ba86c109020d243af479f85c210123b8c34706bd112e22587708ed305fc3b4479d845a1ce2269c4b909a502fe14b846c817302e400280be8f37055c3ccc22905751e5e00082808f2b08642184793842611b23a9c0ad0ea506560c6819506211e4625784d505c51e36104878c8f1f061c120478d82d207823a2c74505711d7e22683f08ea705fc3a9817f07e9028e1ed83e107961d7a01ec03d014603aa3c5c0a50de51a9612e871704a609540d886a48f1305ec10c86b28f0f0f1c1b3478588d2129a262c68509891b5e1ba86d685fb0f2c391428787ba0bf41ed4285850e0a14033478380ca04a232dc2270cb51e0615a82bb044e1a1235dc2350d75185611a80c70c291dfe24084028efb0b440c086ca84d70e042fd412b825a04ac135401d803a0b4a0b8c3e702e1194e04d86528ef70a54348477988ca0ffa0bcc03d02f117f612585fd04991856143824c889b113422583ef061212e41a5809f06ad182e30a801300120044285454f8c16153a3bbc4a1089212242e080ad099a1cbc3aa469f89221a7a3bac215056d1dce117873889c705fc12044cd889211642e083a582fe1d520b8c17107e506fe25a83a4803306e400c81bc80030004266401d807a00740df44b586aa0c5c1ab43a5896a138c1d2456f8912176225fc4890c79051625f8144847308e40b883e706a2121a261c56f09851dc622684da89870024009801109851dbe04a80ba8edb112c1f283f28ed706e40cc84088a9f00242a7475b85760ad414986e48ba317443ad470180121c02397c1770e5d1da61f1841707e51d9e0bd83f28b3f110423645078b3e004c00480110a0d1d96103846c8ec70b2c1fa476180ce12dc17241f7810207da385c0090e1504f609c813d073d10c60228431037d) (ReplayFast.packedGroup 6 0x19be1d786fe834f06240d381ca8cdb02c43c743698912163a069c0d306d1004608281ed002117ce0cf875c8b7b0b7c20142dd804a0b72129c2530bb112e625c82e48b0f04242c345538652019218cc58f05961612122c185048903de07b85d881f306b421b820f0cfd03de1f184130805020e06a80f901ee020c2da40478632011a128c73f0aa609422d4c3bd00550d96017803306c90df601a837c8b0f0ebc0924567822604e409044e3822e170226bc48b0ba5094e24485dc834b0cbc3b0405f80be16f424784930b52069429e80d50d8a094c02f87ba84a70a543a3405f8926094c2b3872b034a149c02f856509f216643db82610ae6135c14c86690575135e35684778cde12a2163c1850b19017e129805f092616aa129c66d0ace0a540d2849104a60b1c12e8744858f0a54348853684a7124c2d284910c4e069429c866d0ace0a5412e873f01aa161c15a405f8da6159c33687b7036e124c23b805f0d0612242d3842902fe122c2d084e3015e151c16383f30b3a112417384a10f8e17cc0b487c080bf1b4c2b3866d0f6e124c0d28527052a1ae4254825307a2002424584890e8214ec03a84e301360b1429086d7077a017a004c0090026135a369c5670cda12440d2872b0a6e1a0e14a825d0e7e04ca336c1a50cda1ee42eb83890a5519b62b38493092219b42eb85d50b320f1c38c466d834a14aa2b3c491034a1b4c2a0851f0c5e03542b385df0b0f09742b981b10cd9159e0d28541092218bc2b383890c6d159e36981a50a82124431785df01aa09742b380f7013606942a084910c5e1b4c06a825d0d06171c23d82570b0e02cc37985608cdf0f4403a457382ba052c03a44d7802213ba027c0f701fa034c027807488570024008801309ad0b3639682cc86fb014403a42fd84be0bf21a0c0490ace03e40e18027038d0b1e23b842b0ec5094e1e684a8834b06941a0848f09260df412985bd0ef616a2129c493058e0d041be81a50ae60f1c27385ab01c60b1c0d2834109260df42b98253078e139c23d848b0e721682129c3c709ce16ac1e384e70cde13e425286910f6e119c14786850b2e094c13d85468cdf122c2d54649870e1e1a273c295095109ae1bf826a868317741a0847b09161ce42e940eb88ce03aa1a0c7bb0f9617740d282c701c6177c3dc83c709161a44252829f08ce1f0c38382a5053e1c44129c3bb0c92128424483dd0682023404084610252049c337876e834b0b1c1be848f0926175c12985a9052a096c0d281330016000c273425384a6175a3e5c4930b311f260058003001a140a3e3c3af077a141a3e1c5af04f6152a3dfc48b0c7d199613f823e8b7b123c248862a84a70df424985a504a60b1a2b9c72b04a706b414a82528aa706a403a437d8c860bd431286d3058e1b14248862f0cca181c23c837d097d0b1e16385530af6124424985730aca0a5434885530ae9017e02f81288aa716f416387c30f8e124424987bf09261f241e3848b0d220a5414c82970b4e168427c85530caa01d42ce8343070e0f7a3e4c49108f618a40bf848b0d7e186a3e3c2c70b7a1f0c23d86430c7a05fc24586bf0c491f0e3d98493092212243dfc5ab0ef618b2275c0090022004c27547b38912190a39dc0110012004c00a473187421cc22dec7bf0f8e16f41a787b28b7b1f1c3df80ad0b7a138c31d45bd8f8e1f0c16387bf06fe02b4249849108f211ec27186290b4e0a5433c84a908ce0f3412087310b7a0e84250845d0e76004400484d68f8f122431a479582ee1e523e2c4890c7d1f0e3df80ad0c861224271863c8f7f1efc30e47c188ce10323dfc48b0c691ef600880130012139a35cc4670cf11a9e31282f58916190a163c5690922123c2eb85df058e0dc41c085db0baa1e1c2e642c78bae177c2ee82c70ba612442ea83c7091e176c252846705ea17342a9856e85eb0b9c1c386a70ba20edc19f83d8858f12442ea83c7091e176c1c1836706d60b7c17380c10b9a011421986b9013602942a583b5058e0bd23d9c48f0c421ecc31c47bb891e176a3dcc4910ba900ee01b803b06d91ed61758366826704cc33c46c18c6e0eec2b0437d86fa1b022dec7150e5e158a19cc3390b7905ae19c816a8cd30ce4334473b86721cea0c6c339031904c619c813081b30ce406c43ef86720fba36bc3390dad131619c84c48f030ce43c046a586721a923adc3390eb5002619c800880230ce400845ed867217b2372c3390dc909be19c826e80270ce400945ef867217ba38bc3390e2d070e19c81c28e230ce4388472386721c8a342c3390d091a0619c86808b6b0ce42da465586721952343c3390d0d19ce19c867280eb0ce403a464986721922089c12102520e6c08947b3815a138a193c06303e60c9c0138128858f0b1c1ad44e388f6138a3d0c42507e51e2e16c835a8d830b2c36044d984fe193a25cc4b909b1094e12d82528eff0b841af4779858e0fda018c031049d1d4e057871c8e8b058415a4743845e1bca0d9c3e702cd05a60b481b28e6705dc122461985120ad219cc3390c310246048824e8d2708dc061824e8d1f066432b45bd8f3619cc2de46478c3e02b429d42ab8596181214ec34701920d8a0b5c16b03b20034347829d0e7612840fc83bb04de175a14ec5dd09d2190a13bc48b0bb905ae0b5874c83f7069c323418d831a07ec229873282d7))) (q (q (ReplayFast.packedGroup 6 0xff600186868583000c3394075800601d208ec003078e1a441608684800b000c18d832500c2040408e86e5064e07f432581d7000a01d21acc4d106b105961fe8164880f0ff43b2420d87fa08321fdc3fd0e89028e32a80a2871b0ff42cf433788f2028a19ac6db01450c5634d80a2834f069c05140f981f2028a185c65f01450c1632480a285fb1cd405140eb81d6028a176c30501450bae17e80a283f707ec05142d585aa028a107c20f01450b9e3db80a2817f0ff405f41af835e028a143c6a50145095e3b580a283e30fec05141ef8cfa028a0d8c1b1014506ae0d580a283c30b9c05141b588d6028a0d6c467014505560d680a2827710dc05141138872028a038c435014501be1fe846c80d30ff40da403b881a028a01cc409014500de20580a2806b101c051401587fa0bb2006c3fd05d5002e14784a68007146c28f80030016003400a84e5027601c403780690a02144424584f30d2e09ec13f8705066e0a3c2f68666802b0034001800b002a00d41dd851a806b01a40068003001600dc01a80390616133c1e283db07ba0cd41c68391017500e601d8039062a1b4c28d403b8072008428d40398a361284224800d0006002c01c85b309ee122413c844d0a2900e627b8037006a01bc034800d0006002c28d84a10916112427980bb091214540c284230a0a13741c8806508c200ec1ed866f02fa095c1e94037801a000c005815b0a0500d60348003006a0c3428d80210f0500d628d81e10a020494037800b08e20db41ee81130276091c0348039006a00dc250831f03de07c40aa82870576072c13141e183c201bc03480030016146c250855302250786038800d03c21404274851e89930adc15a822304c5131613d8696863f0c7c19a4265833e0992238c129024a018c084831486c701143ac40a981521e3a12bc28f0a0104ee09d87c9045e146c27c8039006e095c006800b0006122c279825b04ba13d427780ad048205fc2448514827713e4038806f00d200e40068003006e002c38282590512140a009c01303c5025604a836c814718cc05185910c7e1b4c09d84a108aa1e4a09dc6330c7e122c31083a10776157427d862b0c8211c431983890bb6028c2c881610a2e13141e382c10f69028e31f84890f7e188431c83630c7218fc0c280a30f7e1884057855d013618cc23885db02c20eec33584a1024a04a4224813b0722191209dc63308e2176c0b0851707c20f6c040839d027601d43de83d3052e1e12051c6610c561f143df86210c720614264860301460e8435140a38c6611c41c886410bb6058428b84dd014614f414b87850f79198633086210c7e11c431985db02c20ecc37886408cc31f1431c836388e218cc1c481850bb6113c32083630c8b108c301461984c2135415a82290ce5170e12e86188aff129c254857f0e0609c22bfc00f0cc209ca29ec3130afd11c631f877b0c7e122423885c30c7218cc29e80ad0c8a12842248755030a164436987938f7a15fc32045c38c7211c429e80ad0c8a128422484550eaa06142c844718a7a176c31983bb0aba1a7c2e183b707561ef40ef849f07420dfc056816508e2137c223827f03ba16423c6c4290dd613443aa46d98db20d822f7c5ef0d3215ca3c3c28904e11dee24586208ebf015413081d08e1b0e2c386411982321c22399c2bb056a089c33946fd84fe1cca377c26109a911de3428476832701240c9411b8dae1c240eb811b03f105e610c817882cb0a3c3a2407380da01cc0b2414382861bf21b1c3c70a2e058416086f107be1a1405f831b06c61ef2286c3c10a191b7615d82b5052619a225cc6e500ea01743af865a86bf1c2409340c586c20d7c06284b88d730274377465580aa10e40e6436d873a1b72067c0cf06d9135615d82b302ba19ca051c65501450d8e254878507aa028a172c445047906760ce8580837b086c0de41a582ee06e20cec4550d71011e0648379092610a40bf871d013a02a4127819b033e12bc26a82e506c612041f9804707e904be064834706c6143412786e70336067c0ce812f034a0b9402087a909a900c611a861500611b3620f86cc8e8b09c410684a68aff1d143c9857e8ec708bc0c2827904791d86339817c8e8f077413781f88e131b5c0eb87088e8b0f14252447388e61aca3a0c30b0626118239fc373068e172c1af80cb09711cde24882e10836100a396c1870f590f3e1e787aa8bdb1b4c2bf84a90bda1982395c0ad039210fa0dfc49b093a06fa2cbc18508451116116822f0b2d100603b802c84cb1064200425584ca0952106c445041a11b21dcc55f077218d238cc32f0ee21832330c39d0cc107560ea81b28e2305b439b42c386460b0a387c2cb04770dec2138423047610fa277c00b000613ba376c24b049a068c0d086ec8e0f08d437345f38f1a096223cc1ad04b10c261a38308800b0c2c002430f892e0c3a182c4390609105e18d831d09410c2623c8308800b01ac002434180060d021a4c16b06910c3e20b85f2860b0e2c18242c182be0b020d2c03303490b7602f830e840b017c102420986460b720b4c20902d11bfe244855a8ddf08cc11f447f818203d20dfc47f037d1b4e1db845d0941141e22e85068d9b01140de42c187221c3a15fc2bf05820ffa362c17b0d990b0e01282c2837f06fc37746b988ba1742356c4cb050119fe22a81dd03e9) (ReplayFast.packedGroup 6 0x154386838b0b6a070c067808b05be03dc21d81d107f20c1a186c30304be1b540aa800d07121b42041c25f0712020a181c5d5059b0584001428b80aa0e4407d4275891e1042101c15f029a01d20f5c4170686118403a8441076a12920f4c34300e9079e0af834300e505ae06081bc82430e4439e411f82de019a08dc34d01960d8208cc22108f1042e244853a8203096c00184ef029e11c4159407d84b6055432b4063810201f4181401f82ca042c03a4011859e1162002c16b000a0c341898011099e018427284550c85001600283850236046400f802b02120d7c02e8164803f05ac0318127020a04042678027064e007c0fe81d7063a023c03a411b800a056c1a44005800a135408d832500560e6408f82cd07be048208fc00509aa047c101411b800a135408d865b05820ef413a81e90405046e145800504ea07ac08d400582120014015411b83ce046c101400582d6041400284ce877b05ac0fe80610ea2133a0dec05f0de9010602081bc85d71a2c1c883c6851b0ebc2d4428b82d6177c160805d051611b41468439040609b40828109099e0c9c01542038bbe0d7c101802b077a190a101c66f0c8501a61018068845311c4114810102c903e60cc8038819b0bac06680f882b3056403a450787560cfc2a7450580ee0f5a27cc3cb063601ca277c43502c6000a1dfc2e900690c8619083be89b7053c0b1807489a3056c15b44c1876212a20e5c053039512ee27782b302c60b0225cc3ab067e174224bc0d504ba058407d8051086a1b2224ac0a50df907d60ed845503e9112e22a8506823b04742254031823a00c20dfc11d037d116608e864c87af04741eb4309823a0c220e4c11d03910af608e82bc850b04741424145823a051222bc11d0bf9114608e84c0889b047426d4067823a019a20fc31502aa1b541744403885a15b2200c5550e721482124c4830492100a1f0c34306010f7e02e82c085ff0d0c0b1807283c307841c382fe823b047430943c98796022c1e443dd867e12821edc39102c20f1a1ecc4990e7d0f5e24b86ec84df12541374363883e0d8a1eac44f0b2d000e12d800280e70f7c03943d187ba01ca1e5c3db00e50f261ec8072878f0f84039415f82be01ca0b1c16300e505260a48072829b0534039414f829e01ca1e1c3c300e50eb61d6807287570eac03943a9875201ca0b0c16100e50e0e1c1807287130e240394387870e01ca1c8c39100e50d0e1a18072878b0f5c03943bb87aa01ca1dbc3c900e50ed61e5807287670f1403943b1878e01ca1c7c3b100e50cfe1db807286670cfc0394331876a01ca0acc15900e50cbe1dd8072865b0e3c0394305876601ca0adc15b00e5047608e8072844b078401b411d865a17e430b848b0c1208941bf83730a66183408e85ce844b0cb42fc848b0c12185c112833100be0c1438c432d8c260ccc304837b065a0cbc21682f30596122430843338916184a112c22507c618442448612844b017c20c822484df0ddc3bf4225865e0ccc1ff41e783ce09ba10ec225043a01d21e6c15d08150e16137843903d204041af433b870a020a039c635091601ca17ec27f0e25052e12d814a858f1074121c19f03490806227844c834f08bc077c27b047901ce2eb80730b4a03bc30e80ad040219d2039c0730aea03bc30e837f015a18d42178201034e071a100c07309f215d20e3c4cd0dd5069e22483a50c62116422884570b1a1cec35b86fd0b7e17942ac4165858209ca039c0ef0c3a18d40b285a50c6e01cc141829908160a5c147879d0b7e01dc238822d06fe02b402f850f0bce183c13c827b091216342ac863108421cac33a866d059605b437685ff0972044c02981a680e701cc313850d095101ce056864f0cea05b40db80e3094e12a41e883cd08e2071c15b846900e61cec24486bd058e18c20e3c22d06fe02b428785e70c1e0adc0a084890c62072433a866d0d12039438781750192030c31384af08ee12ec200416581de18740568637052a059412d82b282cb05941f78559044619942c6416584b608bc2df814b851209c43578003067604c6100813081df14e40b2857501de11c40a5822904c20ff431b40ef84c21874392855905fa03bc34b85a481df13a42df822f04c21c942ac82fd0c3a02bc07782b9052a18da077c26108f219c40d480ef038e05b412142fd84f613442df424584fe09120b2c4f90a72187431a863702ca16fc11786b70482163404d80af0912156434186310d1619ac2d282fd0e760ebc09281510206103217ec1b708aa0bf4205805d0cb6065c2b342fd856e0bf410a86b282cb0a3c34185a50cea026c05785590d1619ac2c3873b02ca0bf227cc63502fe13e20d2c2190349140614180c105b913e6244863089ef025c2f9400380061b7227ac0030c3113ce00185ee8233000c08c44ef80061cca274c0030ddd11de00184768237000c08d44b9800612e21afc00306bd1396001874689bb000c3b044d580061c22268c00309a911e60018572809f000c0274133800604ca19cc003067111c600186688263000c09840d9800603621f7c00307dd11b600186d6832b000c0ca446b80061e02143c003050d119e001875a821b000c086443980061b9221bc0030ced0c46001831084df000c137443580061c5a0e1c0030385103600187228817000c342440980061a0216dc00305b5)) (q (ReplayFast.packedGroup 6 0x64129838902c2031c321863b07621c6c1e58073017e0c6c3058453032a1304252840b041a02340fb40c7891218f4260846b0762102c14b82ad094a01cc040820d071a07e200ac19f019600543d28082802b0054245801901f6031c0b08015083a124c0cf879f023e0b1c048830f0d6a180431e861f050600cc39081ce823f122400a40fb823e0052063c015083a124c00c819f07221e7c18784890c01024e07d809301f9005600a82c70121005600c85dd02c2190c316841d092600540cf879f0266031c15b413382c211ac21c82ad025b0ed425440cb8196177408fc30f0add032e10a801902c20adc14186b4818f058430286430722102c14b830f06860884028808f039e18ec1d9830100ba0b6419040838c5a12243144041819605ba019c3a1065e13ec2ad402f891a188a00cc0830066067c20e84930cba0afc01780188067067c20e80c90cb9006620e8083033e010424980190d2619743668363018e085c08f4019883a067c02084930d260afc09984050cba0fa4019801905c6031c10b812c82170dfc26b837f0916186c31281d504d5006636680190f21020e29f830f0215012621a82b28013020c29385410a5608b4244853b0842122c29a805f0422129425482130506136c12680c1001214dc0ea836b06de14c41b882df001a0b2c17981ad067a08a41e840098a56122429d821109520a3c29487630122129410984db0532102c245835d00120eac02483c9046f0d0c1c94211845a122c29a84890a7619b4276852d07820ecc1da83b10a6e084400480908423108422781850b6e0f541f983e707b10026295822d091614d421c82110a420b1427d869704820e8413d816d094214a433f800884230cbc01084a10013117400440838a56150414a821104b616c40414211891614d42a082370a6e139c1e082950cf2122429d85230b96030412c819904221e9426d8774809b013419a42378762139a114c3ab067e0022110c39105fd064621d81910ebd082e1d6813481cf03241ba80e683d706440484135826a06ee19f83b8826b182c197820a8107020c09a84a882b3119c0484135876a11c2096c4b700cd03a613080e908f20a5c11082b281ff0f8c16582cf061102a62af80a90ab503a615a82bb053211c2054c1010a8e15840748521046a124c2a684f10ec602a404882230916155435f816d01fe033c0a08551056e0a0c205824b00ee06641eb8113039503fe056837f01fe154407280c903aa155a07fc54d09e2033c245855481d309843b1809104461be41e682ba80f71a7c271404380860bdc03d80e881d70e0c1b3409d82920562023c48b0ba602742fd809101fe011c1f785a10912187c2108091089e1894173846d0912187c048818500be0cbc0ea81cf0942186c1b8839103d614d41e880c907821b62023c0910912187c22781850bf614242f085710432109431282e708da073419781d5039e0d0c175861b0a6a1d5c0dc8201008e066413c85a101d604d42dd40ff891216dc30f409d8122122c04e84890ae2187c21980f782f60bbc10c844f0b6e10f437b80f704ae118c1788474813b174c04e81010b410276197812d04c214d411685090bc2128424484490c3e06143b184270b76090405480f707e608a404d809d059211f424083e707ca12c415e84e1022a056c26883a70252049416080ff01020e5c1e083d0825b0ce42dd84890ec6187a07bc18507ed033e1c081c9043502460678593025a03dc2c48585037612242c7831904761124048421b815a1c02096c0f70b12151405780cf0b0a164c1bd84890b1e0c64213835709020d641f840cf8b2604b42c5848b0b12033c1d0832f09f61512067c21b0b0216542458589019e15f4116812d0b161a84292839102c20f1c0e78333052e1e141a5421b8756086a08cc4e9023213d210dc4890e821282096c58103aa1652048c32f0941005e3d28091002e086c09641bb8b2a164c11b81bb0ac508de067857d0ca20da20ddc0f70b121604067857d045a08fc05780ad0a8a14940a98261037507561c383b109820bfc20541d18722058407e414f829e0b6c15941cf89b60f2c1e383b503d104b611681bd040a04b42288067098e12bc39681d4839b102c36f41bb8f360ff200dc3c104dd005e00b801b0375024611b8090827f0ed409f41c788760154145874f0399057e06481bc8267124c13240d58892071a067c15f0b0204cc12e8525015a096c2b180cf01aa163c39784290eaa11240e3859280530d1c1c8806d00a200a432980fc838705841c88497056a0aec14a8293086a02340f386ab078d033e0af858106e20dfc06741318d5e04c43c341338b0204cc2ca404d82aa044c02641a9887a0efa0afc0f70b1104d614a84c10d5e04cc2cd825d09ed03de245859281af06643ae815481ab12242c940cf86e60dec292858b092e1612045c19f03790226345832d06620f2a041c4db0571013612d8293086a11c40e7404987660eac1e8402980ea0df40af83e101f60b7c2dc402786060e24166830304be035433d80cf0a06009c361834102aa0034368402780920354166825f0e1a009c2ec804d038602240a68250804f097c024870d010600a4176838b004e017c06a83e30d92012412f8341038604d40cc81a903a201d4207808b0b7a0c02067c303059a017c06a825f0daa035c0cc8155061a) (ReplayFast.packedGroup 6 0x2341e380f1025104b61ee842a8043001430f812d045a1a5c00086590042128411f816f0136191c21581510cc60f3c10885d8825b0cbc18280010d2e187a095c129000104960928000824705a4223411d875e0002058c0b10001042e302848b04d503fe0d8803881bb021c26d822880cf0a3c0334065898213443a882b501ba019413140db801e036c0d740c78786031a07cc0a501f21bf42b840f984fe1c5435840ed8eae1afa072c2790ee5035619b8254809f080c1c4804e81a31114297823c819713ec2d140c387120edc35440a7830a1e9c3ab86bf008d027e053809e816f0e841d581350a0e13ec1d5833f09d502c608a820a814308740998058805702bc12240238d160002008c0b700010016011822d048e17d428e80110a8200ac1f586430d4e02b435f85df0e3a05b40c281870af606540678607000a01ec111821f09b611bc11482830196081408980f8800b008c11680110a8200ac210805f0d4e1afc056837f0a3a17d40e4843f07da033c30381850bbe1c742bd8195030e05d4000800509a2171c14181bf0dce0b74243862f018203fc1c381ee813f09fc26f402b8f6618f2008c0d105ea1894321809f0af6008c3d9863d0022076425087530d81004617a862500220004057809f0af61c74011401181a2190c244828d0c7a1284224816f00560e5404f857b02fe030c17a8625004617d428e8675016202843b6817100221dda068c643097e034413c85c704fe00042ef81530c86027c2bd80230e3a026c2c3817705ea189422784230c0e19ac015800102a60e4436083c709420d0c26e40d1813e15ec0bb84fd0045030e04f842f0af5027e321848b0c4a122431e809f0bbd02a613f8696813f008c08c85c70ec6065439284c50001011e13f80470001008e2d680230af604042ef408986620002011c5ad0046177c04f85c7045602242a083790216190a04fc5df004608bc32182570912122c2a0863d0c4a05fc35f40898bbe008c002822b051200042a081fd014a190c2178489091618f4312877d013d008e05481770046150417a86250c8610bc36086bf0942122424184490ece18f2012c09507a1008e05480010bbe056c0db825d0186189405b833100460cb40448025067603441e9839d0245030e05485df02ee190c12e86c10942070c24484490c0e108c31e40a98c86122413f82010c79027e052842f0bea14740bf82410906178c1f98449023a0e541ee802a8123056c000407d822e05fc0d34001800201f42aa406787f6019a03ec48b0abd019e03382e7001501e60fa81c1044100b612f80ec802f0654048400b851e136c254800b0e510006000855e80170ed410a40018912002c00b85470002152c03e8543085e00b429080ad06fe099c2a684f10ab615ac38586bf0d620e942f1844f0d5900b6115825d0d1e069200bc02d0dfe1c74214817f0eda0284328822d0cda124c00582670a9a13c42b080790f2e05fc11683e7033608140b381ff002d01e62a58067851e089a016c5430016152c08c800b045a1484056824106fe0d3c20082670a9a13c4244855b030a19b40678281099612f439680c3013e039403c802c8017152c2a484890ab6002c0548542801708bc336805f0a9a13c40bf86bf047a090429080a101aa12c403385610d06002c2a340d5885203542a386830ac1019e02f822f02fe10a412083510256028435f866d0ec61484214856100ce1a0c35d85468257126c2c140678a9a13c409680668017000417384f1049a0a0c14284a900ee0f0423b800a80cf153427881d30256019a096c47d093a00441fa40d58472066c13481b280cf1484000856105ce11e42a684f10962019c03b840b025a0842000c0010a9500a601480748017172c2ab40018abe12242ad848f01aa150c05485490232052c290854700160be40d08259030a000212cc37f07c6104c2a684f107ea0d1405580ff08921cc425040018a8615240a58547091e002c17c81a10ac206542a4814b0a8e0464290837f0a9a13c43948141015a1e740c380e50502030c000400b88c6002c2b040d58ab603542a3817f002a11cc1a240d58ab6035429086c504af09740ac8479052207cc15940d5836e156c1bf856b015a03543b441e58426080a0edc1db088d02ae16880ab0d9506460ce84a0804b07940124091832202420e6c1e50399094e0f28740808f07940234005800a024209bc1e5026d09462258090847712ec04841f583ea024210ec21d012107c60f8809083f707ec048422b89e60242114c4c90121089e0f2857e84471a3404842218e9602420f6c1ed0121087e33f80908043008404842178e9a02420c6c18d0121085621c809084231034048420d83ca1c0a0fec71f012105460a8809083f31a6404841f783ca1a5202ec05d0121016e02d809083e7087c04841dd83ba02420edc1db0121076622a809083af114c04841d583ca1182030c0610121073e0ec8090832b088c048418f83ca08aa0c4c45b012105be22e8090827f07f40484133831e024208fc189012103ee1138090813f027c37d40cb8506141416040c787120f2a05fc21300dd019609f8470804b0d6c1e3802506460204032408783ae024202cc1f30121009e2cc80270ad1006600c809080470cb419880b7078e0d6c07a82fb010e008c02c401988720ada00ac30f033e10740d28091002a)))) (q (q (ReplayFast.packedGroup 6 0xe441b9811f0ba904a60bf878c823f03a40ff83cb03ca070a039c17f07420c1425c85d309f61754074838903fe070c23181ad036a005420a82030b321734039819b03d1039e073856881eb002429f40e7801610a4073852b0bba0734250848b0892174c0bf80ec818b1244214834502e20312073c569001603d40bd84290bba047c2e9844f01cd047e005817b023b002c2278201084609e42e6801f0b5d03d62b480f5001504661d0835303fe18b2083c17f08520b2c3d740f5804617740e684a1091611240ce85d3021a05fc1e5842307221732073c32d0ef203f2070c3cb01ea03a4070400b801618ea023c25b0512011c14d84da8007024400140c3812205d415a40bb825e07f2050c1af0429011e0ca825b056100ce044832d00220812010c1c3056e06f410a401f839a1284011839107960f1c0de84170686075403a81b302f9002e2ec800b00ce040429d85a7045a007c39c8032803f007c005827904fe170404881cd0252070c0b282b6803f002c08085a700ce007c0ec816f0856122c1d586470c9e04340e1839f027a05d40f681a70b82058c13d810700ba04ac05d8007800e078c050401d82ea0702005c00b003a1c54010853b0d6200ce245861e804315dc00e800b0e26169c12e802102ba10d415986b702621702010c5c303a10076005801f03b205bc215848b003a191c32780e6803b122c005857704ae00842d3400b8aee17ac289842f0066011c38a800b015a0dfc35f8485046208cc0e984b5043210c40bc84d30039002e01982790b8209fc29d81530b86169c2bb842f006609e42e08243001500ce01985a7003e07640b78209085500ce2bb80c30232038c1238263003e07640b7842b075600cc0f9807b027a024410a82ba8233007c0ec816f085614ec063c3ab02c2031a061c01f03b205bc215848b0c3e15dc2f585130c520dcc061804501cf08242d34045815a08b408f804501cd030e061853a820707b40e140c384ae169c2bb801f03b205bc21583ab02c200cc2e0827b021a0e7c1e583d102060e440998215025603c415d40338446002c1c6812c803f122c30f801f013e00cc08c82cd0b8213142d340338c3e027c0578577013e1bf400f861f0aee128401986290186027c08e8257042a169c010827b0b82068c0cb821e83a31adc2e0412d83a21ad200fc01f013f0734250401f894214ec30f811d0742027c096827b0b82068c0ef801f01f61c4410f412d8a760e8430f837f0dd1027e04f861e823b04b410585a7045a0474245861f015e12841cc81c302ea1bcc2e0420b823a1284245839b0c3e1abc05787430b81082608681e682b3061c0e0404982b2051c0ab8215009107ce15982b503e6136a0f7c1630f31021e0d9808683a30a0c0e0419388e206f40e1416b82d20702069c389037a034a0b2c1bd08e1057e07481c2819b01142fb40b582d20a1c0ae874880c3018405a812a810f021c1384069800e1e8c034819280cb15e4302863b0876033403285790c0a10ec11281650c59033631d85790c0a06640aa85ab019a18b40af843b00c9057e0af853e819b0e1c0aa85ab03320332051c419085e10b42bc8605014614fc104819902aa16ac0af862d070e03360b581ee814710b430284210c7610bc2bc8419081e01962ee8055019a16ac1c8826102c2074414580930182019405187a30316142a104c419084218ec207842d0c0a0894316842f0af2059629f85dd009a16ac017837909220a7416f8036820b017403082c1042e142c0828164840b03f4104812a83ff03a400240eb81d203aa0fdc26b06f614c20fac579002a16aa0f6c1af034e01d20f3c1690385047608e84a0836309840a982ba83230e0c074836a825305d42ee848b036206cc03a8175025e1664094848900b705d402d85d9030a0642094c5d30cea026c05784a1091204ac22485d900ba0204210812880b706c40d98075021a0eac18984a104a602fc1cf81fb00b5077602e800083a71a7412041a383ba0c4c0f682710272043a0a2c1a30289068609781c081fb0044044835a8097012c05a80fc807706b4002803b01d20ba2029c0530686017404740bf800a02fc0e141498812068403a412787960f240a48074822b04cc09540bd822a02f2087c115021d044608a81108173045405c4001824e00020a4c14900010736197800083930eb40004147828e000202ec05d000101860308000816b02d4000415782ae00020a9c153000102ce059800082130424000410382060002083c107000104160828000800b129400241c3895200120e0c4a7000906fe2558004837b0ed400241ad835a00120dac469000906ce150800483630a8c00241af853200120d3c29700090686152800483370a9c0024187836a00120bac28f000905a614a800482cf128c002412f853e001207bc1b701ed00a61018028818b0d94062411f893204ba04fc37f013d01e608f807882b709740e1415188f609220a5c3810d8d013612d804c8237126408d41358722079a02bc2cd00ad042e1c0810a8267020418f4129814e174c0c28009084617341aa82eb000102de18280b6813b0274000410d87660012035c06b043a04a202dc26d021a016c050412980b604cc09f40e987620012033c0e9000901960cc81bc8017176431d81b7048e18f414782e700ce134400584db039a019419782b500fe) (q (ReplayFast.packedGroup 6 0xb5c00240398876001201ac175012900b62468004801f0fac0024009801203ec0078214804b06b401c4021850606bc0d382dd06fa11fa00fc2830a0a07b200ac1950361003e0f681470569002e11a828507ad002615982bb02ae07b2002c0050012002c0f781ed001d002e00480050016003e01681c08017001400a817503da058c00482bb011a01fc0078169000a03ec005835500b5003e0e6812b004a0002004c005001e005400f82610012002c2278421014d007e00a8005001e0984004800b0916007c074815f02ea06bc0f681a7055e00d425083d103b202040038021007b07743b7812a806b007c0af817504c2002401081cc803f0984004825b003e021c04780218d3e045a00fc48b04c2002412d8175035e07b415780df0042045c05c8035003e0984245817503da0abc01080b904b606bc06f83ab022202dc0ec806b013201e4188403583da06bc0ba8283021a059c0888035094205bc0ec82510e0e13aa01ac49f013201ac05b81db062100860e68031003f0f2411b83d0801f0014007825d002a0014004848b02d208240b5815f03ce06f400f802101f2007a010c1cd0122027c15b8441080e075406d8329041a04ac00082710dc1007e00281690042024426d81f900f5003e0078262803306f41e28018801f00d40e1810d037a001401a801502c2008400581c1091600f42b2805b0b4205fc007844f0846007c2ce403d806a07040028035002a0584010800b056e081c0c7808d00fe0d5401e400f84e609c4087800f041900f60e6812b01e20f1a010c021000900d61318015000a0abc0ba800b007a01f401a80c7071207fc08f84f9039a045c13e80d10b6e08d40d68659098500d601e800502ea00d402dc1f701a100d600281ed00fa04d41748015087a00f424582af02ea002c2db8035035a016c0e6809f07a2105c0ea407d807a001400a848b03da05d400580e902ce01f40e6811704fa016c068407d801601bc2db81a8807b0014071801509160abc0d381ed02ea002c01e811700fa04d404b848b0141025e04b85a10b3a09ec08340a1846a13142b8817f01dd01f624580e9021a01f42d08251099a032a03ec48b00b7016c03e857080b7131408b403d839a016a00ac005002a04040058005007a02d405080ab01220ad2050c0b5007a001400a819500da08ec15c8161014102d601e8005002a07bc0f640a180f614fa01ec5ab0016001400a803d012a0284055c27f0401028600280150b56098429f803d012a023c03d4095832601b2043c19500d900f6002801504c214fc0058175010e01ec01e40878ec6171201ec005055a0abc0f68283002a08b4130853f0016124c2f885190dce18b407480870686181412680cf0079023e06e8270810f01741e8808f0376071409f80590886117a018c05d03ba0254095402d829e0ad200ac005002a00b400581e70af2021c2d5402d805a00542bc800b0be20f04074862d08520de40bd8219089e05e406687a109020312016c0050062079c002803102d200540de821500da00b403d4031802a15e400580050b5600c4043c1c3092610a42f8828302ea07b42e28077014208d4373862d08ae09340c080ab007b03040c88622806316ac24985790be20f040de80e9042a18b41bc80c90966046c141806d056e021c0a181410b8a00f40184087856e021c26d402d83f200b2050c37105fe042a00ac0050016005405080f50b5616dc05a40a1802a001407a82570b55025e2b282570a4501b604882b6802b005407a806d06aa002a036c00b000a15e403684290f120144058807301ee1812039c16107220f6c1e58333021a182a036c17500571adc2e24015800a002c2bc80f502c200ac03987530c460cb415b8215037a06fc1e58463071e0ea400a860b00a306b40e0402b801615e4002817f02c2091c0158623004205840d781ed00da085402e80b100a204d430282cb06f610540d6811880a30e8407483bb0c5a023c1b9805105560d4a039c17500f901be1a183da80db02440ba81af03da069c10a82bb00b7017409581dd016603c41b681268093058412e8169056900ce10a81bd03cd00b626d82b680570014048802b04c608a405082ba805702240028091065a004401980fd078e049417d80e0805305d4114402784ba0122011c1750041001613b80230a56001400585d3089e10840c280ec804709dc2e980050016177401580050016061408e40058bba122c2ee800b00e6172427f85d3004614ac002807b00de1664116802d019e17542e680e9070e070c280836a800b02b402f8421039a1284224819d03b2086c3aa810d073e02fc2e6816d000a070c08481390226061c231821d00ea072c06b82a88047177402f800b00e606dc01180af00b61664013834706e60d5c16585cd07220154014814d0f6100a612f814900da00a202dc5dd00e6008c02f800b084200b42ea80e9071207fc0e1811f08c6084c25c81ad07c6016c2e6813500ea034c16f83fe80b70bbc0068366805b1774057800b00e613ec1d08675098a045c250805b033a04340e14023839a008c250819d03b204341cf80bf000a070c1e583d1021204e40c3839102660aa40958155005901be0d081f9017604bc03780d5038609cc074809680e715a400580e70bba01cc00480a509ae0dfc09440738bba135c039817f085202bc25685cd0252) (ReplayFast.packedGroup 5 0xf2c27c801d0e4d000e02a8121000a0052000c003000200440ad80070af2106412185aa8023001c247800307220244166803904c201542d5804b012608b421b807d014d000600380030022188c1c88091002e009c2d581f508c6000401883a103fe020c351809b00420702000c09100260002008c39100220224047401382ea00640df4003800e0bbc28c85f10a7e000c2bc841d006605dc017837f015a1afc24282310466074c0bc84b5002500ce0018009004b05a4019806c8013098c00440038a7e00940168623006e000c2d540378f3a09e401a85c4804b0244029401389a601ea003c06b0bba004c024800680271774003853f002600dc01285790d3e17140d08495030e003a01bc071009a00ec2bc869f0b8a12540074013805a188c29f837f000e05a41048003012201442bc80a30162182c01b86050f2a004a01bc05f005a188c038805b066600ec0f083d10c5a0f040de877100ea0b7c0318037065606640d280ba8077061c07f40138122001c011801303cd00960aa809f012e015c12d82e901b202840468084803b043409a8102800f01ac0034015812602f2003c007002a16ac2bc82fd0b5600b431186970bba09ec2e2800f030e007200ac007005a188c2d580af09b200b4311803b098a17742e2800f89b6008a003c5dd000e0244007801500ca16ac2bc822d02ee086432c81b9026e06642e280250cea05d403680b101360564095807f031d005601686230b5615e4051822d02ee086435f853f002a02c43678024802b01cc03781ed00a1003e04880230012098c00780b1002600c41e883910029003e0d68081001d00c60488013079500560788114802702440de8031042a07b4036400f82460092000c10500c2000409580b30a16073c05540078bba00ec04e800f00be00d40038261002a11142d585c504f208fc04d804f05d202540cc824b049e0a0c06080f30565001e01a800f005a001c31180f501ca1712003c035007602740168195016e08a404c81af03da01e4040805d00b2001c00981c90079003e177800e80a70654043805303d9003e0db800e8077061c01d4099805a02dc0ca80b5058604fa015c02b0af100ee0d58098804b00ec0388024817701e4040860a81731e54302406984c617140ba81f2800304240004065885e100a002c0690009003e0078064816f07ac0024017802e0012041c00f010502d60f8800481570634002402f805e0012053c1c70009028620f8004813f04ec00240998616001204bc3150009025616a800480e301c4002408f8f160012046c20f000902060eb800480fb062c002407b801e0b4a03cc189000901ae244800480b7))) (q (q (ReplayFast.packedGroup 3 0x1c2478001000603d403585190be218142d58013088a171430a8015010e002200ac007050607b400f824b00ee051401f4013806a098c061400f8282008a001c007001a17a40758002800b01ac2d54003821607ec29a400180d6001c00785f10a32000402485ab005a188c0028003015e18b42bc81f506e60d1c232835709f60c5c1d1844d0116010433a4003859a000a007c53f0be21464000802d0c460dfc34f85c502ea057c31680130af2011424a85ab03f2003a009c53f014a004405481010b5500462e2817502be18b429f8047005216ac0a086e28007001c0b08391000200e41308002800b05841c8800101d2) (ReplayFast.packedGroup 2 0x404004806b017215e2004c00100d600943028579014a1a7c0a5800f0b89000e07a80090006029426c80048007002407a8001000601ac052869f002201a2004c00701ea0004001800d00d6004c28c85f10c0a16ac2e2841b001200ac13c803705ca1ae4311818302e603ac258862d00160b8406480428013)) (q (ReplayFast.packedGroup 1 0x26000806b000e18140fa85790c5a118c0cf80088017019c0014009800e106c24782e106ee09d40a8824b0e6e0a0c240801b037d000e00080f50006) (ReplayFast.packedGroup 0 0x6b0bba000c024800700060004006800b000a0024074838906cd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477102 : (runProg 5 (evenMask 217) (s2477102,get4 s2477102 0) p2477102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h26 h28 h32 h56 h58 h60 h64 h94 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477102 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1158 71),(R Z2616 u179 179),Z4108⟩,⟨(R u71 Z364 71),(R (R Z1524 u32 32) u62 62),(R u57 Z2926 57),(R u71 Z364 71)⟩,⟨Z628,Z1866,(R Z3910 u32 32),Z628⟩,⟨Z880,(R u60 Z2243 60),(R Z4002 u32 32),Z880⟩⟩,⟨⟨(R u65 Z64 65),Z1213,(R u60 (R u56 Z2658 56) 60),Z4135⟩,⟨(R u26 Z450 26),Z1594,(R (R (R Z3208 u94 94) u125 125) u128 128),(R u26 Z450 26)⟩,⟨(R Z699 u94 94),(R u101 Z1936 101),Z3939,(R Z699 u94 94)⟩,⟨Z932,Z2329,Z4041,Z932⟩⟩,⟨⟨Z158,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2729 101),(R Z4161 u63 63)⟩,⟨Z493,(R u37 (R u1 Z1678 1) 37),Z3384,Z493⟩,⟨Z758,Z2052,(R Z3959 u63 63),Z758⟩,⟨Z1001,Z2382,Z4059,Z1001⟩⟩,⟨⟨Z290,Z1437,(R Z2802 u120 120),Z290⟩,⟨Z545,Z1773,Z3745,Z545⟩,⟨Z803,(R Z2193 u171 171),(R Z3979 u63 63),Z803⟩,⟨(R Z1072 u69 69),(R Z2487 u128 128),Z4085,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),(R (R Z2642 u113 113) u123 123),Z4114⟩,⟨(R u71 Z368 71),Z1580,(R u122 (R u121 Z2977 121) 122),(R u71 Z368 71)⟩,⟨Z635,(R u37 (R Z1888 u5 5) 37),Z3921,Z635⟩,⟨Z891,Z2256,Z4008,Z891⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R u60 Z2662 60),Z4141⟩,⟨(R u26 Z454 26),Z1600,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u26 Z454 26)⟩,⟨(R Z704 u94 94),(R u101 Z1941 101),Z3944,(R Z704 u94 94)⟩,⟨Z948,Z2356,Z4045,Z948⟩⟩,⟨⟨Z181,Z1355,Z2753,Z181⟩,⟨Z503,Z1724,Z3524,Z503⟩,⟨Z788,(R u57 Z2070 57),Z3964,Z788⟩,⟨Z1018,Z2415,(R Z4065 u32 32),Z1018⟩⟩,⟨⟨(R u71 Z319 71),Z1456,Z2847,(R u71 Z319 71)⟩,⟨(R (R Z571 u28 28) u140 140),Z1813,Z3866,(R (R Z571 u28 28) u140 140)⟩,⟨(R u65 Z849 65),(R Z2218 u105 105),(R Z3984 u32 32),(R u65 Z849 65)⟩,⟨Z1105,(R u57 Z2503 57),(R Z4090 u48 48),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1174 71),(R u56 Z2648 56),Z4120⟩,⟨(R u1 Z389 1),Z1584,(R u60 (R u57 Z3002 57) 60),(R u1 Z389 1)⟩,⟨(R Z649 u69 69),(R u101 Z1899 101),(R Z3926 u48 48),(R Z649 u69 69)⟩,⟨Z903,Z2267,Z4012,Z903⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u26 Z1244 26) 57),(R u56 Z2666 56),(R Z4147 u48 48)⟩,⟨(R u26 Z460 26),(R Z1653 u94 94),Z3321,(R u26 Z460 26)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1973 7) 37),Z3948,(R u71 Z733 71)⟩,⟨Z961,Z2366,Z4051,Z961⟩⟩,⟨⟨Z185,(R Z1388 u89 89),Z2784,Z185⟩,⟨Z525,Z1732,Z3632,Z525⟩,⟨Z795,Z2126,Z3968,Z795⟩,⟨Z1022,Z2427,(R Z4069 u32 32),Z1022⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2857 u120 120),(R u71 Z328 71)⟩,⟨Z588,Z1831,Z3897,Z588⟩,⟨Z868,Z2223,Z3990,Z868⟩,⟨Z1121,(R (R Z2562 u58 58) u178 178),(R Z4099 u62 62),Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1195 56),(R u60 (R u56 Z2652 56) 60),(R Z4131 u63 63)⟩,⟨(R (R Z436 u89 89) u105 105),Z1589,(R u57 Z3015 57),(R (R Z436 u89 89) u105 105)⟩,⟨Z679,(R u37 Z1911 37),(R Z3935 u62 62),Z679⟩,⟨Z917,(R u101 Z2304 101),(R Z4035 u32 32),Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1253 57),Z2683,Z4153⟩,⟨(R Z489 u90 90),(R Z1657 u128 128),Z3327,(R Z489 u90 90)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1999 71) 101),(R Z3953 u48 48),(R u71 Z745 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2370,Z4055,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z190,(R (R Z1393 u89 89) u123 123),Z2797,Z190⟩,⟨Z538,Z1752,Z3651,Z538⟩,⟨Z799,(R (R Z2143 u58 58) u170 170),(R Z3973 u48 48),Z799⟩,⟨Z1054,(R Z2482 u128 128),(R Z4073 u32 32),Z1054⟩⟩,⟨⟨(R u7 Z339 7),(R u26 Z1505 26),(R u57 Z2921 57),(R u7 Z339 7)⟩,⟨Z596,Z1852,Z3906,Z596⟩,⟨Z876,(R u60 Z2233 60),(R Z3997 u62 62),Z876⟩,⟨(R Z1126 u94 94),(R u122 Z2587 122),Z4103,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1161 71),(R Z2618 u179 179),Z4109⟩,⟨(R u71 Z365 71),Z1553,(R u57 Z2927 57),(R u71 Z365 71)⟩,⟨Z629,Z1867,Z3914,Z629⟩,⟨(R u26 Z881 26),Z2250,Z4004,(R u26 Z881 26)⟩⟩,⟨⟨(R u65 Z65 65),Z1219,(R u56 Z2659 56),(R Z4138 u62 62)⟩,⟨Z451,Z1595,Z3257,Z451⟩,⟨Z700,(R u101 Z1938 101),Z3940,Z700⟩,⟨Z935,Z2336,Z4042,Z935⟩⟩,⟨⟨Z159,(R (R (R u26 Z1313 26) u58 58) u154 154),(R u101 Z2736 101),(R (R Z4167 u62 62) u63 63)⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),Z3385,Z496⟩,⟨Z769,Z2055,Z3960,Z769⟩,⟨Z1002,Z2409,Z4060,Z1002⟩⟩,⟨⟨Z293,(R (R Z1444 u90 90) u124 124),Z2806,Z293⟩,⟨Z546,Z1787,Z3746,Z546⟩,⟨Z804,(R Z2194 u171 171),Z3980,Z804⟩,⟨(R Z1075 u69 69),(R u57 Z2490 57),Z4086,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1169 71),(R (R Z2644 u113 113) u123 123),Z4115⟩,⟨(R u71 Z369 71),Z1581,(R u122 (R u121 Z2978 121) 122),(R u71 Z369 71)⟩,⟨Z637,(R u101 Z1891 101),Z3922,Z637⟩,⟨Z894,Z2258,Z4009,Z894⟩⟩,⟨⟨(R u65 Z71 65),(R Z1231 u120 120),Z2663,Z4142⟩,⟨Z455,Z1604,(R (R Z3262 u123 123) u128 128),Z455⟩,⟨(R u7 Z716 7),Z1957,(R Z3945 u32 32),(R u7 Z716 7)⟩,⟨Z950,Z2358,(R Z4048 u62 62),Z950⟩⟩,⟨⟨Z182,(R (R Z1363 u28 28) u155 155),(R u56 Z2754 56),Z182⟩,⟨Z509,Z1726,Z3601,Z509⟩,⟨Z790,(R u57 Z2074 57),(R Z3965 u32 32),Z790⟩,⟨Z1019,Z2418,(R Z4066 u32 32),Z1019⟩⟩,⟨⟨(R u71 Z320 71),(R Z1473 u157 157),Z2850,(R u71 Z320 71)⟩,⟨(R (R Z572 u28 28) u140 140),Z1814,Z3868,(R (R Z572 u28 28) u140 140)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2219 u105 105) u123 123),Z3986,(R (R Z859 u89 89) u113 113)⟩,⟨Z1108,Z2541,Z4091,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1175 71),(R u60 Z2649 60),(R Z4128 u62 62)⟩,⟨(R u65 Z415 65),Z1585,(R u60 (R u57 Z3003 57) 60),(R u65 Z415 65)⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),Z3927,(R Z651 u69 69)⟩,⟨Z906,(R Z2273 u124 124),(R Z4015 u62 62),Z906⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u26 Z1245 26) 57),(R u60 Z2667 60),(R Z4148 u48 48)⟩,⟨Z467,(R (R Z1654 u94 94) u128 128),Z3322,Z467⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1974 7) 37),Z3949,(R u71 Z736 71)⟩,⟨Z964,Z2367,Z4052,Z964⟩⟩,⟨⟨Z186,(R (R Z1389 u89 89) u123 123),Z2786,Z186⟩,⟨Z526,Z1734,Z3641,Z526⟩,⟨Z796,(R (R Z2138 u58 58) u170 170),Z3970,Z796⟩,⟨(R Z1046 u5 5),Z2434,(R Z4070 u32 32),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u56 Z2863 56),(R u71 Z330 71)⟩,⟨Z593,(R Z1839 u164 164),Z3898,Z593⟩,⟨(R u26 Z869 26),(R u60 Z2226 60),Z3991,(R u26 Z869 26)⟩,⟨(R Z1123 u94 94),(R (R Z2563 u58 58) u178 178),(R Z4100 u62 62),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1201 56),(R u60 Z2655 60),Z4132⟩,⟨Z440,Z1590,(R u57 Z3123 57),Z440⟩,⟨Z680,(R u101 Z1933 101),(R Z3936 u62 62),Z680⟩,⟨Z919,(R u101 Z2311 101),Z4037,Z919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u26 Z1305 26),Z2689,(R Z4156 u62 62)⟩,⟨(R Z490 u90 90),(R (R Z1658 u94 94) u128 128),Z3352,(R Z490 u90 90)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z2000 71) 101),Z3954,(R u71 Z746 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2371,Z4056,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z285,Z1425,Z2798,Z285⟩,⟨Z541,Z1760,Z3665,Z541⟩,⟨Z800,(R Z2165 u105 105),Z3974,Z800⟩,⟨Z1056,(R Z2484 u128 128),(R Z4074 u32 32),Z1056⟩⟩,⟨⟨(R u7 Z343 7),(R u26 Z1506 26),(R u57 Z2922 57),(R u7 Z343 7)⟩,⟨Z597,Z1857,Z3907,Z597⟩,⟨Z877,(R u60 Z2237 60),(R Z3998 u63 63),Z877⟩,⟨(R Z1127 u94 94),(R Z2590 u113 113),Z4105,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1163 71),(R Z2619 u179 179),(R Z4112 u62 62)⟩,⟨(R u71 Z366 71),Z1564,(R u57 Z2928 57),(R u71 Z366 71)⟩,⟨Z631,Z1868,Z3916,Z631⟩,⟨(R u26 Z882 26),Z2253,Z4005,(R u26 Z882 26)⟩⟩,⟨⟨(R u65 Z68 65),Z1220,(R u56 Z2660 56),(R Z4139 u63 63)⟩,⟨(R u26 Z452 26),Z1597,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u26 Z452 26)⟩,⟨(R Z701 u94 94),(R u101 Z1939 101),Z3941,(R Z701 u94 94)⟩,⟨Z945,(R (R Z2353 u48 48) u62 62),(R Z4043 u48 48),Z945⟩⟩,⟨⟨Z161,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u101 Z2742 101),Z161⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),Z3469,Z497⟩,⟨(R (R Z782 u32 32) u48 48),(R Z2060 u120 120),Z3961,(R (R Z782 u32 32) u48 48)⟩,⟨Z1010,Z2411,(R Z4063 u62 62),Z1010⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1446 u90 90) u124 124),(R u56 Z2807 56),(R Z296 u69 69)⟩,⟨(R (R Z569 u28 28) u140 140),Z1788,Z3756,(R (R Z569 u28 28) u140 140)⟩,⟨Z806,(R Z2195 u171 171),Z3982,Z806⟩,⟨Z1076,(R u57 Z2493 57),Z4088,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1171 71),(R (R Z2646 u113 113) u123 123),Z4116⟩,⟨(R u71 Z370 71),Z1582,(R u122 (R u121 Z2980 121) 122),(R u71 Z370 71)⟩,⟨Z644,(R u101 Z1892 101),Z3924,Z644⟩,⟨Z897,Z2260,(R Z4010 u48 48),Z897⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u26 Z1239 26) 57),(R u60 (R u56 Z2664 56) 60),(R Z4145 u62 62)⟩,⟨(R u26 Z456 26),Z1637,Z3317,(R u26 Z456 26)⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1962 7) 37),Z3946,(R u7 Z722 7)⟩,⟨Z952,Z2359,(R Z4049 u63 63),Z952⟩⟩,⟨⟨Z183,(R (R Z1364 u28 28) u155 155),(R u56 Z2765 56),Z183⟩,⟨Z522,Z1728,Z3603,Z522⟩,⟨Z791,(R u57 Z2080 57),Z3966,Z791⟩,⟨Z1020,Z2420,(R Z4067 u32 32),Z1020⟩⟩,⟨⟨(R u71 Z321 71),Z1487,(R Z2855 u120 120),(R u71 Z321 71)⟩,⟨Z576,Z1817,Z3895,Z576⟩,⟨Z864,(R (R Z2220 u105 105) u123 123),Z3987,Z864⟩,⟨Z1109,Z2551,Z4092,Z1109⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2650,(R Z4129 u62 62)⟩,⟨(R u65 Z418 65),Z1586,(R u57 Z3013 57),(R u65 Z418 65)⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z3928,Z652⟩,⟨Z909,Z2276,(R Z4016 u63 63),Z909⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1248 57),Z2676,(R (R Z4151 u48 48) u62 62)⟩,⟨Z477,(R (R Z1655 u94 94) u128 128),Z3324,Z477⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1988 71) 101),Z3951,(R u71 Z739 71)⟩,⟨Z969,Z2368,Z4053,Z969⟩⟩,⟨⟨Z187,(R (R Z1390 u89 89) u123 123),Z2788,Z187⟩,⟨Z529,Z1735,Z3644,Z529⟩,⟨Z797,(R (R Z2140 u58 58) u170 170),Z3971,Z797⟩,⟨(R Z1047 u5 5),Z2463,(R Z4071 u32 32),(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1497 u94 94) u125 125),(R (R u56 Z2882 56) u184 184),(R u71 (R Z333 u69 69) 71)⟩,⟨Z594,(R Z1842 u164 164),Z3900,Z594⟩,⟨(R u26 Z873 26),Z2227,(R Z3992 u48 48),(R u26 Z873 26)⟩,⟨(R Z1124 u94 94),(R (R Z2565 u58 58) u178 178),(R Z4101 u63 63),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1209,(R u60 Z2656 60),(R Z4133 u48 48)⟩,⟨(R u26 Z443 26),Z1591,(R u57 Z3124 57),(R u26 Z443 26)⟩,⟨Z682,(R u101 Z1934 101),(R Z3937 u63 63),Z682⟩,⟨Z922,(R u101 Z2317 101),Z4038,Z922⟩⟩,⟨⟨Z155,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2699 u120 120) u124 124),(R Z4157 u63 63)⟩,⟨(R Z491 u90 90),(R u37 (R u1 Z1666 1) 37),Z3353,(R Z491 u90 90)⟩,⟨(R u71 Z751 71),Z2011,Z3955,(R u71 Z751 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2375,Z4057,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z287,Z1426,Z2799,Z287⟩,⟨Z543,Z1761,Z3666,Z543⟩,⟨Z801,Z2170,Z3975,Z801⟩,⟨Z1058,(R Z2485 u128 128),(R (R Z4077 u32 32) u62 62),Z1058⟩⟩,⟨⟨(R u71 Z361 71),Z1508,(R u57 Z2923 57),(R u71 Z361 71)⟩,⟨Z598,Z1861,Z3908,Z598⟩,⟨(R u26 Z878 26),Z2238,Z4000,(R u26 Z878 26)⟩,⟨(R Z1128 u94 94),Z2594,Z4106,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),(R (R Z2641 u113 113) u123 123),(R Z4113 u63 63)⟩,⟨(R u71 Z367 71),Z1565,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z367 71)⟩,⟨Z632,Z1870,Z3920,Z632⟩,⟨(R u26 Z884 26),Z2254,Z4007,(R u26 Z884 26)⟩⟩,⟨⟨(R u65 Z69 65),Z1222,(R u60 Z2661 60),(R Z4140 u48 48)⟩,⟨Z453,Z1598,(R (R (R Z3259 u123 123) u125 125) u128 128),Z453⟩,⟨(R Z702 u94 94),(R u101 Z1940 101),Z3943,(R Z702 u94 94)⟩,⟨Z947,(R (R Z2355 u48 48) u62 62),Z4044,Z947⟩⟩,⟨⟨Z164,Z1341,(R (R Z2748 u113 113) u125 125),Z164⟩,⟨Z499,Z1712,Z3519,Z499⟩,⟨Z787,(R u57 Z2067 57),Z3963,Z787⟩,⟨Z1017,Z2414,(R Z4064 u63 63),Z1017⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,Z2843,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z570 u28 28) u140 140),Z1799,Z3854,(R (R Z570 u28 28) u140 140)⟩,⟨(R Z833 u145 145),(R (R Z2217 u105 105) u123 123),Z3983,(R Z833 u145 145)⟩,⟨Z1103,(R u57 Z2497 57),(R Z4089 u48 48),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),Z2647,(R Z4118 u48 48)⟩,⟨Z386,Z1583,(R u60 (R u57 Z3001 57) 60),Z386⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),(R Z3925 u48 48),(R Z647 u69 69)⟩,⟨Z902,Z2262,Z4011,Z902⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u26 Z1242 26) 57),(R u60 (R u56 Z2665 56) 60),(R Z4146 u63 63)⟩,⟨(R u26 Z459 26),Z1638,Z3319,(R u26 Z459 26)⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1971 7) 37),Z3947,(R u7 Z725 7)⟩,⟨Z958,Z2365,(R Z4050 u32 32),Z958⟩⟩,⟨⟨Z184,(R (R Z1365 u28 28) u155 155),(R u56 Z2766 56),Z184⟩,⟨Z523,Z1729,Z3613,Z523⟩,⟨Z794,Z2117,Z3967,Z794⟩,⟨Z1021,Z2424,(R Z4068 u32 32),Z1021⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1494 u89 89) u94 94),(R Z2856 u120 120),(R u71 Z327 71)⟩,⟨Z577,Z1818,Z3896,Z577⟩,⟨(R u26 Z866 26),(R (R Z2222 u105 105) u123 123),Z3989,(R u26 Z866 26)⟩,⟨Z1118,Z2560,Z4094,Z1118⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1189 56),Z2651,(R Z4130 u63 63)⟩,⟨(R u65 Z424 65),Z1588,(R u57 Z3014 57),(R u65 Z424 65)⟩,⟨Z668,(R u37 Z1910 37),Z3930,Z668⟩,⟨(R Z914 u90 90),(R Z2299 u173 173),Z4034,(R Z914 u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),Z2677,(R (R Z4152 u48 48) u63 63)⟩,⟨Z479,(R (R Z1656 u94 94) u128 128),Z3325,Z479⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1997 71) 101),Z3952,(R u71 Z742 71)⟩,⟨Z970,Z2369,Z4054,Z970⟩⟩,⟨⟨Z189,(R (R Z1391 u89 89) u123 123),Z2796,Z189⟩,⟨Z535,Z1750,Z3645,Z535⟩,⟨Z798,(R (R Z2141 u58 58) u170 170),Z3972,Z798⟩,⟨Z1051,Z2465,(R (R Z4072 u32 32) u48 48),Z1051⟩⟩,⟨⟨Z334,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2920 57),Z334⟩,⟨Z595,(R Z1843 u164 164),Z3902,Z595⟩,⟨(R u26 Z875 26),(R u60 Z2231 60),Z3993,(R u26 Z875 26)⟩,⟨Z1125,(R (R Z2567 u58 58) u178 178),(R Z4102 u63 63),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1210,Z2657,Z4134⟩,⟨Z444,Z1592,(R u122 Z3201 122),Z444⟩,⟨Z696,(R u101 Z1935 101),(R Z3938 u63 63),Z696⟩,⟨Z926,(R (R Z2325 u105 105) u125 125),Z4040,Z926⟩⟩,⟨⟨Z156,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2700,(R Z4160 u62 62)⟩,⟨(R Z492 u90 90),(R u37 (R u1 Z1672 1) 37),Z3382,(R Z492 u90 90)⟩,⟨Z754,Z2048,(R Z3958 u62 62),Z754⟩,⟨(R (R Z996 u28 28) u148 148),Z2380,(R Z4058 u48 48),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z288,Z1428,(R Z2800 u120 120),Z288⟩,⟨Z544,Z1765,Z3670,Z544⟩,⟨Z802,(R Z2191 u171 171),(R Z3978 u62 62),Z802⟩,⟨Z1064,(R Z2486 u128 128),(R (R Z4078 u32 32) u63 63),Z1064⟩⟩,⟨⟨(R u71 Z363 71),(R u26 Z1517 26),(R u57 Z2924 57),(R u71 Z363 71)⟩,⟨Z599,Z1865,(R Z3909 u32 32),Z599⟩,⟨(R u26 Z879 26),(R u60 Z2239 60),Z4001,(R u26 Z879 26)⟩,⟨(R u7 Z1143 7),(R Z2615 u179 179),(R Z4107 u48 48),(R u7 Z1143 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2477102 ok2477102)
