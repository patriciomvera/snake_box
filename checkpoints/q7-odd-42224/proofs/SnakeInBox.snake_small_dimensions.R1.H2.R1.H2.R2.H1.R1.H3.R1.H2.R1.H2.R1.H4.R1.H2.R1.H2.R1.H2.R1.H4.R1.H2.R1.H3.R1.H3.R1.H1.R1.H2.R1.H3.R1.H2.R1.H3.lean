import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 647239) (lf 7315742763)) (node (node (lf 385041) (lf 1695811) (lf 385041) (lf 385041)) (lf 7449600047) (lf 9076798002144061571222) (lf 2007219)) (node (lf 47832447000599) (lf 12416524441) (lf 6241755165) (lf 9445881521099733975230)) (node (lf 14966579355) (lf 125908377247941) (lf 1876069) (lf 3277151))) (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 114912724066449) (lf 7315693613)) (node (node (lf 2214731785) (lf 116561655005256) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 6510288981) (lf 974935)) (node (lf 1253401) (lf 69823216705583) (lf 69825498701855) (lf 3211529)) (node (lf 123705863938201) (lf 44535120453641) (lf 61029942616135) (lf 11275395112))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 14698602707) (lf 69826438324327)) (node (node (lf 1812111379) (lf 17046683727) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 119311307448473) (lf 1040507)) (node (lf 7969714099905612644488) (lf 140200551833759) (lf 9371950412022486253726) (lf 3178789)) (node (lf 12013838499) (lf 8560262142083443753096) (lf 9076870067985174806694) (lf 14227767303))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 129205167022243) (lf 8117540287063797563540) (lf 59380607877168)) (node (node (lf 5704491029) (lf 139653412798566) (lf 5704491029) (lf 5704491029)) (lf 531454995955236886) (lf 9224371956933029675162) (lf 999532)) (node (lf 1286173) (lf 1630403) (lf 9445746397716005126304) (lf 3211591)) (node (lf 95119098552483) (lf 1925339) (lf 7047258153) (lf 102264782405656)))) (node (node (node (node (lf 1204357) (lf 13892812828) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 1695943) (lf 16040960235)) (node (node (lf 647199) (lf 14362001475) (lf 647199) (lf 647199)) (lf 11745452199) (lf 1777753) (lf 2023603)) (node (lf 84023517546408279781031942) (lf 549471593488007194) (lf 123709890928845) (lf 17249067233)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 468429893160960036) (lf 3342691))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 468396903785332744) (lf 941365585509941392) (lf 7315693645)) (node (node (lf 5436088337) (lf 126457259802696) (lf 5436088337) (lf 5436088337)) (lf 11879653521) (lf 6510288969) (lf 8523800631)) (node (lf 18143619751945) (lf 11732412989545260630046) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 10805780625) (lf 3837319128084159954952) (lf 4353927054535982596166) (lf 12214919222))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 837769598262853778) (lf 1008925627905540248) (lf 8523833451)) (node (lf 7969822190145161560200) (lf 17248542897) (lf 436900847076180048) (lf 3326247)) (node (lf 2751766563) (lf 876623) (lf 57731273498697) (lf 15033171975))) (node (node (node (lf 92919001391241) (lf 109963645616186) (lf 92919001391241) (lf 92919001391241)) (lf 59926403964965) (lf 9003002018649834291348) (lf 974899)) (node (lf 117108257235091) (lf 100617327796375) (lf 53332555816989) (lf 2089087)) (node (lf 2214846487) (lf 55530505183301) (lf 6913040483) (lf 3195211)) (node (lf 125905692598437) (lf 6241787981) (lf 7047028777) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 53331750395977) (lf 1941613)) (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 48934106603545) (lf 1859795)) (node (lf 118208171548823) (lf 1532061) (lf 1008927827197329612) (lf 3195139)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 130307766132933) (lf 3252619))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 92919941079177) (lf 6107603027) (lf 130307497500845)) (node (node (lf 10805715081) (lf 14362001487) (lf 10805715081) (lf 10805715081)) (lf 483379) (lf 123709622509781) (lf 17114783975)) (node (lf 396334361072533512) (lf 12819292335) (lf 140202833862871) (lf 3178773)) (node (lf 1335331) (lf 128107668906181) (lf 131407277777063) (lf 1105987))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 396363501956268052) (lf 1144045712428351662)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 3355738132) (lf 6241869851) (lf 8255135803)) (node (lf 50031738707987) (lf 2105505) (lf 123710025212113) (lf 3244351)) (node (lf 3020234789) (lf 1695949) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 6198790635083801870468) (lf 117660227125306) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 52232641372183) (lf 811091)) (node (lf 117108257235077) (lf 9076653869361651925158) (lf 53332555767885) (lf 572024230805094462)) (node (lf 4228112411) (lf 97926681079912863791333380) (lf 6913024035) (lf 3342667)) (node (lf 1026915284114751620) (lf 7315628109) (lf 128108474212521) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 5436416017) (lf 7315742821)) (node (node (lf 1433759) (lf 17046683715) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 5973401673) (lf 16443547861)) (node (lf 118209782210711) (lf 1564735) (lf 53332690034775) (lf 3293443)) (node (lf 10805829785) (lf 8486430125394151096454) (lf 9003056068993060733092) (lf 10201653272))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 101716168335497) (lf 102157552558725185994768402) (lf 8523735147)) (node (node (lf 14027071633) (lf 15301640271) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 123709622509721) (lf 16577781943)) (node (lf 88520954929289) (lf 17114325151) (lf 140202699612319) (lf 3277079)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 647175))) (node (node (node (lf 79791760533807327459983364) (lf 116560447045686) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 121510330785989) (lf 60480388137040)) (node (node (lf 1946361877) (lf 126458870415456) (lf 1946361877) (lf 1946361877)) (lf 34638307581975) (lf 14832853203) (lf 16846250171)) (node (lf 837756402579759250) (lf 581699) (lf 141302345441489) (lf 3178821)) (node (lf 3020201989) (lf 1794255) (lf 860261) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 139650460008506) (lf 112710479126669) (lf 112710479126669)) (lf 4228243499) (lf 4353854988144777674774) (lf 2023669)) (node (lf 1237015) (lf 9076653868811560468630) (lf 53332555702301) (lf 141304358756543)) (node (lf 6375858207) (lf 112713432342661) (lf 15369789603) (lf 3277139)) (node (lf 56628540153895) (lf 15906480325) (lf 128108407095464) (lf 92369446043676))))) (node (node (node (node (node (lf 286739) (lf 13087506460) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 778319) (lf 7449960547)) (node (node (lf 647185) (lf 1597519) (lf 647185) (lf 647185)) (lf 11879702695) (lf 9076770979996205891734) (lf 2056439)) (node (lf 47832446984211) (lf 1531963) (lf 105180088500219139439820828) (lf 9445881521099197104318)) (node (lf 14966579351) (lf 125908377182341) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 2483200005) (lf 11274936360) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 123709085556881) (lf 893005)) (node (node (lf 3288473609) (lf 117661166649416) (lf 3288473609) (lf 3288473609)) (lf 11879702697) (lf 53332287332377) (lf 974903)) (node (lf 18143619768341) (lf 69823216705567) (lf 69825364451415) (lf 3227913)) (node (lf 10805813393) (lf 3837319128084159971396) (lf 61029942616103) (lf 11543085063))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 128104984289417) (lf 14430134419) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 17047347326) (lf 5570207763) (lf 5570207763)) (lf 12282388627) (lf 123709622395033) (lf 1007723)) (node (lf 7969822190145161576596) (lf 1564857) (lf 1843297) (lf 3195173)) (node (lf 11476983971) (lf 647245) (lf 1908841) (lf 14228185172))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 1053937981860438178) (lf 9003002018649834406036) (lf 1007735)) (node (lf 5704425477) (lf 531458844581478422) (lf 1810525) (lf 999516)) (node (lf 51129237069845) (lf 1728707) (lf 9445746397715736690848) (lf 3227975)) (node (lf 125905424130211) (lf 1053962173398220994) (lf 860233) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1827023) (lf 16846282987)) (node (node (lf 647215) (lf 14362894422) (lf 647215) (lf 647215)) (lf 16040452267) (lf 53332287348821) (lf 2056419)) (node (lf 100615582834835) (lf 4501284809600976371738) (lf 123709890928797) (lf 17249059040)) (node (lf 53328528793629) (lf 1630279) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 1008921229322190992) (lf 7315693613)) (node (node (lf 5436219409) (lf 139651399532616) (lf 5436219409) (lf 5436219409)) (lf 797232803100295312) (lf 53332287234073) (lf 7986798679)) (node (lf 396334361072549908) (lf 11732696719070832476190) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 123705863905425) (lf 110514274869385) (lf 4353927054535982596134) (lf 12482723847))) (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 51133264076821) (lf 1144045712696983758)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 409636) (lf 1794139) (lf 8523833435)) (node (lf 1269787) (lf 1515681) (lf 436900847076180000) (lf 3309867)) (node (lf 55528088969251) (lf 876611) (lf 57731273498665) (lf 15033491552))) (node (node (node (lf 110511187435657) (lf 12482895930) (lf 110511187435657) (lf 110511187435657)) (lf 11611234469) (lf 1761367) (lf 1007715)) (node (lf 117108525670547) (lf 105015642742935) (lf 6241869909) (lf 69827243663423)) (node (lf 4228128799) (lf 55531042054213) (lf 7181475939) (lf 3244363)) (node (lf 125905424130181) (lf 7315529805) (lf 128108608659657) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 127005338427555) (lf 6510223437) (lf 7315742821)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 53332287348809) (lf 1859763)) (node (lf 118209782161559) (lf 12550774941) (lf 1008927827197264028) (lf 3227907)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 9003074085041039229124) (lf 3187075))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (lf 128104447402149) (lf 5704933395) (lf 130307833036972)) (node (node (lf 11879456905) (lf 14362992726) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 119311441764553) (lf 17114783959)) (node (lf 88520954929301) (lf 12819292319) (lf 123710025162911) (lf 3227925)) (node (lf 2617548835) (lf 128106595131529) (lf 128108608413863) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 109963377180726) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 414379549934518292) (lf 7449976913)) (node (node (lf 1677893651) (lf 126458199326806) (lf 1677893651) (lf 1677893651)) (lf 294932) (lf 6376087579) (lf 17114816747)) (node (lf 10404368998033204142098) (lf 1153025970560958624) (lf 123710025179297) (lf 3277119)) (node (lf 2751766533) (lf 1679555) (lf 7047274569) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 123157785346106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 4353854988144777773126) (lf 811059)) (node (lf 117108525670533) (lf 9076653869361651925142) (lf 6510321749) (lf 572024230804963390)) (node (lf 6375596059) (lf 97926681115943859833552900) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 1368103) (lf 14027432133) (lf 128108541542600) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 102265856147496) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 6510223377) (lf 7315742765)) (node (node (lf 1695903) (lf 17047249022) (lf 1695903) (lf 1695903)) (lf 3288702993) (lf 48934106505241) (lf 2023543)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 69825498701915) (lf 3326211)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 9003074083391570215076) (lf 10469212167))) (node (node (node (lf 188423) (lf 109962706092076) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 14430150867) (lf 8523735143)) (node (node (lf 7674638256168252833928) (lf 15302516836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 119311441666201) (lf 16577650871)) (node (lf 119307817394327) (lf 105015911309487) (lf 140202699579551) (lf 3326231)) (node (lf 6644129827) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 1695751))) (node (node (node (lf 79791760605864921497911300) (lf 117659958689846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 121510599237829) (lf 60480388137008)) (node (node (lf 1677893637) (lf 139653010145376) (lf 1677893637) (lf 1677893637)) (lf 279253416822489110) (lf 14967070875) (lf 16846119099)) (node (lf 981871590655615122) (lf 680003) (lf 9445746397716005191888) (lf 3195205)) (node (lf 6778363941) (lf 1925327) (lf 7047258185) (lf 92369177608216))) (node (node (node (lf 918828891648401540) (lf 13422362691) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 122610110881991) (lf 2056437)) (node (lf 30238247673875) (lf 12416639145) (lf 6510321693) (lf 140204578693311)) (node (lf 10805829783) (lf 125908377215173) (lf 15772475619) (lf 3277149)) (node (lf 56628540137507) (lf 15906611405) (lf 1925227) (lf 94568469331996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 909391) (lf 7449960491)) (node (node (lf 253959) (lf 14227767363) (lf 253959) (lf 253959)) (lf 12819243183) (lf 9076798002144061472918) (lf 2023651)) (node (lf 84022336846697872777953286) (lf 549473243359494186) (lf 123709890978005) (lf 9445881518900173848766)) (node (lf 8191210140627843104918) (lf 7822338331541218279556) (lf 486445941139456068) (lf 3342687))) (node (node (node (lf 4630683653) (lf 13892911144) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 123709085524113) (lf 892973)) (node (node (lf 5435957257) (lf 123158724870216) (lf 5435957257) (lf 5435957257)) (lf 11879686313) (lf 5973385289) (lf 8523800679)) (node (lf 13745439023113) (lf 69823216672815) (lf 69825364418591) (lf 3326217)) (node (lf 123705863938193) (lf 3837319124235667931144) (lf 61029808365639) (lf 11543830572))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 14698569875) (lf 140203773485287)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 1008925627905638600) (lf 1007707)) (node (lf 7969822186296669536392) (lf 1564849) (lf 53332690051153) (lf 3227941)) (node (lf 8338730055520019054755) (lf 876621) (lf 7047274597) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 12482797626) (lf 110511187370117) (lf 110511187370117)) (lf 1053944578930204834) (lf 9002984002601856041108) (lf 974947)) (node (lf 83418980732527781374738436) (lf 105015642841255) (lf 53332555817045) (lf 8188166236)) (node (lf 14832345237) (lf 1859779) (lf 9445746396616225063072) (lf 3342663)) (node (lf 125905692565667) (lf 1679437) (lf 860201) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1958095) (lf 16040943787)) (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 48934106603593) (lf 2056403)) (node (lf 118207768879251) (lf 9224227823600260169882) (lf 123709890863261) (lf 3162371)) (node (lf 53328528793625) (lf 56630687899719) (lf 130307766132963) (lf 3244399))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 1728595) (lf 7315497005)) (node (node (lf 9731940489) (lf 14227767375) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 6510288921) (lf 7986798647)) (node (lf 396330512580509704) (lf 12819325111) (lf 123710025195735) (lf 3260687)) (node (lf 15100813465) (lf 128107668906183) (lf 4353900032388126785574) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 102266795671606) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 414379549934633028) (lf 1076488969238724782)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 409620) (lf 6376104027) (lf 8523833403)) (node (lf 32437539397651) (lf 2105529) (lf 436900846807679008) (lf 3326251)) (node (lf 3020202019) (lf 876635) (lf 860263) (lf 15301640199))) (node (node (node (lf 110512261177481) (lf 13893058618) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 52232641470535) (lf 1007699)) (node (lf 86321931657349) (lf 135801968320663) (lf 51133398294557) (lf 69826438225983)) (node (lf 6375612447) (lf 55530236715013) (lf 6778806307) (lf 3260747)) (node (lf 125905692565637) (lf 6241755205) (lf 128108608659625) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 6510223433) (lf 893035)) (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 3288719405) (lf 6510288983) (lf 1728691)) (node (lf 100615985488019) (lf 1417373) (lf 995415378645057692) (lf 3252619)) (node (lf 10625473221738958618640) (lf 127008023060679) (lf 9003074085041039229092) (lf 3219847))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (lf 97318121824393) (lf 6107619411) (lf 1957999)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 417811) (lf 119311441764505) (lf 17114783927)) (node (lf 84122774184073) (lf 17114325175) (lf 140202833862815) (lf 3326229)) (node (lf 2885984291) (lf 128107668971721) (lf 131407143297191) (lf 13422362631))) (node (node (node (lf 40134926082057) (lf 12214460470) (lf 40134926082057) (lf 40134926082057)) (lf 96218878664867) (lf 119311307530437) (lf 7449976881)) (node (node (lf 1946329107) (lf 139652339056726) (lf 1946329107) (lf 1946329107)) (lf 1499191) (lf 4501428942933745877018) (lf 17114816731)) (node (lf 120409073885339) (lf 1597507) (lf 141302345474257) (lf 3326271)) (node (lf 6778331173) (lf 1794253) (lf 7047274537) (lf 17046683655))) (node (node (node (lf 7379454313395251101828) (lf 125356808634426) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 4353854988144777773078) (lf 679987)) (node (lf 702645114753925252) (lf 9076626847213796245654) (lf 53332555767837) (lf 572024230268092478)) (node (lf 4228112407) (lf 117111747322053) (lf 15504023779) (lf 3342673)) (node (lf 30239321546787) (lf 14832771277) (lf 128108541542568) (lf 126454038577176)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 101553310987325458780586000) (lf 893029)) (node (node (lf 927837191354318982) (lf 13422420040) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288670225) (lf 5973401625) (lf 1040503)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 69825498701911) (lf 3350935)) (node (lf 15100813471) (lf 1646665) (lf 9003074085041038983332) (lf 10470088732))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 14698586323) (lf 7449927727)) (node (node (lf 1204243) (lf 15435874383) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 123709622493385) (lf 1144050110474928310)) (node (lf 119307280507017) (lf 140200551866551) (lf 8265145767599913156766) (lf 3244315)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 1105999))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 121510330671253) (lf 495455339618631728)) (node (node (lf 5704458261) (lf 126459138850916) (lf 5704458261) (lf 5704458261)) (lf 531458844581576742) (lf 14698569883) (lf 8255283293)) (node (lf 981886983818403986) (lf 811075) (lf 8302034753247350751392) (lf 3227973)) (node (lf 6778298373) (lf 1794243) (lf 7047258153) (lf 94568200896536))) (node (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 9076798002144061571270) (lf 2007267)) (node (lf 30238650343447) (lf 12416639129) (lf 6241820749) (lf 9445881521099734106334)) (node (lf 12819112095) (lf 117111478853765) (lf 15504007331) (lf 3211615)) (node (lf 56628540203047) (lf 1695823) (lf 7449976939) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 1712335) (lf 7181459499)) (node (node (lf 385031) (lf 14228676692) (lf 385031) (lf 385031)) (lf 16040468655) (lf 9076798001593970114710) (lf 2023635)) (node (lf 84023517438318590189256710) (lf 549473243359494170) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 1318945) (lf 8412634141899923931268) (lf 486445941139456036) (lf 3309923))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 1008921229322191048) (lf 7315497005)) (node (node (lf 3288604689) (lf 125357748158536) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 5973385241) (lf 8523800663)) (node (lf 18143619768329) (lf 69823216672799) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 15100813469) (lf 3837319128084159971336) (lf 61029808136231) (lf 12214255623))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 1744981) (lf 140203773485231)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 1008925627905638552) (lf 1007675)) (node (lf 7969822190145161576584) (lf 2105535) (lf 53332690051105) (lf 3211559)) (node (lf 1351717) (lf 745551) (lf 7047274597) (lf 14362402902))) (node (node (node (lf 110512261111941) (lf 13087752250) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 9003002017000365523092) (lf 974931)) (node (lf 86321931657363) (lf 105015642841239) (lf 6510321755) (lf 884828)) (node (lf 8117288054694580748428) (lf 1613893) (lf 1859683) (lf 3162443)) (node (lf 95119098552453) (lf 5436448837) (lf 7047028777) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1712209) (lf 9224444023324234498218)) (node (node (lf 1187975) (lf 15033983072) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 5973401685) (lf 2056371)) (node (lf 100615985504407) (lf 1532077) (lf 121510330736797) (lf 3187075)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 134706081112293) (lf 3285391))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 5839167571) (lf 130307900350637)) (node (node (lf 14026940557) (lf 14228774996) (lf 14026940557) (lf 14026940557)) (lf 450611) (lf 5973286937) (lf 7986667575)) (node (lf 396334361072549896) (lf 17114325179) (lf 140202833862875) (lf 3326223)) (node (lf 15100813457) (lf 128107132035269) (lf 4353927054535982366758) (lf 1597447))) (node (node (node (lf 40134925950981) (lf 12214362166) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 414379549934632980) (lf 1144045712696787118)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 3355738132) (lf 6241869907) (lf 8255266875)) (node (lf 50031738724379) (lf 2105521) (lf 436899747296051232) (lf 3178801)) (node (lf 6778298403) (lf 12175328519692063703106) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 110512261243017) (lf 116560715481146) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 47834326425623) (lf 1007667)) (node (lf 117108525703317) (lf 7010591510958326464662) (lf 6241869853) (lf 572024230805094494)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 7181492323) (lf 3293515)) (node (lf 774711505958748292) (lf 7315497029) (lf 128108608430249) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 94569274638376) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 53331750363153) (lf 7315742765)) (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 53332287348761) (lf 9224480056518695862450)) (node (lf 118209782145171) (lf 12483657884) (lf 1826911) (lf 3285391)) (node (lf 10805829789) (lf 7896134315035445444742) (lf 8707908163813707907236) (lf 10200743943))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 5839151123) (lf 7449960551)) (node (node (lf 11879587985) (lf 15034081376) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 123709622509769) (lf 16577781975)) (node (lf 119307280507029) (lf 17114325167) (lf 140202699612375) (lf 3227927)) (node (lf 6644080675) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 13422878792))) (node (node (node (lf 79790579942186610048679940) (lf 13893025846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361732267) (lf 119311307530389) (lf 7449747505)) (node (node (lf 5704425491) (lf 125359358771296) (lf 5704425491) (lf 5704425491)) (lf 34638307680279) (lf 14967087323) (lf 17114816699)) (node (lf 120409073868947) (lf 565315) (lf 141302345474209) (lf 3350935)) (node (lf 55528088969221) (lf 1925325) (lf 57731273269289) (lf 17046757502))) (node (node (node (lf 86321394720901) (lf 126456320278586) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 4353827965996922093590) (lf 549504032302579762)) (node (lf 954848892909928580) (lf 9076653869361651826838) (lf 6510321741) (lf 572022031244836926)) (node (lf 6375596055) (lf 125907840344261) (lf 15772459235) (lf 3227987)) (node (lf 30239724216359) (lf 14832738501) (lf 128108541313192) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 123709085556937) (lf 7315693645)) (node (node (lf 1187857) (lf 13893173320) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 53332287332425) (lf 974951)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 53332690001951) (lf 3178761)) (node (lf 10805813401) (lf 44535120453701) (lf 1892455) (lf 11274616839))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 128104984289445) (lf 14295916691) (lf 8523735087)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 123709622493337) (lf 2056315)) (node (lf 6789122479188201341064) (lf 140200551833775) (lf 9371954918371161129118) (lf 3178785)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 9076870068535266164902) (lf 1695879))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 102816082649251) (lf 9003002018649834406084) (lf 60480119504944)) (node (node (lf 1946329093) (lf 139653278580836) (lf 1946329093) (lf 1946329093)) (lf 531458844581576726) (lf 16846119067) (lf 8188166236)) (node (lf 981886983952621714) (lf 1614019) (lf 9445746397716005191840) (lf 3342661)) (node (lf 88255274378863047984037892) (lf 1925315) (lf 7047258185) (lf 100065759117336))) (node (node (node (lf 139271) (lf 647235) (lf 139271) (lf 139271)) (lf 7449468967) (lf 8191327264458147414166) (lf 2007251)) (node (lf 47830836387863) (lf 101717107875993) (lf 6241820701) (lf 9445881521099734106302)) (node (lf 10671579287) (lf 125907571875973) (lf 15772442787) (lf 3244383)) (node (lf 88858040197222780681601030) (lf 663631) (lf 7315742819) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3842718a3c95470c545514aa58d76046417949618d6a14d44b0868f0e012a8e271830f12ae2a743ff4aa1808601143eb86b505f1182e305870104162a7e34782f0953b038451e47ad90da1eb254dc06f02912a662718956952f1b0436f4a9585622a4e06e82cc952303844794a8f89c62a12546c32f0e051cfe06e8a3c832b02340ca87270f261cfa545c6450dfd249e20584070ac512160218041124d11fe23f868709091d0e0ef87470f2a1d0a544c6b7072a1212543c0dd089d2a164ab8a83862220d2540c297053a26ee195878f93760232396c78f0e5929fe16c847694fb184436f49ed8d3a27b253dc1d5108d29e615789c894ef1a84351885a87130d7c1c44a75855e23f2539c42f091e1132538c61d0dcd29be086848094db18442cb496785e60bc4087896694d7082c1784a69806203da533c5cd0bc622a226cc4d909ae11f24f0c69d13c1299619983310139298e0ed81d11059298634686fc94bf1e842f487b694bb0744509493d855224f2305c6b50e061c04206868f0c160bc4107864c94b70cfc1a0809c94b3044c0a34a5789c6291a52ac38d14a1294e06888f28e0b01a405d47038e0a1a0c381451587ae14522cec6e30cda11322cbc59d0cfa165a528c42f08ed293e20a8660949b083432485b89497262c4824a498aea16da4dbc067136d291e31286e6948b19a41664a438d821b8a3d6c7ad01392906306826284b309640e24a3f80da092a51ec98b059928ee21a851908e528e636086f2946f1e4c38680048ebb1e443ae4a338c3a28ca51ac4150cbd1c8e3c88722946713cc3734a318d6215f434b4a2f8b9e0e341d1494985f62522516c0e11417282c1664a2b88ce118421d84c894531b1c513c4fb0dc528963b883ce94470abc1704a218d0e117a50fc50b097a11824a1c417074d11a617a82f3051a250a230c4610cfe11a250ec68305e1286e03783bc943315bc2b888f0942f13cc2274a158cda113a509c2af0595284607e80fb11f127a61b589e8941f10541d44a0d8c22166a505c675089d282608086af05bd281e1c685ac8e9f0a9c150809c853f0a7c3a7808c8e531ca40464a0591f621e24fdc1ad13f5280e06888fa9403036447d49ff88ce27f606882cc93f31a3433d89f893f71a3433d84bf13f315941f9845e93ef06040af49f5841e0bc24f9c42f089d27c620a854e93df045c17a49ed8d46218a4f5c76b079d27a62b4858493cf044c24149e586d6176c2c5445381c213d424f836b08a5278e08982f293c31a7c47049df8bda16524eec0dd08a1276e07082cc827304e412249d9840e0bc23bdc3810b351db63bd8717879e1c5c3b649d783ee0c6c16e49d58cd6161a4e9c2b11209269e2ba85ed134d27464d781eb049216542cc83f9005a0e124e7c5e7082a0e9a4e6c11305e9272e2ba86b7072a17ac2de49c98d5a07e416e49c78bda091a4e2c03b007a0b824e1c6a70d8225da4e0c5870cd61b824dfc0dd05a526f60d482a906020d4a4ddc72d0f1e1d4a4dcc61d0dc126de0f58248936b0014072870d0f261cc24d9c38108bd26c62ba837b0bd616624d7c69903d60e0c2cc49ad888211f24d5c10f013926a60e382ca934f078c2ca49a58aee164a4d1c0f108c91d9e032837d07791c3e3878767079d268608983950905267e31d851d0de926762b485869337106c3304999873617bc1cb49978d821b82301c5fd0c0616124cac18109b614fa4c9c42f08e926461d280a507451bde166867508a11bd637b86630de9263e366830492f70a944bd498d8d520c7c16f498b8cde1b8a4c4c4e308cd261e1bd8592930b18ec32c4983855a0b424c0c5790b291da63b483ce92ff1ad4179497d8a621acc380497b83c209120d0c1a102811c7638e877092f30ac416849778a3a1bca4bac33d05e525ce348846292e3107c2b2496f866e0ce404e496d849606f4126496b89e6153a4b4c32d05e5259e105809c92cb078c12449638aea164a4b0c6b506820bca4afc20f0491257636b830c92b70e5435b848292b31b0431586e092af1b1c37145b58b6a1c1a4aac69906f616624a9c20705820bd24a8c2070489253e19a86b50dfd253600c835f06c20ef24a5c2af059d2526105894192820cc44a3c68905ed251610382c105dd0a16142894382fa02724a0c33105dd24fe151820b049524f6151809c927715a42e38588927310f42314937835a0502495c6990d2215e44958464926b1acc2404933872a16f2498c4c101d20512497c301054a0912443c887003124b63e188af013924ae074801890cf219c3d68018925306b446b4927898606b40a349258302056a491c31f0de5248604683cf0e521e543b4491f8d2211542cc491d8a16118a48dc43b090524662ba85ed0b71245e0bf80cb0235245624e88a2922710ec23e49118c221b82487c0e9087e118a486c4ff0dc5242e046805b0e4e1e4c38f49098d5a16ac33982e0920f1d94397c08d0e3a1cba482c1d10595240e0ed82ca920306740d7809c91ff0d9c22848fd83aa0b2a47dc2b105991116222869691f3001404687110f2a1ca247bc0050e2b1c5438948f585620b2a479c2af059923c600283cf11df1c4c3c8876a8a2b0f8428a48ed8d8e1b823a7c7270f261d3a1efc3df003123ae3578101092e11da474c1fd0c7a16aa473c4750cea0b7a472c37b08bd238e2ec85cd11b9) (q (ReplayFast.packedGroup 6 0x2ae61ad8ab88a431b342908b1a96431b34190863f0de11e0e41287828c3f187c4f54783801a005c00a8782963f145c58ec63b0d4a1bba58dc3230de5200e006880295f3003457c4a7b83a229ea58cc03b007204b258bc66f059d2c56304864c9627215c00b800d002a1e924bbc6cd12ed2c463668abc961f0d9c2c44287850e1932586c36b0b1125de3538976957b1a9455e4b0b8e321d8c1c84afb801a2bea584c051032604c2583c0550bce08b2582c04b04512bf60068afc960710cc22749e58c422792209c41312412c063028aff800a1d2c1294afd802a005c3bc4afb802e005443349cf80aa273a57cc017002a1e42401c01710052bde2b38676920f07dc4834af58f02149a483c1f514210fe6200890707250e162cc859507f20e12155c09105552bce35482dc95e31ac432285b695df235c2f0882a95db05fc065811e95d719ec3468462847307cc17080f9028208e40a14ae98c8a15ec3074ae786aa1dbc47c49738cfa25ca572c6bb02b604640c0848095c71ebc24e879495c31fdc25688da93e3006425687ae93331b6c270495d90a612bc3ef49158fee12bc45548e591ca24543f348e5893212bc3f7489b895a12a43f3489788fe120435b839891271a642bb8696911f0afc19e895c91170b1c16283dc910f1a6447240bb85660ad447b405f80be02ea441c6990b3521f637386e109de140436189ea90a319ec34684649073052409f84b5023d207e340869508cd16fe15782de8b7716ec34285be82af055c1ee4803802a1e723f2c6810d2a0b143e1c35f08cd1d0651b88f70e8227ac31481de8f7f12a44f840198f9600623d7c7990fc91e963d487ae8f3b1f0c44347958f8e1e523c9c7d30f251e463ce87908f131f3c3c447878fae1e1a3c1c7a10f051de63d287788eef1edc3bb47b3881226621f1c7bf07c51dbe3de876e8eaf00dc3ab4361808e0d821aac7b106a90e6e204839a872f10241cb439988120e621c9c40107250e462008390871f10041c7439386b20e4a1c8c35907210e3e1ac838e87c71ecc1f14017802e0f8a006c00d07c5005600a83e28033223c00c47e58fca00623d7c85100311e5644580188f27225c00c4791900600623c4c89300311e1e44d80188f07207c00c4779907200623bbc87d00311dbe44180188eaf1ebc00c43dd87ba00621b0c36100310d561aa801886c70d8c00c43d387a600621afc35f00310d961b280188e371d5c38d47558eae1d523a4c7570e911cee3ab873a8e6b1d5c39a47258eae1c921e7c783079d00163c1800488731e4421c47458f221d1239bc7910e6d1cce3c887328ec71e443b147698f2a1da2388c7950e211d6e3ca875a811b1e4c04645738f0e15ca395c7890ae510e63bb84388e4f1de421c43cf8ede0f3a046c72701191c66395808c800b1c64002471b8e3600124b3c2ff12cd284601d8a1093a300344e84a1986ba286256fc48f13e524ae1b2892a921700e4485497b860225ea4b0c34112c127ee28489fa93f314244fc48e98d5a23a2526c6b114991d9e260876695bb171c4ce499986c226624c6c2b7131924fe17d893e840700f410141ff807a07fa082c03b0209080601e820088730d6c21c457386ba15ca1b8c35706e1190e20286428a57100c29545278806149a294c4030a510dce1ab837286df0d5c1b7405b8072016a02cc03900b1015e01c8056872700fc1c94391807e0e421c7c03f071d10761ff841c821300ec08441078076041a565c33d159526c634c89b0870b0d7c1c24075808201d2038c04100e101ce02080728853101c214442b880e10aa213c407084d0476021811c823f010c08f411b8086046a10dc04504351936206864c8433011410c421d808a087229fc40b0a7d0e1e1af83868c971034325464f881a193a328c40d0ca1150620585408a7b102c29e439b86c20e6a1cbc361072d0e661b0839894830a2c52049958816265248bc043122d2b06205840715812b6e207865e95b30c54187815295af18ec56ac5690b552b4e19a8ad18e120d4a39ec7090a62157a0a9c16f0f36200440387ff12ae054c39e84f30ffa2054407833511f61c241a980dd05fa1f62567c4ff14852afe35b83950b6d286e1ca8a1a91df072430a800511de2afa396c72d01192b3627f8a2c8ed718543b54acb8d6a1b5c383476b957e0b34169876b15930ad415981d311ed2b1e378865b052e2b1a55fc4eb157d2b1e377865b02f20a743c7c78f06512b1606e8a4495871a1433c859a8e231c440024ac18aba22da55fc4fd079d2af631d86f092f701a44bd4abb83f208a255cc35d0ced2ade4768872956b13cc36f4ab3855e0b72142c5430e1502de05b8284956313cc3714aaf8af2071239ec69d0e7a290a556c11705e52a7606e84ff14791c3600281df0e1a1e4c3a0477189fe255a39ec4fd09d60ac416680e301ae112439e45b58b6a0be239ec6c7056219dc37082cb036e17fc4784713885e285a0b7c4ff1539054e36382af0d460b344ab84490cee23ec06b80e3055e0b2c0db80050e261e4439e871b0eae1dc436384eb09fa05bc1e7831d0c0e054c1844aab81f207cc1704aa9800a15cc38d87570f112a9e12d81c4954713cc4ab416f8d8e0abc16f8305060e23ec16581b5018a05bc071871582a6001438a873c8e9b194c2a7471d84a60f3c38e874c94af295c5518a8f0ff6) (ReplayFast.packedGroup 6 0x1cc0158246872f011c1cb4073812601cc49f4aa594ca2a9404e4c69816601cc124433b857e082c19d82f09847173c31d8c2298cf15f410485b8882f105c2a64a078b9215a45034c6598322f1a631c36906da23c2630c6c10ddd317e31081db15b93166161811c895712ac20a8c5898bb203418a884287ef119423183f7070d316e021804505e931660c784fb0a9d315e105833f05e13156355866b0b59314e123802b0495276616089d898a31a442334b5596aa11da61bc625132d032e0658c369887310c178824b00da2992627c067189b07ac1264c4b8d822af2624c48b09e6147436086df0a92194c5b04c478c761a9c61d4c45872a0ef2621c041008a092a620c61d15b930fe3528ad6822b0b0c5328115013930f6206840b0df930ee2b485c50b55045608a82f2987301b41264c3782fe04721d6c5b9075a170261ac0ef09821182098c0db009a04c2619c52f0daa1c02618c2c1042a0bd2617c075028d30b60a18029028d16ce2d98398892313fc2484c2b85820d82059c24701660922614c0e101b21fb2613c6c1144d27be16189ee984b15d40f581e306c216f257cc8df1156114c466494790122be2177c94705dd308e1c686a70a3a16a433586ee984301542558130983f285c3368ab094c31024205840d0d66298424342c9802e0b2260ec015001a03d2164c015001a0f8c16484ec9837038456f4a15942a1b7a60cc6c30c321b82315c62b03b6270260bc2af120515b620a85488ad715ac2b64c158d1a119a609c63b0b550bde18082a90546299404e810f05ed30460858930981f044c35d84b5123529c627d8a70981b13ec605c0d914792ffe3588bfe977b1eac432886b1812073c0ee8bbd059a035447b887d0c5218644f58bc989de2f225dec66f131602ec5de4c0985a60b2c06a80df0cde0acc4c588f7177b1b8427785011779301e0ed862b146f0b2c28dc66f0dc113a6274851b0a9126ae35c89aa8eb328dc3ac836e980b18744cb4c0393160b2a587cb0f08c13006310883497ff192419b86fe945b13d4516495f85fe257a5fec0f110cd2fee17f810f028d05ee0a4817b02892fe606a88f697ef09dc13985aa97eb073c0ee80bb0e222fce06a82cc97e30b2c339858897df073c47b4bed81460294330402180420dca5b6c39516d9261e34c898697d70294050854c97d32d542394be7855e2cda5f2c9c903f219cc2d54961821e25825f1c1b305952f86361861b0dc12f7e41a862b10e92f761578a0897b71df42944bd9820204bc0b58a0897af064c09748f983ee07d447c4bc1859a2f043714bd58d5a040424d838d17a92da65b48728851b0a3410c4bd585c22f4e33a847697a32da41704bcf81de11825e6c68708c92f2e2738bc98d8a1b8a5e3c6e30dc20fc427389ea978b147c28c8920978719ac2c24bc181a2138c2314bbf823a0be24cec61d03aa26725dec61913d52eee29186a70c761bba5d6c5d117592ee630a86c30dc12ede31f863912412b261698ac905992ed6014803104912ece20a85cf13092ec60f985ae974b2e9441a4baf8b9e2eb631e865e9757173c1c683a68df3044c4f3847f0d2a1be41794ad78b8a2b5a5d4c4e30dc52e9e1b38584974b07940f6886697470b0435c821505f12e8620a854c973f031c08d4b9d957a19ac2d44b978d922e5a30fc42f08e5184e309861e97370db405d4b998876117a5cbc6cb12412e5633885a8972703c4232802d02892e461be89a28827106c20944978202125c504867508e92e3e1578a92971b0e342d44b8b8e361d7a5c4c4150bce197a5c3c5750b792e1634a8462970713042324b818d8e21325bfc30d0622056a5bec7110ec20e3a5bdc28916f5277601389dc96f7070c1314b798ca60e8a4b4c2bf12d12dde2318033070d2dd6282852f0abd2dce42883f715d52dc633786f093570bf453282f105e6085c4d54b6f886a10dc4784b6d8d76044c48d426184c207125b5c2c105860d7a5b4c2b905761c425b3c69906f616645b2c67d0d2211925b1c6470dfd2d86353851d0ddd2d7e147821896bb18943704b5b908a2d6618a880e93e7045c221895a892312444f94977863e25da251c4a3142d0c6e18e831b0e311dae33f8592800b001443787e101ba21ac43287ab152628f4337876b0dc1282e27f8a0a91df0e4c1d340058d8e00143f687e30f2e1fa415888fb0596255c37080d701c623ba5abc6430cbd275e15b89d696ab19c42d6456d93d615b447b4b538f3620044904005952a1f0444288ad16a60ac436389d311f60b2c4ab86e101a6036c0e483f1000a23dc3a589eb09a20c24183827904a52d4e36386150dc12d4618f86f086170c7c1854b4f8faa22644904b4d80aa0e923b6c4af1141140e3b6850292ff0cd44bf4b4b80aa0e9a5a4c6230dbd2d1e1ff84030a912d161ad8357089927164e287a696870ffc2028658839715b40e54b41907a1e8c41b8920967f22e444887cd12412cf62bc859a967708b40d9822a96731e2c3214b3781b20b32401c8af10052cd63508992966707541674b31817627aa0e5c1cb0b0d2cbe0ba812a965b06442a74b2b844e007c1154b2980aa08a2593cab9056e213a592c3ff080a197a276c36306ca1a5a228c29700aa1054115827f0cbd113e22783ed08a11356218814f09da135421884cd089d2c8e0b5816d0de52c6e20284030ddd))) (q (ReplayFast.packedGroup 6 0x155a030c06106f210841e047bb975a271a385c5ed0e151dc622f803308c51c2e2ba8bad136e31a22b0c4b3110d155e3348b32892317742c3440d86f61182205c0a50cbd101e20d8b2c8137026c2038cb10135101e3638cb887a3034c06d871a8137026c45b880909f628a443686e70c4a220204dc3d1115e026c4618709080e1fac25f8926880f026c4618a8d10da329c42b82b7081610343818319187a282416f88b301f229821e8c09b1186101c04d88c30d6622cc217848f07a221b45468709116e285c18880e11011102608f8142880f32ec1e8c6c70ee22024371809b1186101c20584e309e622dc3848c9e8137026c1e888ae81371ba4248870b013606b42a184bf1581026e04d88af148613fc40487eb01ba23ec65843d1948613fc40486c11971026e2b086e909221c2c204809b08161a6445d83d1113e304c2ab87bb117e2924459843b194a11fc5cf846287a30f4420484070be23282609c6e909221c2c45d854315832fe456048bb8ac21ba4248870b096212f4459889f149232d241fc2a515b1158660288ba892320fc203840b14ae304c4598c49116e158464281a70fd6202406e8490990b101c20581ad0ac1304e41f8c850d3a0f4465f82ad0ce60ac4157886d10ae0cb435d82f103e6083c45f85cd182532fe41f8a5713b620246608cbf0fd5330641f86c1080e102c0cf8561156222da65fca93107d32161e8830105f61fac5c78856907f22bc64288b3180a22ec34c843b0d8220fc42b82af178220fc42b8c85116632fc35b88bf0d822af418f886d096222dc6138311101132fe42b843b0812102c4898487096203e445b8c27131a2024658c31110d920fe64288b3180a22ec204840b0d76329441f8913116e12cc613889f101210543dd88bf1962261265ac7bb117d32163608c85117e1eec4dc88ba8f771b041e88409081a15d42f685b70f76215c654891118dd32a60e38a12990b292444f863b0d82101c2058b61116e12f42ad8bf989c6290a524c63b0b9a1a7436083d109320e3463885af157a03e40f982d90632215c17d82ee904b13cc39f43d187a2209241fc409081a170c2e68a49117d1eee1e88825041e32121fec38d08e50f6e31186e687b31b1c5ae43d18f76215c1ec83db07a20abc5dc88f3059624140e981c9107e0c54187894710da0ff4280895691030c3c41f47bb995232d21fec8810f760ff45e48bf8996b2d7441f88810f760ff41ec83db07a20c3c18a886d128e0ac437086230c2a23ec65a82ca997b188c28086e699770f6c1ec83d115f6102c2068c89065e1c1a13cc27915fd32e63708cb18c4a32c21b6c36d05a532de3368b1c996b2f2406a8c8f13d532ce21f836299630c5441f421983860862657c2cb17722f1c0698c8e995b03e423c49e38d76278a652c409081612c465242db83f20b6a237c46f0b5930f6204840b081a1a6c34e869f0d461a8446188bf10ae22cc3818c3d14c21a2c17585c0994f102c2068ca6924f06b44934cab83aa08a25fccbf913d532a61ec83db08160f4420686c70d822bec56588c2994f0cd43814ca58d76244a651c0bf05c132861bd83b6987b1ad461e4c9f834e1582546c40b081a2a3264ec2bb01f60b822c5c2b70b150b8e0ea88dc824f049c11542db85c619a416d4c9b8ce6199416e4259841209623bdc1e50c621dea583c62f0c62005a579c37d01e611924a1c0531285162e18f8af286db037c05d42038bca0154583822915ba162c0e5829706da1c443a38202993310bc28e86a708e5325e1f98460992b0e0c40f4c9385620c2416582690dc1324647b862d13d529be298844314dd323e0e981c911ed323617e82f284b30b142be81e104b105560aa89988ed71a443b54c8b860201a409f41a5812606925ebc05117ad268635d89a084c315fc1304c898dae1b4c36a8afa990f011402385ba990b102420685ba98c713cc5214ac796362b1a0d2c04703492da601c8b68984b0d5c6314bb7880a2eda209c3ff08252f162018bc491cf1abc47348f9807a23e224bc6af092d2f963568be488a3179c22844d58da21352573c75715cd2e563558b9492670bec4994115801e04525ddc48b0e2526762e8899c8eb30d5c3ac4b6f8d962eea5a9c35b16dd2d3e4608b4e93a3201c5a9446998b611a24dbc9b713a1268625d89a0975b17b4612407385f601ca4f4c29717591f9616387e4934b1a644d245c98b9227a2627c5f1189d315e35a8c5693cf1aec4f34261858a098259ac48f16690fe601f83f893df1aec4f74ae98da62ba2578c57b15e12bf641f8afc95f721b457d45b3808a16ca3d9c0470f650e6e023839a8733011c1cc4c73918600346394c838386086a5b4c05100962da2586c5690b922c32640c6790d0a0e120bdc17b023d02c6058807498ff02d40384c7d86f6119263dc4150b9e0e8a63cc415074531de0488069023e051a63ac5050a12005a639c8c3002e00543c3451587e610a20d2c64d073210942b1855b034a14520bfc30d02fe2dfa638c5cf071a2e565ca847698df1a1433c859498d7083c35c8b8698730aa461c4c43865a0afc17849338bde1ae41078395126616f415482a318d524ce10785ef188624ca4dbc5f1136d310e3498685041e17bc6214c6d8be2164a4d2c37b0be226925c3c5ed170d23fe2b3867111fe1662635c693154901ce49f820b0546) (q (ReplayFast.packedGroup 6 0x244a101c6a104062312164c3f902361c2403c82c9066a0cdc3518a770f5214c4440855f09621faa164c3f902361c2403c812105920f044be86d700090f0635088d107822312164c7090d3630cc09082030a6225f421d84b10e061b4c39e8b3315d6069c16488c284071a8c350869f0e121a6c6198a770f8a222446988d108ae0754251855701b2034c40681a712e2080c45142c98d1a14c438484b110ae0b2432488808a1b325c2b244578da6328208dc07907f21a7446f84570236142c652881488af1a7403c88df0782233208dc69d0d422354258811a84071874101411b8bc207542ab866501a22c3a03cc91d00f21b5436986d70d1a19ec1fc81210236115c52b855310de200c2868a011015154e284850b096232e4461846488af0fe448e811b00f21b5436986d70cf6048400284b119722e6208dc91d00f21b5436986a107f2128c08d8a5708ad046e350891d00f21b54369868d0cf619a408d8ac51189046e65c89fe80f31a8c1fc891d0e12048434d807914ae154c4be83350235154e350866708af1424462407987f2247456286a302421a6c03c833514ee046e42c843b023501e6350869f0e121a7434d897d18661c0437f8a7711a6199c46285350c920e0434c84570aa6291406880d908ce01e4406445788be273c34a8aa111010b2623e855b083e0e6208dc4b10a6224d459986990e1225f419a8339065e0cdc08d8881019a1cf45ba88930a120b2203cc695087e115c550809d00f2059c188815e939f14242b2845f08461a54550809c92e3142425e8970923b0fe434e89cf13f21a7451888150d3a1a8446a84b10cf61a3448e8ac181a22912518c669166d273e34e83f9139e27e656288cc939f1a7435088d513c215d44f6869b0d3210ec258869705860b043c38383183a1dc242bc4b113f1199e38486a10d3e1a6c53b88d3066a253c61986450947003400a80170f290fe656283f888a3037433384a287f32b841fc86d708a2231c606880b10de274c18a884088a3273c57083f90cd2114447e88d688a31a3433d868b0d4628c4560885f0bca215c2284a318d42179442b8cb111a1273e57083f90daa1b4c36b869f1972273c4c48876939f2b841fc86d30daa32e436b89cf131221ca4e7c6d30daa32e436b86a3173e273c4c4884c939f1604346867b0d1611424c4c68d0cf623ec4ab80d1131117e600681ee88a312b4350869f0cc619a434d8c210f6a21ec44e8caf08a10fe633483f90bf22cdc40545f982420c4400243f996120fe433185f91372235a2fcc5e5181a215c40843f996120fe446b8aef10ad0fe6584869f07f22b0446e43f9895a2c2457086a10d3e1a6c2f2885711a21f34448843b146217e445380551842273c1fc867d07160e4c06d80d30b7a1d840f98711039208a2518c6a30bca215c42f86a111a210ec331869b09660e5459989f3122614dc518867d15e603446228ba908c131161ba837d06be085400b86450b812bce33488fb059e21d41898a1694632bcc3c482c114612c2657086a30d421a7c34d8699188a2c2446c88cf10ba203c2ba843b01b230f447d887296131a8c34f8c0d10261ff42ba8b9f1611311634c8ae10d461a8434f81210d36311446c88cf10ba15d421d8c690d2e30f416182c110e6327c00c4cb987060e041f18cb5802a005c1af4c45895a1a642c086a10d3e3114469843b184222a4658c4b31491311625681610d32160457086a30aea2e7c5848a7710a610ec6104b09895a179434c85810d461a8434f869b08a2034406d8b090876308434b8c3d188a2a644344b098242198c45184c900aa10544e783a907260d9c3b084610eb62c22228c8fb07f2228c434843b18790fe622883f9139d329e00a8017001a1e4a652c0d90aad3286322894e95c31a7409088db15c22334650867b181a205465288df0bc218ac18a884a994b1a746068815119a1a8446a843b13c204842c08c691156308602a85e90d421a7c331841508a2273c1d4839306ce1d843ad83f901a2036c2338b0986e6138c1f786de87f32c24610818d07f1328634e88db181a205435088d5087604844f089ed0d36179442b88df0d3215d46348697057e0b0c16088790f0e327e4ab838301e6138c51548578cca215a642c5790d2d31fe1c086310b2d25d615f897498eb0df42304c3d8dae30f2634c43b0d320dec2f584b3072a0ef41db8af318fd312600b8776988b1a64429880505820b0c3bb838301e6119a61ec2bf0d2d15862b08c1d88ca304e27180d114792e7e33185eb0aea24444c34b338086011c2414b2d8cc626e2583c043008a0bba560c66911f92a960ba812e94b7296c4704a8d8aea07a42cc4967838e259a532c0f914c707cc530c31905dd296e35588d4834b011c298897d0dfa06944594a498cc619a45e04a1794c629ec40b49ab8a2e2e8222cc69108b2166a4b7c54f099a14aa4b3c6110b2924ce21d85608137026c499493d813624f2493c09b160d240604d8c7485ef026c17b48c381363072164c09b0591045604d8114917f026c55248bb813626aa006c09b0019005604d80148e9f026c3a740178136005a45bc09b14c902de04d80b69167026c52d48af813625ba44fc09b12cd11a604d84689103026c480409d813602721bcc06706f23112436c6d7058a28c242bc1d5101318742c347eb9032217c42c83c181ba) (ReplayFast.packedGroup 6 0x1fd433281130d36278419a8c8d0d021a5416182fd0582085c61088ca805b1a8c03c869b13da00b4331855314ee1f7c40c87a90a6212e41e08a6f06021c240d6873d0ac60fd42148093137a2a7c197816514ae21620b2c16501e20c5c3d2820912f5154e34d89ed0cc616d42a985310e1225c22dac663005a27b435080790d361f6c41481130a6212e423f89350d2a1a3419a85b48cc71a8c37d89410d461bec42e866318422162331c6a30df627b453b80790fbe00b440c87a90bda15d45268af30602198c25a843b13461a6454f80e90f4a24444d346fb8aa627b403c86630d361bec107833505f60bbc5838113148a26e43f946fb8aa600b44f680790cc61a6c3ed882b02260cd417e8c8d17461a0434a82c3042e2ac44134669874a264402b4553805a27b435080790cc61a6c3f7882905fe083c19a82f1023624021fcc9bd16661c021e0c4bb072a01bc2f78a1b15e20efc1f98b130a6e26b210bc113096a303c5c9836082371a04349820f02360fe2030c4bb00c100b610b89ed005a1c2435180790d3629dc3ef8531097206b439e8a5710b22dd41e0421793da00b438486a10d3a01e434d83351866085c17e8553022625f425c86fa8aa727b419a80790d3a1a8401687090d3630cc10b84570cc619a425189b911a2154c46289db120a31722a9c1ad0e120cd46198457097e27ec65c869917fe1c0429a89ce842f1c2422b83350fde085c298897d0e061a3c36b86491542220442b8004805b1a8c461802d10ba308442c855312832cb442f455394ee12d421d8699149100b646189ed0cc61a6c19a82fd160e27cc0898c8d17462504349868105862684506802d0aa528363318669059a03844828ab116b500b633186690f3a0b345ae80d1108204fc0f686e1005a28324f9c6a10cc6233c5ae86e309f631724d0c113096a303c6168202918701e44d088c3165a1fca461c0790fe2198c4f9807913da1b5c3f086d50da6230a4d0c0790fe2198c4dc87f3134227ce55887ec934315d403c86a30fbe1a843f786630cd21a6c21d86990d2e0b0c16082cd0f5e03441c18ba908cd14ee0198598842f003400b8ac480c3044c1ca89a113e617ac4e58a8915e211040228217042a14ec1b1809d00c200324d1c699134527b6350869d00f227b43fb87d711aa044c551894185fa2bcc10b894095471a7403c87f70d4223544f681130d360bf44b48879158212d446684b9154530863318ab095471a7455188da958327b434e80790fee1a8446a811305fa2b040a140b785fe083c05b8b8704060bd260ec2ff041e0bba4d1c38313452e7e10782f695171b4c5454b338a760272587c20f05ee092a584c38303da220a579c1a903320272577c11312d12b8636a85370df92b1600a87ae953f050c0a4811100d2027252dc00d002a005c3c446fb8d1e1a3417986fb090128c632487b2834b044c25c853108fe120421d868d034928ae36a8cb89167316c459889e92cb081c4b24893912632e24dbc3190c6a145c381449f936e122c24f88a2936f231424988a080bb01740a442c980d6027205bc06305fe083c17782f5123a2ed405b813e823717b44db411994b61a9435388d280f31a6c03c811b0d3e1a8c1648709023219944308531066a0bec38087030d1e1b4c518411982360b2438486a300f20484334869b145614c44b8811915262162515c7090d3628ac53b4a4585f6083c4f7809b0bda1c2c5d6807301661a0445f4a3198ae1932515c20f066a0bec4b882ef05e214d462c49f98962069c285873c92e3083c19a82fb153e1c023b6c4a70ed91ece2e087b30b71259e2f183a28ccf19142bd85c08237046c34f8667158a232a333c6a30236199c56288588ccf046c164807902421a6c107833505f60bc434082c3158a1a84331869b118a199c4dc870b1191199e4e585528237198c08c869f023626e446e411b82321a7c46c84ad0cca199c4548699117a225423581210cc619a45338415059a03443718bb909c6046c5e346658d3e1a8446941198d46199416480790cc604644b389b910bd259e2f685750d32198c33482cb12ce1b8208cc0790cc619a434d820f066a0bec17782f10086046449e82cd05961b8c06881c709c6091440f802d16d523be3b288ee923b1a4c10785bd18a6080a332c2c900f2198c34d86a114ee083c19a82fb05e21a0434786950cca24064dc88d0918732e44c447eb8da6224a333c699087612cc1bd85608ccb17b42ba89af07f21a5a2abc3ed0745114619e82bf05f10fe61078203170d0b2634e89f90d3a27b403c89e1041e1a6c17d86a111aa1f5c04d89ef0242198c16489b911bd0b2634c870a84070b0c61540798d3a19a434d807910621a7c35086a3105e20a440c833504061c242988c3312fa115c38187830d1e1924550888110ae0b3406e8826840701e4164882704062cb441642c980f21144415420380f21a74418869f105e1a8441486a3103215d44158c0d0ff2048434d8699087631a461e881b00f2208441584ad0d421a7c40e8823024219a420a85e3059a03444ab8bb909c613dc27389eb023728ac3b1836707260e8a03cc69b07f201e408d870905921a7c3518a5704060cd453b886110b214c428283c187821b4c32286fc8407295c38486630d3630cc101853112fa1b4c1e08553937223221e0c50909622404006801506c2)))) (q (q (ReplayFast.packedGroup 6 0xb2a670c69519c132d61be837519692d8e3698b629a1f327c2f88a4d135e078c1b04c318c12298e1f18017001a00541af836308bd1a9e3538a6280a7014c5e9c29d04552d463668b5096d31b1c33b447b88f60e5a2e5c5d718610b6e0fc82db0b960b841408b68936f04045e98b95136e11e265bc6d9196d0a36144828d0ccd343614e82971241342e36186190dbd32ce2ba89b1110e26bc0f18cb299cb147423c49dd857e2772191c6b519c905ce191830702e61bca56dcadb077534265f086e709ee27aa658c63719613146628888298cb319437088f70b0633ea190c61d146d09ee190830504f61bc25cbc6310c5e005237ac6ef0dea09d45cb4a3197c22f1a0bdc17b0289259602189649457083451847eb88ce1fac51586969a0f1b1c4dc4d0598322f844234d038f26171c3c44bdf8dc61b9c3638bde9a03135c2334cc189a2330267fc1770b7d33f6350838d0ba616b2116c1d504592a960b58aa499f7030c33b4a418d6a1b5c520888e99f3098c4474cf782ce27dc2af4b778c5e2dda67ac68f0e0d032616380c8955b0b0c5564cf3836a134438a4cf19972166a677c35906ae21ec63d889499db27ac3628bc699d702ec16680d3199d33a60d9870c97df07745f744918cd61242662c2af0562213229bc4410a6e33125e9c6af17a5339e0bb852899cb0cf41784ce38b9a16aa145c60d05161932670c3e3002a13b266fc2610f0d0606447818109b614f266ec4030c3d2cbe0b58b2e99b72c6c4784cd79162335a30fc4010c3e22c2002c00510353366350861e924b136c4924cd791121f144904bf389fa2fca520ca410dfd335635a89d896f718345bd4bf38c5a1b9a1edc4fd07b52c6e3628bf2857b1b0458d424f857a093c4c74205840a0712669cccf01c633460ec82d2999f23dc05d81cd0595333600780070f5d332e16e82df03fa07ec50844978a3a125a038c37b077a0edc05a8071005600a45b34cc9858e0d82663c1cd0e3632fa662c487122e1382661c50f08cd33061f88502997f18b430d8a2499771b6c34b4cb78db632e2658c56f0b5117462e785d110412f4e0808bd2995f323c0698ac8995b32b42314039807e00e41d34bd397a62822656c45f0ee203ac1af4ca5886a11d2650c4cd086a11ca64fc37b0be22d6e4aa8b5b16cd31d60788c7499330e0c0788460992f00d41af4c93887a32e423080f106c61dec00b4c8b8d1a1b6436d8cb908bd0176078805c87ef01bc03183f69647174c2e388a68b130d5c1ae8589112113b6006801709d92c2e0b48b230cde0b7a31fc63f03ee2c2a587c6b9161d31c63638c92816f1ae405b45cb8d5a172a245c48b193122ce35a88b2943717bc50d4aef8d762bba3bdc6990ef530863508c20983f128460f43f98d660fe25f5c2ff17d5124e3558492961f0bec5874a6f8d4a29ba59ac6a5166915ae1ae856a842f10ec10b40b78bda02da56ac6ab18e11be635d86f88b97172c56a48b385fe22ca5cfc6b9173d2476344891c8a1b14242864a1b8976286a1bcc5ef06f1320e0168a22891b1aac2464553807e154a5c8c4c11721281e3558a0696db12cc5b6491f8d32247a08dc68902352bbe17e8aee88b319fc22c4c3d8d6a30f2546c5ed15192fa60d48c8a8ef715e43bd45bf805a16fa559c02d15652b8635d8be895171acc57044518d6a11424bac6b512e9199e3588a8a85131ac433342198512086263ec0d718d30ad41664c598bca08aa629c65b0cbe0fac20e4c4981f20502598c9b9108d277635c82f08e7f0b3439f867509fa2cc44ee89be939b1aec4e64c45802a00346244c3180aa08aa3c2c7850a4d2cc65dc8b309857189441d4c2380d20522610c5c1071611da5fac35906ba16a2246c42f091a0ff25f9c4eb0dc51bb64a085d3071a1bb42d740c981920c325f5cb07113e01a40d5814893eb1ae44fa4be98886045c2404ba384fa16aa3bac7250ee92e765f5812e887302ec21c8676966328f416684eb16612e4e3ae836e96ef15dc2ca4b718e221c8402d4b5f81760b2a536c1c714d92d6e078892a966b18ec5ce4b3396ee2e621b6c7290e322fd41b645898bb21622249c4930bae0e345f44b2d8a3a124c2b64b138d822ae2537c63b14dd10ce2178433020d2c0e06b8b02888b0b1c2224ad583f22b52585cb7105b92b16595805895830b340128372954716f42db8aa1837a2d7a375c6770dd616aa53bc3f7006a1192537c5ab0cd62c72498c93101e20d82531ccb708e925062e9838d1281257e10786b90bda2eb44af4a4d80de29261bd85f107792596020814486ff01bc17f85f112ca0efc1de837f129a2dac0858147017211a2522cc230eed25066568940941b02b403d49fb82ea11d2331c5b50cc527ce27d8a3c93db147423a49e187de1d624edc69918f9273e34a820313cd26b621b80bf08ed269e0d985ac9343317c425497b8d9a1bc24b8c7110e8e07fa4a0c4730cda19c43798a630b591f0e1b187c2926b18ec37a48c38512320a27ac4f5183522065b085a50ced215e1c6880485930104164473d8a3a2cd237dcbbd10e9105e0c884168cc7323c1b645b5856a2fca2a9c40116150db61b682ca80f303bc03c43c18a7e121a0d2c6b91861059607380ed0f2901e607380ed0f3900b634d80790d3e1a8c016866513c21fd4430816511b21c240d241658d3e00b4351886100f2) (q (ReplayFast.packedGroup 6 0xb43d48047008a010c364879905fa0bd4177869506320cd430284868d93004400780070d921e7454a84508d93114436387a9008e1ec43de80370022001c021800f1236303c2588ccd003230343c8864194621cfa228c7a9012e0254047804500861eb415f8451065a0be2228c7a9012a023c04b87ad065a1ea435d87c70d720b8c34d86870cf2010c0228095011e025c3d684510fae0044003800f160e1b243658121093a0bec3d0878f01ea1e4406c85d5012e025404787b10f7a00dc566892d14862b241668bc909c61404339846313d612f43208b8d0f6d1e3e04a808f012e1d0e18887ac8e7f0c543bc46cb8d962c1a364c7a9160e1b24365c2fd0f311b263d48011000e003c00c8b070f521ae417182fb0f4217543d486bb0f8e010c0228095011e025c3d684510fae147424a86b905c61a6c3d887bd006e1a9c537899f0e7e03fc13e86c90d961e3c20981930a991cfe023804500862c7437986ef0fa60c6431a86b90b821a4c17c46f58d6e1acc17189350fad18163eb851714710b8e3c98d250c0a218415788f3059603440e380230e8620bc68f82e310921bd43e888e08deb22f4465869910261bd446c873f035a1c241878b750a1a21dc653895716ee138c20685f68fa32124157802d112a1f4450a8d428e87071c15788130dea236439f81ad005a1f4c10f830104720914568814300d2189430e80f9013a0b8413881b30e860802302c7931a4a1bd446c873f035a0bf456988e1180a237445e88cb0d321bd446c873f05fa06b456988e10d82204c01688950fa2290c56884e30c2218946a68849058207941878b2d13022cf443b82cd05962f041bd860501a21a1c2fb831917d51e4e3c984e31a561e4c27189571a851e4e40986f511b21cfc0d6802d112a1f4469688e10d82295c43b82b115b21e4c430831f11f618141654793812222f446588130dea236439f81ad0fa60bf445b810f185a050c0748793128a0b0416e8c8d0d0e22a46604ad98dea236439f81ad1026352252bc6f511b21cfc0d688131a5a23841878c37109122f645e88771a7a1bd446c873f035a204c52b8ad91a4a35266968c3711c134b638485350abd34963e9893d0e9e20bc68f884895b31bd446c873f035a2b6442486251a3e20bc1808ad18dea236439f81ad0dc2265c6968ad111c122f63638d2505621bd446c873f035a22f444a87d1107e20bc469cd5303a60b2a409c4890e7e1bd446c84bf11961bdc25c88d31a9e35244094d4798fa351a6a9c6c711ea1b840e489b69aa30b3407180d71a8d353e27f8c1a8feb2f245dc87f49a9b1cfc37a88d9097e1a6464c890f0f25330644388dc8feb32f433189ea8e7f1cfc6a187f50e7e0c5450088128e7f1cfc22387f50dea22f444a88491a760364409831110ee2f84363895718e233043704b2d8562350a39fc8cb0fea129c06e88bd112a1f4439f4b0180de044c52c894915e528563668b0093db12544f648e38d9a181222ec45b08ba052237ac6f509c6238c4ab887691c71bd4271830f1a5522a630e8581105e0b8c51b46f59152238c6a6881311ba0c54315884889f3067c180806f09760522274c4f31429105e20a84e9165a147427c854d082e062c5db86f50cbd35364548a7111b9352e27d86e6915322a44098d4b145221da6a5c8a91026344c69ec30f109122a66a588cb0d32160469e88bd112a1f44454837b186a119c3fa842d14ce21dc18988490c4a33ac6998d0894cf00b415889570d8e23d427b84e7177219dc1e781b70ae522a645e88951152299c20a8d4d0c4a198432c8295167334cc5dc89970dce13dc3b48b3892a3078c4a8413b95e604ec4a44a4d898229326a6c3151091352e51688130942352437bc0e30dee009c1694d49917a22543e8831518fa21246a3cccf13ed28b62508a2c9a8b01bc180824c9a870c3c43b4d4189e6291a52cc4bb14b134fe2608c9e9a7b34f450188769a7b034418788491a77189428d82cc9a7309b401781f0989b018c6264d37887612d42314d3585620c2221cc02d087128c65188ceb99d6334606d8cd096b70dec2608b5a942b187450a4d338d8a139c36f463f864a18fa491c6cd124534c607e812b165e05b44734bd18722154c3b081f717a134be19786d70e1225f2696c6c70d8221dc19788e09a57291c4244d2989fe2b7a692cb5d1091260634c8c99121e1e4c0f28980993718444cb49b791f60ac437183f1005a336c2248d24928719cc1664927924e2cf22edc61d0bb61612350c69f0ba60e344db44938bd21a840fc838d092633f451d85af0a3e19cc2b8856f19360b8414081031285349e18c85be9a4b17fc33b4d2383920acc1654a1f86f6287a68fc1d11a3d09e64ab86c705622ee463486e10c46140c268830904f20c1a634c0d318d1336e63e8cda9a43123c66c4d1f8c4a28da68ec2b11526346e36382b1005a255c60c86e107e2140c2c18bf3899e19da4efc57513bd24c603784b505fe1aec0898c0f12a624c40a249f797c22fcc58d89ea89b7136c4fb4d19805a0ac436686769a2f0a5c14e872c9a2b110c08684829a2713ec52349439286248439484110e22013c1d34c2f866a042c64642dd985a30ba083c2e105ba05d4083460584f6008c4c783070de218140da80c115fd2c0613d8023063e26342c5898f0de202fc0d98b00944319e45104d11998a) (ReplayFast.packedGroup 6 0xc6405287d307221ac43b087630e0e1d6c31a812b0f422f5c0258bd082570e7402380450f621ef42f78b870b7a1f3c2b385d90c26120c2c2865907ce0dba052c011000e003c00c81730d4606ec6668101031e11ac26484c700b611d428f88eb07c61ec43de85cd02561f3c16d8483014a0e743de827d0b4e242c051840a8257004466681730d4606ec080818f08d613242638007001e00641f1805b11d6173423a851f073a011c02087bd06f604ac13e85a703f21e8424185f11216028c56d412b8022001c007817300321a8c052c2e112120ae415d82b705020d2a02dc1730d4606ec0088007001e00640c7828b07c61e1c1ce810108d610b433a843714120b8418c82010a2e147c236805b17ae064c3d0812b025e007405180a50a9e138c1d682e303f61214681869906f6119a242c4e30ce210b43de8037172a18d4383867908ce0d9c1bd87cf0c0616141f88b52875b063c02380450d620eb45c386350f9e176432f405b84fa05cc0dd87b10f7a00dc046871f08a204ac097801d11f2016a228c7bd04fa00dc39687530a8e255c195420182e61a8c0dd867514120404170827d086a10dc3388011000e003c00c83e30f0e0e7423c820103f207ec1d8845115ce120c06d812c890705cc00e801f129511463d88037165e2a9400e8b708763064c5ce420184fa0e740dd8011000e003c00c8047008a1ec43de87d307221ac43b287630e920ec43d08201170e06cc3e785d90c26161a1d8c7630eca09f40b987b10f7a00dc5eb81f50e321c6c0258aa4875b1ac404a80450e0e321c1d6853d076219f468043e3873a05cc080851d092e339423a8325064e19d433682e116c2169c31a87d30aa6321c5eb85ef0f410a2e0b98101008a1a2c34186bf05160f8c3eb8b610a3a339431a8475075a19d417185a705c10f8e346867b0022001c00786d70daa219c1f18a2906ea330c3c8428b82e60044003800f0da61b643eb897710cd09ee068826391e605ca0c7c26302e61a8c0dd801104f63334003800f0032025c04a808f008e010c14587c708fe145c2a5818f0f22114435987d712461d0a228c0470022001c021800f1236120c3ce842d150d0d2e3d887bd006e26ec19581930ea204ac097801d11ed0a2e0088007001e006413d8ccd04c60a2c0b986a303762f7408082af05c209f43d887bd006e0d2c33684750a3e14644ab86c31376104c0c9854e8697098c371428b82e61a8c0dd8bdd02020abc170827d0f6200dc28e83270a9211d4336843516c218e4209426382e61a8c0dd801104f63334003800f0032138c13187c70696034424284510c0e0a2c34384630a89181e3e38bdd02e511462718011000e003c575845085170044003800f003209ec66681730d4606ec13187c7090a0d2c06884e3051624e42a2c0dd0f390a2e0088007001e00640b9827b199a1a8c0dd82630f8e04041a580d1012a14f42a28319090a0a2a2a2c011000e003c4338a290d8e1e445ae873e8517138c04b8095011e011c0228011000e003c279892d12e611842318695085a2dfc23a85450a3a1e1c383828b0c6a18342de8cb90b861f3c302c61d0cb112160dd81730d460d2c0808097012a023c0088007001e037449686990f9e0abc06c80db12060b843c88779090a0c4c3d6448582e60abc3d887bd006e23d436381b318c9098e0088007001e0064131845189e61e72131c047008611fc28b8173012e0254047891b0d661f5c29f899512460f843d686f50d061a2404b801106320c341878262869705cc3518011000e003c0808d31025a04ac050854708ea239c33a843705c209f44a5801f03662b9a1a1c047008610ec48d867908c509ee0b982af059a010402180d102820d2c4b24279817e11d20ddc173012a011c00880070086003c24481bb04f200644f884950f8e246c23f86790d6614fc26b8a531a6d09e60dd8489008e00440038043001e09e46668ae3095e10ec48d847f0f6e256c359851705c61f5c3608b1c84f305cc15784890082010c0d689fd028106ee24481730d46025c04a808f008e010400880070086003c3ce848f0942129425387c70f961edc3cc847f0a2e14c43eb89230f5a12140d6830102821e8406880f712960744189877882e711443d481bb0d6a1f5c36686b905c60114021817305de0c6455e417386861ea40dd86b50fae114436686bb0f8e1ae4171869b0d0e19e404b8095011e0044003800f05f60bf43d08ccd0562175413c82cd059605cc13d8a4318d224b406880db03aa0724271846715ce1f3c1b3837b0f6e0e344c843438f5206ec35d8011000e003c57182fd0f5206ec35d87c70022001c007878f15c509e600882fd152633320ddc4510c0a1ea40228043068609e41778319066a1f5c3e386c7008200440038043001e1b2c3c9813f028e03444e187cb097e1e742178b1b0dc613f4158802d0d8e1ec43de8d19060a09ec0dd860712f21b84134871c8f270044003800f035a270c00c478f8082010c2448495028e06b43e546cb856200b436387b1006e004466682cd1486036406d80d3060a0c1c0b98cf311e909e634a868108a20ac436387a9012e025404787b10f7a00dc00882fb05fa1e8466682cd01a2036406d80dd125a23d44e986e3178207540e484e30f9e119c1bd84c90a8609e21a1c7a9008a010c17c834318b51b26271840c8c0b))) (q (q (ReplayFast.packedGroup 6 0x1bc3ad8a4d03c607ac02286bd087603a42324897908a189445a888d0f921b8433386c710712256312899711b5222e68f882a90ef1a641bd8b67123e119a436c4ff0dcd0b7608782dc90c30dbc68a48498d22166a41cc8730622203a417c069028d204e35b869a8f1f13043c747e58602081c4ec82f706621adc4b6874f015a02d438247d78e9e051a3e9c931006e303a3e8c6b706a51f3e35887008f9703e42df434986020d2439f87c7821e0bba3e1c67305a2071c47f47bd8c7617341c68bb10c951eee0168b508f6f0bfc2fb425f821e0272102c2c504be08123d9c2a90e091ec64a5810101a211d421684668f5b10ec13d8696800f001c580413b800e04ea3d4c0071a7d1e860038b5a8c93001c3244799800e32d23c9c007192d1e3e0038d0e89db001c2764761800e32b23adc007193d1d4e0038c9286ff001c1bf4751800e1f0a2f5c0070bd51d3e0038af28e87001c54f43f9800e0fe22bac0070ae902de00380b68137001c04d473f800e24f217bc00705ed1c7600388be8e17001c5b543e7800e0f9a0abc00702ad1bd6003888a8dbb001c3a746cb800e1f921afc00706bd0d96003836487bb001c1ee46bd800e25321efc00707bd0d8e003836287a7001c1e946b9800e225a35bc007116d1ac600388ae8d37001c44f467d800e24aa04ec0070139199e50988f310fa076406a8cce8ccb273c08982fd185905ce10481728ca31b1c370895718e2134465f464d896611f21e0c6bb13ce044c25c83c08c970e342e9863b15aa03e45308b348b3f02645bf42878b3e0a1a171c9dd05c5192665982e2851b0a34171464594560b8a320c9df05c518e62cf8b148c27167c677460798ce0b8a301cc2105c517de4fa82e28beb31ac17145f392be0b8a2f7caa305c517b65b682e2834b069417145eb973e0b8a030c06105c517062cf86648b7b2464171411b82360b8a2ddc91d05c504662cf81188b73307417145b78cce0b8a22bc45705c516c64b182e285130a24171457d951a0b8a2bdca1b05c515d658782e2816f02dc17145478f660b8a1bcc37905c515162cf88c28a332a24171450d8f760b8a263c86d05c5125e38582e28137026c171425984b20b8a242cb8705c5120e5d682e288db2ffc1714451957e0b8a1f3c8bb05c50f8e57482e2875b2bc4171439b93620b8a1ccc9c705c50e564e582e28723256c171421384260b8a106c20d05c5082610482e2842b0854171436f872a0b8a1a5c5b105c50d0e32482e285b7191417142b98afa0b8a107c20f05c50a2e35882e284f71adc17142638bda0b8a10ec5ef05c5086e35c82e2840317ac17141bb8b3e086a0d0c59f0c99064e2cf821c831f170417141738b760b8a095c5b905c5025e2de82e2812b16dc171408f8b3e192a03dc59f0ca1012e2bd82e2808f15d417140458b3e0e6a021c59f0be901062cf85f2806f167c1cc40118b3e17da007c59f0d79001e01b8173055e012c0088007001e0b3402083110f2101060688097012a023c020804301c203644968799097e24da01bc1730022001c00780450f3a00dc5488790806f09ec02581a70022003c00380450f3a219c0b981bb00821ec43de803700862e3c37b8799027e0c046a987a0808b0044003800f10ce05cc0228a5300f50116003800f002204ac22381730376012c2a18047008a1ec43de84bf097a12c466687b70f8e04045ee898d06321e1c38486a10d8e23d43e986e1038e346c14486b10c221f3c61986990aea33c203dc04b000e003c008886702561e442858173011e0d0c3e3818f199a04044c68787034e1c242868b7519ee0c5403d418f8082010c0d0412b82e60abc0258041008628043cc82cd097e048e068893680b707e4671404b83760044007800700b61e74025801909e605cc58182af0f621ef401b86f71562167458d86e70596351c36183ef038e1de44f58123191e1e82094c227014608a2091c045008224ba02dc1730d4606ec157818f009612d43e384c10f6e111c0908011000e003c00c82d5012a011402087b10f7a00dc16682cb01a2008c02d8791033e20e418087a114be124c53a81c90fa61f3c4da8575018602fc1708475044214743c386b1184218d451a405b82e60abc16682cb0046071c0c7804b096a1f1c26087b70022001c0078019008a13ec5e485b50dce1b8c335805b0ef2048c0e481b3039e1e8467e87cf06020a944e387d2824705cc15782cb059a008c5e485b509f61b8c36187b10f7a00dc65e88f080b71ec43de8037198d012e0b982af0022001c0078ccd00961e745c781728097016c02587c703760044666818f000e003c00c87b10f7a00dc21d84b30f6e0b3406c87910252048c36e8640825306ec0238011000e010c007854b1486145c3c386b3090d048e02380431742145c24386b70d660b8c5d987d6814b015455d405b8022333402d812304c5016e0088ccd02e6016c09488f280b706ec0088007001e006466681730d460b7c170827d031a064c09680db01a62f8c573404b82e6294c0088007001e05cc35181bb003233340c7846b09920f8c263810100b611d4025812f0a8e064c28f817302021a8c052898b08a20b82052c17313162822025c01102e633345ee8011000e003c00c81730d4606ec6668101031e11ac26484c700b611d428c851f0a2e23ac14583e30f0e111c1ce87b1006e) (ReplayFast.packedGroup 6 0x10b444a487f968e179a439c8b7118121ae20283ff0c3a176432c4861835a050a41ec43b1665179e1e483c70786022c0448083009e182c44e84bd10c22d0c2f285d910462cfc2f3839b09c607a4523883c90c3013c44e860b07920f1c1e1808b0112020c308861d167e20ae1008047130d02e62af80b90ab51ef620184011a411ee629886fc8d531aa450a46ed8d4a1bb22c3c61d0b0d1ab63568cca8f671a944a0476f8d4a1ef23adc6c7060d1a8624d86a08e1305ac58545d78d5621ca052c5d7014918fe354863e82730c0409c464989821d6a1fec6ab07f9179e131864880a7179c029467f867a2902191c3010645187e25d88608c0b06a43d945638d52248a003c2fd000d150e2608c74898b150c26245138a86144a288c5430a2113262a184c88857150c21544278a86109a29fc5430a7d14f62a1853c8033158c00c455d8aba00622afc55f0031156e2ad80188acb159400c41ab835600620d7c1af0031066e0cd8018833b067400c452d8a5a0062282c505003106b60d68018896312c400c44b98972006225bc4b70031130e26180188aab155400c4423884600622acc5590031109621280188aa3154400c45338a66006229ac535003114be29780188a6314c400c45098a12006220fc41f0031142e2858018897f12fc00c45b18e1200620d3c1a7003112f625e80188247005c00a800d0edd025e13d836f012d013e09180190c3e1fa40d687b9115a013c4118605107e16c230fc7b9115a12940918019080600b406e861f057a23ec33f88c08f731ee42f1804f1046182c5a1861d11720b3c2d8c62510790b3e34c81e90c81048e254840107fe048c1b389668247013c411860b024622b416788b904c61a642d887b98c2218162f18b42859f10141ff85df0c09048e2548896809f0e7420083ff005a17a444587e9116a0e9c1d18049009e0d9c09188ad06d6337445c82cf112e0062167c02d057a230416788f50cff34bc43542cf8a6212e4305802d038e089411182cf0d7203e40898a2310a90b3e023840507fe19fc2cd86110cb9048e016836710fe0f0c3dc84030802111c45b88c11176006425f88a908e611e433a843701f2048c0ea81c91055048e09182ce91771004201802d117622c42398675085a0ffc2a484e309f6201c07784670d3223f445c48bb88060ffc25a854909c613ec23080ef100d22de01682bc916b00b41ff840111161fa42f4839d091212a424c84a5003222b445482bd118122a601688b1087614c435c80f90226215415782e1164a0884165488b8bd212bc5a5482b97160dca305c40308020ffc016882b0ce619c42b4860b0032222c44e85d310e612a445883a306ce12a445c840307fe152427184f3115a1a6421d89fe9117222c456860b00322296250889789e62d1a445c88b118220ac2b488b90ace101420083ff005a1a641bd85cd0b5e197c32c861118da166c41181c7053207e441e885503da07943b788f5087e225661e886a8c17173441585710ce61014200802d0c161fa42d78895112e20f418a8b37100d225e43f808b0f7224141658c6903b225c244ac5cd0802182c3f4888b118220ac2b488b90ae219cc43f83c30f720ffc4798a9301a203641e888ad100e1d7c4fc8a1f1582227447283a2911b23cc165802303bd182e2e68405080200b43058855111a0c0444a488d8c1621540d6888b11821c244158569117219cc44680990a6a0ce43818353050e18e4369870112fa22c444b89a907fe2b0c63783670be2227424c8a2e912f17342028401005a225641181f90b5d22364158673112a0d4c39f86dd111a208a44ac89501f2349a44ac88b118220ac339889506321ac44e4882313fa2fa244ac3530e7e1b744118a5d1079182e0d6888b11821c24415867305fa2b4c305882312c21b74446c9051079182e19a86b50e12182c29a873e911720ac3358403080a1bbe01686ee905700b42e6882a90e712641fe482b880210142d447f586f6130433e47c98cf22f3236fc4e314f9124630e84910dbd06d630e81d5146d00660da882b116a22343e487f5003121765648c8f01c62d7a407c2b111a500665ac801882731d3c1058139129106d642e880f111621cc363821f0032099c45a888d0dc2187431186150dc62f244f587450d8e23d447d80df02c606d40ef488b861e006242ec315003121160e388f4836b06d469a47f18436310a2c3c5d90dc219ac2c285870dce32f443e802709fe2e4a1a8c2b716d10c8e0d48c228033211400c889483030874037857480331fc444b885d108a00640c0810b11160c8c45288d70bea0d442f948a5841e0bfc35a8c431a0e21ca1a8c06f072d060600c889710ba1fc40c088448647044c0c0cd1f10560cd42dc40198fe2225c42e88450032044c45a888d0f920bf44ba887318e2255c47d88f517c223b406084d103b207346484019912e21743f888a5108a0064312889710ba0cd43f882fd0d6a1b8447686bf10e6253c38082bf06462dec0c040198c4a347c415833505fa1ad44ec86e711da21cc15f8311116630bc1a8880f003213fc46384c100b922963f8889710ba211445282fd0c4a22dc46786e111da19ac43988a919f922de5778ab6915f173c1c68c54915307cc15f83229073146c48247f18fe2211445a888d0f921894675887d11da20e244fc301033e0d4a3adc37b0d32)) (q (ReplayFast.packedGroup 6 0x2e437e817d0c8e02721e2c6990dce101427184fb11ee12fc0d88463121e32641b143b18572082404b432783e6170c31a85a304f621b2192c4c315350b5e35182d7132e189418787fa85af0abc3cd88010ffe0c7c47a88fb11da263c13488e284f31a8c24a851d055e2c4c16b8121073e111c6308c2713860c9c19282d5138a0ec427b84e705960b344cb80230bfa14cc39a80e5018609e21d8c0a9032a152a1cfc9c3063e309c1d8848b073d0ec661386a30a3a318416a82af138a2c4c4e1831f082213cc1cfc80b062221ba16bc2d5055e1a8c24a89c51626270c193851d18c2309c1e2839f0fda04041d882d708ea104421a84f7176d0e7e28e84f3073e122a1e2c3c51386309c18f87e106221f621e2ca530d46125428e8c610c6a309c16a82af138a2c4c4e1846b02020b5c641847508f20e74208838d03e610b41c584c909c6118c4b98679031d0b5e28e8101076211e428e82d7064a0c9c2a983c50b42169c1f7439f892a3364539839f0a9110464e18325064e147424a86a3152e152c05485490bfa06542088101194a182a26ec2a30e9d122e36089c3064a0c9c28e84950d4610bc27982d70916220424a8cd90152154a239c4c1110d02a6054854a88df011c2ca42d78cea0b5c23a43ef87de0b821e2c51d0ce20f1423943ef88de1baa1e2c66b0b4a2d821cac06f09820522054c0a90a910e4e2f38af4845b179c3c041f78c2218742cd881083eb0d9c1b588cd097e142c5e740fb946e18641658bf11736013a057c2fb041e1fc2028c8631156179444c839300a207e405285cb19061d640fb40518bca048448a8393055e22ac02a889900a204045ec812d1906034c06e8719015e0a7411640518bca048448a83931156015444c87d500a207d446f80fd01f608b444b8caa8727074c06d894a80a3179409089151156015444c87d503ea014426e8229045607de0e4829707fd07d602a812d025e16fc64180d302d607d438c83d1015223ba057c2af00aa22643ea810117b204b40978c8301b6034c0fb81f511ee1c6c38c878d0ebe0a7405483a906e60f141f786430cb9014608088d501f6179444c87d500a20a743ac8b3b03e607e438d83950eca22ac1c98419111502b605780ad0775075e0eb8b0490db011c095475980a22f4a2c2c7d50c3a0c840e781dd0bb21b84337866b0d861b1416685850dce21b406a83ed0e5e1d6246dc06f115523662f8895491af1b0c37085ff8bfe17f44614813871a26b44da42838d761adc535871c83270a0c0c945c9871a15a41b585a916f21722013c8cb10250096013802505a5234e63e8cd2919f03b4073878691970b041618786918f18ec5ca8b3514ca16ba2f9c72b0ced02de05b810b0be5230e2e98b8c80c30a1c030873e9183189432d47b38c4a179414c8a4e829f126428e87b2829b05340a7874086830d0429a8700917f14c423e48bd91da21ba26cc27b06de136245dc19d035e027245cc6b30a621c0245bc02d17de160c15a867701860b3245ac02d08a22b2405d8573879e1d042b98cfa9163127446242dd81220b72456c11305fa06b40a3866500d61adc4f148a9887a141444348a58a121414639489d8d8e21e244bc29d0e3122563ae845082f734dc487817a809f013c676480f809e203a2c3c04f0b0d21fe0278d50882f013c20b487d809e2ce2439c04f14cd21ae02789b68ca3013c3284667809e199a249c04f092521560278cda9047013c6844807809e345a3f4c04f13ed1ef60278d0c8f63013c68e4769809e32fa3a0c04f11e11ab602786ac86db013c1b6456b809e15aa0cac04f03290a7e027829e8e5f013c612472d809e3022394c04f178d1c6602788f88e2f013c5a9470f809e26ea18dc04f0635182e02789208a07013c28143cf809e0f3a2fcc04f0e1d179e02787168af7013c3b44533809e2892295c04f0e5d1466027872c89bf013c394408d809e023226ec04f120d114602789ea8887013c38c4441809e1d02202c04f10f9100e0278a808803013c50c43ff809e28420ddc1bd037507be004801303dd0f262fa820f13de0e5a1e3c5e310410f0e35b8c8c877f1a0c347881286f3202c54987d885570264155437782c203d215ec8fb10d10a3e00b85f8824710941dc409b89ba137c34b408b8c7a0a5432f40898a56013c3bf877d0ec61da41c78cb0810713cc5ef4019884a06bc00c404f8c16013c2bd40618a6a1c0a027c061009e2272030c061104608041e483c70786022c0448083077e335c13d836f072a026c10488550bce12dc14788c1075a14c423e844108860d8c1bc8122851f1a8c15e406190e60f24041808b01120f0c1e3828f0fd20efc66b836f04f6018445684a7040210141ff83ad0bca225c32c84b70a62184423e876b08820ddc09143bf80c21ef4456428f80c222b42018401051e3484458428f80c222b4100836f072a011c228828f0a32229425d8533013a0b2421283be8bcf018445288ac8a3312ec1b78061115a100c1ff85190222027416483bf084a13cc250854880c300b4030857b90d622e2030c403080a018463088c080c3013c44e837b0c160e6c10080470bce0f241e383c30116022404187b1092a12b466b87e9012e11442bd806115411ec6027889d0c160e6c0e3837b008e1a642f38403080221fc27184fb1266201c4588c350fd21ec423988f510aa) (ReplayFast.packedGroup 6 0x1dc057820b02321d3c10381f3004e0bfc1ce81c5028e30b4034823b0d6e0a0c34d87950d0a19e4074838500f1071603b80af0416046406882070216044c3ca816501e2203446284a5141504663a782ff0646097c0a140af804e0bfc1a489cd048a018c03486b70d360bbc342810b021e02740578795040a0714438825507b2210a057c2d50126009c17f89cd0692091c2e1824500de018c03488b30d6e1a6c34282ef01f2042c087809d04e204640578777040a0714434825507b220ea057c09305fe02ba138c2710232087c46a889911561e1c1c68499036208140e2887904aa1b1c4258b550dc611e40ff88ed099a1d243b44429892a1474353441791aa2c4443843f79a52215a1a7c53b19010d1e078814f806e303c0a7407987ee235203bc13b004e0bfc1a7834713c601e403784c1098635141da85f1048a081c14288b312fe1c140858077086a10a451988d080ef0c4418a8077082e28cc3ce4429885210d64648a71101510a627a8a3310210fe646684f510290fde61f88d0878314745374079804e0bfc1a389e301261a7c2448079088e13142d882e51156228c2e686c10dc6231c27f8857132e0c5461542e585fe278c049869f05ca265c52184ff0782189462e43c181260bfc3b742e59636235444c848d071a0f6c5dc857b14a21df4673407985fe0d3c049807905ca04f4020824c829f03a40a7436b914e30fc45542e5868e009c17f81f50125053e3ca8777029e1e1a03cc347069e009c04982ff00f2093409e81f480f3009c17f8347012607d4172802705fe0d1c4f1834f02761224049810b021e04f409b824512a207cc10582ed06d6228426288c50b6222bc03c88cc86d712fc34c82f508ba166c17b868b0aee0a140d0870685ef135c29e42f58d32152c3a842e5804e0bfc1a389e3069e024c308858f0b1a07d4087813d048a07cc10582ed0c720b9425f828505ea1afc37042f58d2e1c1c21e853c85cb228446288af0dc107d64f1848912fe0bbc14281f3097e233445088c50d8201e63768abc804f0bfc349868105860afc16081f5004e0914126813905d20b941a98147027e0b4403c859b0c220bd437086c717fa21ba17ac611091205342d880d1132e282c467881480f3024c17382bf058201e414242e78986010203cc0930b620104260814d10de01e4514880a829b034460f402783ea0b0415f82c30d1e1a24340869301260bfc39f82f703320ccc087823717f604fc01382d10b320532168c0330e15053615282e7029a03c416842e781da0b463bc8c5f0f11053607b803305461cfc1528293029a232416880830b610b462e682d0829b317c2e28841029a0b461fc87010dfe011429a863515b613120a6ca330b61009e39f819903ea0bfc087813f01a22fec34482f7046e0a9434086930126009c00d80f101da00cc2cc82d10d4a0532168c9a111bd053634482f703e60a9414982e71192204415f8875108e1b343e68891012618ec15682d1039a0bd445385cf0cb6189c30b8269029a34d217ac007098613d446842e795ae024a013c68905ee08dc0f982a905820b0c340869301261c2c0138599005a18ec61d878883eb1a240fa823505ed07d617f80690d6e04e41a982c30582018c15f886707a60f741ef870b0d021a4c0fa87870b621b1c4dc8a2714b61e442cd83150c6507d6161806f0582018c3bb80930b9e01a435b80370d2a1a2417f81810f2a044c177848703e6145c53741818b9e00b4057c38d0932231a049c2ff0302086c10785eb012609141cc813900c601a41f386b70d261a0434a82c3058216e43c483df0eee0f741e980f9021e044c09a813d094610a404e83f7093219143ce80270a820dac217844d0e7a10d2049c5eb05fe024c03482410b760f9a049c1f50f6e0cd404981e1015d02de4bc8874815f02dc0578417180a22744dc420392f221e20a0c6f113aa1b346004093841e0bfc0fa89cd0f6e0cd4016821b05ea042c18c81410352024c2ba85c3016e071c2f580af0302080c018802f03ce017c0a4840f05ce18d432783d7084e12fc32c83c111be25ec43a43c1805a0f0431086f10d9a20d21e0c8ab119a279442542e7841e086c2a385670aea170c05b80af1012105a101c3df06ca193c2a341f5828206a404882ff0d2a0b0c16081f5022616e409f83350062080c1ee83c083eb0b041618693028206a4049820f04360bfc2a381f5066a0b9c327813f00620f7a0fac21b0d26083c2a382c305821e4c0a081a9012602dc2f5818105fe16e44de8d390e0a07d40a4803107be0f4c32784270b6107d609b8559098a109c1fa881e828315d42e180b7038e02bc10d818107ce1adc34986810d2a0b0c16085b90f26043c089809d0c8a05040e383f303ce0a1418b841703ea20ec1ec886883eb30140fa8bf0882f21d41ec884687e71e246028786828316e408980f90aea170c05b85eb03020bfc1a9889f035a04cc09d8465005a16240a08af91029050624f81410f82202c45084171189050639e880d1146114c468411f85fe091409c80690fa102d623083f30a2a0e1c04880b50d3205240a0890f1a6e0bf408f40fb8dc6177c27b86e10c3203ec45b87288b4312c421d86b3117d154e2f888768a971a640f5838318a1066e0d5819b0139122e21f8362886b138c2ae441191a61fa21f7c425013905f635985310abe))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6013822f03e60bfc4bf809313c60d4c46280ed048a07d201ac05d00fa24fc3a7802701260bfc0f58031005e01e408c810f02261cfc04e824b00be0bac4de8559006a131203ec14f127e1d3c013809305fe1f4c078807d0f26047c0f58031005e079c03c818101f2043c39f809d0496017c0f982eb05da08d421383d507ae0fd429e81a10e0e19ec60a4235846a097c4684235838a06f641d88a712b222aa0a7c02705fe06f411d896c829b0ccc3e3411f823e12fc03e80f101261f4c01383df0f2a053c154822f050e0efc1a4894f0299053e049807d023e12fc49f8027038e0bfc12581f3046a0244087807901a2053c4c188b2846b03c404987d30f2a0f741ef877705fe14f40e280f900f2053c19a86b512fe068467a411f80fa03c404987d3127e1d3c17f809f17f603e439f896d04961ddc3ca81f3038901f604987d3008a03c449f874f05fe13043b38bfb0d7a1cfc4b6405d8126009c17f85c30466047c00385f1008a00d411a84c1182201f41dc840f013e03e402e8237047e09c43ca84290f0d09c601381c7012607841388319065a0a0c1a286211096050634f863b02810d1646f8b1110e90a0e56e898511bd09c614289bc847f1adc21583d307ea28844ec405d8126001c02284c107720bfc60881ad084a107c35b805d0aaa28844ec82f107be0f743408a62813f0bfc04f423785fe0cd435a89d905e20f7c1ee83d306c61a04531846501de144a03ec2ff182213042f88007004e08cc11f83670f261c2c1d78375037e078411b807d066a335203ec2ff1822001c0498027038e01f40d4874f077e1adc4a482910c6a023c1f0817f1276237c46888750d9a2d8203ec4c105fe0e54077807d0c0a1adc142805c84bf317c421423781260bfc0d6818117f6117407785650aba01f42d885410c0a0f8435b809d011e0a4211ac11f0be2232401381c71882024a01ac045006a00c40f382350982150c0c0832307720fd421542359192317c420411f804e08cc049811f046e08d4013809304be1e7211bc09305fe0b0c08582ef12fe0c6419688cd02732c44437411f8126009c11982ff01e208dc09c811f0f0e1ad40208c4303d2219c1ec8778827308dc0788093006e303c09c802704e2097c3ca42718126009c11982ff0932192a12fc1e3008108de0498027046b07ac0204181835a12fc0a44139804e2284078811f0eee07ac057411f804e078c05740f1821603a403c40af8082024a04fc9490fad01e617f89490e9e04fa019c02705fe08c403486b705dd009e17f811f03e6009c049869f027200cc4f1831900ef173413840338272024c34f809f015e060417f8235027e03440a38489023e081c0f9803300ee009c07885cd0c762314138831906a60bcc11b867900f21f0c2d540f181d203c43ca41398126027c057818105fe08d409f80d1028e01dc46a87d30972307c466409f846a0bfc01980af0126009c03b811f030204fc0a384890272091425f825f068a09342e183190d5607cc04f82711199027e17f80af030204e412282350066024c0138077023e04fc0a38489097e097c1a2824d0b861adc04f832d06321aac068820703e609c445588cf10f220541c6842f0d5607141fe8cb10b5e135422781770c7a2d3a138c63b157a19ac2d5425f83e60d4c179823704be09c4453876f11bd09c6503836a84bf19e4342834e846b047c057803305fe01a411a87d0848b01bc26181468303047c10580330301047e01982ff023e08ee39f83450f8d060608782eb137a02720a6ca450f0d04e605780770066024c17f814d023e0d4c0f982070d6e0bac0348be90272051a0a6c0af00ee024c17f873f068a043c4a282ef03e608d45fd813f027303b4260834681db17341e088cf07f102be26e813880bb0bfc02e835280ef00cc01388b3066a26f202ecbfb0e7d00ce049802700ee02bc105874f01da011408c8207030200cc02e88d481db0bfc089882f0505017606882ff12fe16c437c810b0f2a307c07888c48067060403b80af04160464068874f040e009c11d8245021600cc3bb88ab01e216c460f88a0806701dc057820b0232009c3a781810476091409a82ff021e0274176810b012611ac022820706fe00cc2d8849501da0174077878914e21e42076c0d101da1e24274879c81db03b40a68434806711ac02280330f0d091617f897f11b6051a11dc18101261a7c03b80af041604643a7820703e6009c17f839d0ba612640e280f912fe051c616806904761e1c35b869b01d2233464085c911bd071624c838d0ba61a7c5aa418181261a7c03b80af041604640f982ff038a060407c810f026a1cfc12685c3048a0e3424c8b54848b02bc105818100ee0464176810b038a081c0f9809304be03c4122425f88d601143bb837f188e1e22122c077015e082c08c8181026a0bfc087873f049a170c3a7809d0216024c0e2846b008a1ba410381f3048a2284019879c848b042c07c869f01a2123c5aa89930e7a2b7c28b84e30aba10943bb80ed07ed0606374809300ee02bc10581190e9e081c0f9802705fe051c616806f00d208ec35b869b03021ddc0748c8106d5060617f81c50302024a0e2c6e9038a01dc057820b02321d3c103802701260bfc102814717f6042c089809d008a228c3ca803380660ee41428424840b0bfc03780690506228a0e2c6e90126) (q (ReplayFast.packedGroup 6 0xac417d89d9000e1f7410f802d106e1e8c2fb82f10b9a1b840f982cd0c22187406880db01a6211c47a8957038e1c3427181b705ea154c2d68aad1076047e1c6884281e31ad419a82fb13b2001c3ee831112ea1fec60685b11172032c33f40618082210441b87a3102e018441a83110ff603b665e811880c3205c35a883700c20f8436986c71a0e1b8442386110aee1a6409c88f506f60e0c0e3870b0b2a224c008842d08ae21cc2d8406195fa10f426582b10d6a00b441b87a30d8e06d416686e1108e034431186150d3204e422888f517820e0c647845b0e16030c57b87ea808321041ea83d701da1b5c41a813b01da1b5c41a868f07ae0cd417d80f118ae17dc2d88061008103b642080ed027a20d408f800706221f7460687fa823f04f441a83e5106e1e8c08f414186221fea09ec84101da0f5c1ea80f1027723d450b8cb9027103c642083e50d6a0cd441b87a3043e001c17d87dd13b228043fd850f0d8e1b8c47a88fb11da31a45dc89b909ce071c01180d10c22110422888470aa60bd40d981b7087220ec67e83c881db0f941eb83d501da211c65c80f1106a04e636386990dc204de30880b681e31ad419a85b10e0214d441b87a301e2047e40b83110ff604665e4866317721142078c6b5066a0bec19d873f008103b641b87a30c3a23b441a83110ff61cb420285b517dd039e50087dc816f23d447d8957038e03442718c50815f12c45cc40ad8b5216b413f81fe813f1a6421d86bb09621a5c2bc8760804b0b2c5f889c105660ad401289e0813703443644093843a0ec2047c57911b1020e24784a50fba210c456883a80fb0dbc1c88913030614fa03cc1f9190501de24d838d194211dc1fe857b01fe2f6a02fc6af16aa28ec2d681030801017625f8860808316c445d8352806b0bec19986b70e7e28fa019c09b09c100be67e8a070ae21c32013c2b30dee1c32003c093004e001c037802f03c62c8c17f8093000e01bc01980f9022604d4013823d00d21adc01781c103c2078c118814d013a315c12087e50d0e04f433c8a77006a06fc1488635038e01041028b0d11a101062478b95071a06f201ac8c9119a2564420402f804e001c11e82ff006601a435b8135027a044c08580f90462053404e802b00de024c34f87930f2a0f7c3bb85d3071a12645ca863514a20a443ce826b04ca1f246214007804e024c17f805d029a00bc00381130d7627344f7803700f2027c17789530d2a121c01884b9066a0f7429f402f806a009c017809f021601dc250805f0082034401887130f29010602f803500ee00bc04f810b05fe009c0a4819f008207ac3ca84f50f21010601782ff0292061c013809f0216017c3c9803500ee1284049804500ba053439f824b00820ee4207896a80bf01dc0178093008a017417f814d0e7e00d42238027001606fc0e081e300fa017c08c83230662315c148808f07ae0e2421583b880bf017417f814d0e7e092c01381e303c200d403b802f013e042c2e184470126071c0998a6900be0c4418c8335068a05044d0407d804e078c02e82ff029a1cfc057824a80ef00bc03b803500ba0bfc0a6873f0496009c0d68149013e042c2238a690622078c06885c30126071c05b8569101101de013802f05fe06b40a48031013e042c049804500ba053439f8035038e1e4c3ca80770f122c343bb83b9084a1adc1a985b107e501de01a848f004e00c408580f900ba0bfc0a6873f0496024c34f85f114aa1dda017c05d05fe053439f824b0126009c03b802f021601e417780e7065a01f4261804103d20c5a03ec05d05fe01dc017810b029a252404e800902761cfc1258035088e009c26285f1076a07c4136870480ef009c0f181e10276017417f814d0e7e092c04980410986017c18c8335065a0d1420b899f1341017e4ec83530d6a0a12017c13b00ba0bfc0a6873f049600d4049802700be07ac0f3802f0d6e0b9c1a982850d6a310c041402f83d600bc1da804080bf1e5409d848900ba0bfc0a6873f049600d4049869f00be03e409b8a51071a1ddc2f8832514661e2202fc09305fe0bbc18c8335065a1e1c588886680bb017c013820b00ba024c0898045040e042c3c980f9046607cc1de811900621e540e2877680bf009c11782ff04161d3c02e82eb06a6044c087809d040e042c17682e9006a01dc03e85b100bd01f6013822f040e082c04e874f00be009c117820b0e9e081c049807d0a7a056c0a9830f111e2dec565407d87c21b541ee81a10e0e079c4928cf9062d01de17f8035088e009c117805d02260bac103810b0f26082c087809d0126011409b874f06a60bb417482330622017c2d884c5077602b4210807707c21b540d0870709b60bdc0b3407782be14440b3405f89120bfc1a98027050a130c2ac82e50eee00be017805e80bb01e4068805d063207cc0498077065a0cd401381c7040501de34f807680bb01e417f807d12fe017203ec0270062034410381c705860afc4bc886680bb01e4105874f05fe051c244803500ba0bfc4f1820703e6111c049807d01e203b440640f181a22eec0b2407d804e0bfc105874f0062081c12282e50eee039c402405d85fe009c105874f045e0d4c0a38489006a0a1412282e5159e22aa01ac2ff00ba24fc3a7814f00fa00d43ce82c3021601e40a3897f023e03c4177411f919a024c18c832d0271) (ReplayFast.packedGroup 6 0x20ca007c02b1066007c3ee8133197201d442586c1029610f41c083670d320e74319812f001e18ec58e87bb0a2e20d44cc8155122e1fec35c84ab096104be0158833099609ec4218101132e1854311812f102e32a4320412f8bc600ac41986a300aa18fc09783a90e1210645a0414b8266007c3ee8367070610f403a884b02961a643608177106a32dc34b80470af2055c58f899882ef00ac419801f0fba04cc15b831f0b1626343dd856302ee03e428b88430902121c19381870961052e156868f0dea20d40158833063e05dc42186cd0d4620dc16f858b0de21bcc07c832704fe145c270848702960e2c1858991074a06e402683fe82ef00ac504883280eb00ac4198a5307061a6449c807502ee0a2c2d8816482ef00ac419801f0fba1a6449c84b110861b5421e852f09c205ec0ab8835056e05da0bdc699003e1f742bc87eb055a05de01588331412024618c85b10e0101d636a83670056007c099839d09921acc29b838b0bc631e2024c6811709007e0c1801f108e18744dc86e70cd61b1c2ed883506ce118425f84fb0281007e01588330266178c5dc81830336210c0908447106e160434c81bf06ce0e0c0248cb9087a24e425f8279082a212c1d183a9071a011c14587eb0d9620d43638a290e521ccc50988f310e6007c21b80e4809306fc34c8183073a066c1cb8843026600ac4198177009201d423184bf04f2212c1d683e30512098c10c407587061a640c1802b10660e5c421843f08aa06f43bc864100ea09e442583e303860a2203ac02b038205ec03a8091035610220e0c34d035a02d42b240498266066c421839d072e06fc0bb857706ce1a6401585e303060e3463d83a5097e01240bd81bd0b2a0c04008417786ce00ac41986a30bc62ee441b87a30c2216444cb86e70dc2212c335866d0d8a0eb4474838d07fa0e8c4c8847702ee0fa430541bf8d3204cc2f18bb90306066c42188370f46118423384bf0d2210b420a81bd0b3618443738a4f0cb213dc13b887d07fa2eac5f68bc4837b00ac654883283770354220419b83361a640c18d36833712d4423818308c20d9c2ed866b1371061e1c58c788267061c0998bf91095061e24c884308761224099884b0d82060c23186991661060e0158a53106504ce0c188410932210c25787dd095212241ce85310d66244c01b85b10a6204cc1a182db0336157c284850515f904ce21d86b30a62120454586fd0da62bf42848b730266157a0c1c4a50105057e01180d1108205940c18aeb036606dc45c815e83070344420802b10661a8c41b87a302ca2bac45c88430d42204a0b2c02b106612c425f88430d421f720afccfd1085054e0158833055e20dc3d1814d8d5223d206bc6110c1d020e04180dd01ae038c0158833055e1a8c41b87a3029a205c0a782cb038e1b8c2ce86e7163619ac36183db06ce184430e874108a2211c0d9875d0e6e165c1b8810719fa098a0a7c4eb09fa020c22480e10ff6035c071802b10660abc35188370f460b2c5dc8741036e19dc3638a82829b020c07087fb106e1e8c4078a82827b1b0c09dc6c508a1045e00e80230451039e15d8ca28157196c0558658819717c4037824515560922041c02b11e620ca02dc6a300b501062f48b28805701040158489094e1284041404180561bdc02082cd056220d41888acd0ff5010601588370f46038406e87fb0fba0c440038835102e1b1c37088f5039221aa015c0410056212c196883506320ac401688370f4623d447188fa806b083c10e803480fb10ec259807c80c332bc47a402b8082212c0158c05108d00ae020884b005a1b0442082d5106e1e8c34c813b00c200ac343821b0d76312c31d8b1d108605e45b085230196039c31186150a6615ec3aa87730652020413e82750b5e0e3462940e7958e196c32c8275015702ac14f40cb908220dc158895711da2ee45e083f10a0612fc07340618d320ab434a82c305820afc3bc88350706255c27189fe805704ec34c802d10960184015863b019607cc64d85af0b56159c34b843f087a10ec421838d10760dec63680b71106151441a859f0375032e31d813b0d32018416a88370f460bc417c82fb05fa205c06586110c4604643fd814d0876045c0788779070604f20a6c7dd01f21a64421849d15aa20ec1bd813d816e2a0a065c6c1005a23b4563402b8d32160442588370f46011c34b87ad085a10fc421802b05f60bf440b87dd093a04f417c80f90196047430180990c9e18342fd830d106a346447a88fb036e0f44395413d887e011c0f9821519361de41c188830ed6071c100822900aa20ea015c699008e1eb44218697087e10b401682f105e617dc0f9821501f2205c3bc838313da326c441876b038e00c401582010452060441d80550fb904ee2f285cd102e086c10782fb02360bc2078c2c11909018635f868d0cf61a2c01688370f46018440b80f105622c84683898911ea255c4768bc11772211c1bd81c703a6072430886230b2a004445a84e709a212fc69a87dd18d22bfa078c7a3106e018440b88350db61b6457e83e502322a0c3fd40618d061a3c016800705f604ec3ee85f705e220d42e6863b03e60c443fd80d9128616aa020c841066a1ad4020806101e21a3c09d8c8881e31ad419a80f1106a0ac417d89d90d8e04ec161877913720b34371884701a2138c64a413b8d8e))) (q (ReplayFast.packedGroup 6 0x16e1bd8699059623cc0e380d111061f24428862f039501660528079024207e42ea86a301fa016c2d789090ce600fc0ba810302ee201c39c8059071a041c05f817080b303f40fc85d50d4624240ba82070b5e00fc03c8121014a05dc14b808d0e3e089402c8117129505de103865b0cbe188c1d0841d0eea05da103c29d081505c61d0865f044a252a081c0790baa07e409080fd0d4616bc4848175007e016c339822b100e1ce40b886a30baa07e42d7803f04560a5c07e890902ea0a74221822917ea040c64742058d321a445c887f48407249c0074171820e02fc16640fd8baa2f92073c96f0a99029602d856f0cd619cc0fc85d5121200ec3518bf511e60b2c0738c8f0e5101e603c80fd03f21754351890917ea00ec05240fd83f217540808908814b175403c81f90eb21a8c0b88c9d1212172c05280fd052e323c22141718baa07e43ac86a3193a2fd402d85af121215c401f8203071e03f414b81708407172c5958b7c80f31e5c3f180ed0f2e1f8c15781f90baa01e416680bf00b6045c5dc866b0ae226d437184fd10a907f608b81f581ce26d20f8c7bd1655046e4e987e0806b00d408d41e988461592015c29b0055079e25e888683cb198413b865883c317c40f48d4480430e9c01083a283af079400741cb93b6103434a843f087a0fec27641c5802e003400a836082db16c436a852f02d9070e15c8364838307e42ee81d70eb218740e583ff052e18f432d41bf83d2003a08dc11b0bed06f62f18a4e8373147c4fd41b1871a1264351866b0cda29fc67e41ab89ee2d220c8c3c9041e125a0bec30f001d05c63b1844282db00643e7416788e61b7c4c341658a6606c438d415f8d8e26e4408415794021bea0a9c357112a0dca0a7c4b1122505061408ba28267208c3708ccf0cde076416540b1828602c40a241258536266a047c1e3011d047e462839f10b1031636682af005a2634183824f0de6148416580c509a6076438a40f185620f3412886cf1a6a0c140b8871481071aec078402b88321982007c02b1066003c4208a910ff6020c253814f0fb903ee25b853111720064358407d89b201f2048cba71441007e45d855f0aca14d41f7400f801e00ac41982af059a034416581c701221b9c308861d108e1a641bd839b0b36165c5b285f10966007a048c02b10662ee415782cd0596008c0e380d1001e0e7441b87a309c6024442389b90b0e061c0e786c50ff60fb43a0815701a61f72048c02b10660e6c20689330aa6007e2608843102e1f740808078801f050442580fb051600ac41982af0596071c00784e312ae1b8c37388350d7e184430e88470d32011c22c86971106131c1638166801f050442580fb051620ec0158833003e1f7404885b1001e1b4c2db82db06321bf45ee8531108502460158833107623cc00f87dd01a62ee406882af059603ec0a087a31796047c0488847039e1cbc0c340918d8e20d433686bf003e1f74425828b02661a6402380910f5a207c1c186ca823f00ac4198bb9055e0b2c0e380fb106e1e8c37089b90e5218444238c8f0d32190440b40fb907604cc0a0884b005620cc15788370f460b2c47980d11772047c2d88153003e1f74069812506ce1184264843b01f5054e41d81411096047c2d88415005620cc09985d3177220dc3d184e302ca1b8c37387bf0a92055c33586c50c4605b43fd88e90af6064426f411f805620cc41d81330ba62ee415782cb11e6008c0a0884b088e20dc3d1815f09c61b8c4ab86e70d7e1b1441a861d0c4614cc228832f0e4a1d741b981650242055c3fd8153023222e408f866882cb111c0158833107604cc27186e70c3a0abc16588f30046188c41b8bb90dc61b14228875d06e61e8c3ee80d9024a142c3fd415f805620cc41d8133177223cc15782cb0282212c41b87a3003e1f7406c80d30d42210c21d815f024a0d9c07dc9ff0d32211c07d81cf0d8a1cba092c6a30ba623cc06982af0596008c0c38a0f024a015467482e082bf00ac419801f0fba1a844218133088e003c0b2815f0da605f20a9c02b106623cc06a80df055e0b2c41b87a3082a1efc2a481910316145c0a986b31086124c01781b303fa0db438641538e021bf418c8635156629e432f81fd053d01f613d807c828300ac41982af0356211c4cb88f30c220b2c0a98a43038e20d427181b906f620ec00f87dd01b205020dcc699109227fa0d5c02b10660abc35188370f46066e36089970c3218a41658a43116e160c5f98450830f18742ec8bc30dc1060e21d84b108c505ee25e88a882ef2b1462c416787061de20a7ca8502ae053c42041578f46111c077815702ce0c0440b8a8509c6007c230883b06f6211c53d85e10049059e54781770876067c0778157028604340a4801f08c2059c69b883b075619e4326831109b505de0cf80ef02ae050c0a4802b15da2a3c0b3c0ef003e11840b3883b06fa0dd45064157898220ec547801e827f1f2c09f41558d8e03ea03ac47502f214a2007c01f0fba003c42385df0f46187468289b9138231a433586c5039e1cbc2ed400f80ea20d40078138829715e416286968123212c36b8303005620cc4218101073a0e5c42586a30f462f74641847708ea07cc1c6851702f2180c24280910c6a205c2018b88812300ac419809117b901d60a0801f00ea1f72097c0470c66166a03ac02b17ce) (q (ReplayFast.packedGroup 6 0x1ffc47d80d1030620342ff849910ae0902017c02f102a265c05f80c38c4a05f205fc7ff005a0084071880b0d321604400879b0d8e23ec47a88ed12ae0ac40688023038e18441f884e3073619040c188050ff2203424c8bb90392140c38b84cd0cee11d405f8aa8805f038c4058699005e1afc36b86d50da61b843ff8cb9026d00be01680210b6208ec071880b08da22ec017833508ae08dc380809d0a5e251c65c85090846159425e847b027217d43ff87f90137347c0be402f805a00842d8804701c6202c34c88010ffa0abc47982cb01a2071c1cd802f02fa1ffc4768957177218441f881f709c6084c28183810306132c1cb894707c605c4146402f8596071c2d8804701c6202c34c8905024e1fe419782630c8216dc2cc838102cd0086010817d0ffe1b1c488810301362014010858101c6202c3fc82130ba61ffc36380e310021e6c47d88f511da255c1588bcb00460fc400184010e1a19dc0d9802f0b56030c2fe85e68007008c47686c7000603040ef82290e8a1ca2081c09b100a00842c088010f36040c3ff88fb0d8e23d447682b11796348c01181ab0c2a10541e787410ae61d2c06089e904a634d2081c02102f9026e01080e310161a641bd807d80fa02dc11a407d8c2223b411a402181c6202c34c8021091212a424a8805101a0dec21d856080431894071880b0042203421d8be10d3223b44cb86e10dce1ffc40a86bf09c61acc499814b100a01f43ec88ed0ffe0cbc20a81bd0bc6079432c829b0c6a040c383818d135500865e5858101c6200404d88050c4a1b9c41184f70eba10542f181e50cb2008442b887c8137026c3fe80e3101620043cd8099142629743ec81c70f521fe204dcbcb10021e6c04d87d9049331a466882308137038c405800709821fe452581d101360b4a122c41509520ea2120cca10a060fa42ab423b843608ec3fe41e1828e078211fcc7d16360f6c5dc885d08a108ee14582d7102908de35a834081c720043cd841101c608d60be87fe81c7111c36382b106f22ac40d6823511f6038c47a86c710021e6c476808d10d607243fc42358606049a0dbc1b70ad61c32119c17d10d1080e0eb8202846304cc5f08ccf014a1ca2117c2d311f60744115c17d10f1041e083881d03f2213a114c6011a69030e061872680b715fc0b8860e801f016c00741e183c2003a097c267025d089e584800e844b099c155421d84ce0a3a0f7c26703dd084e167800e840f15f400741f584b2003a0f8cb97001d0286050800e83db2ddc00741dd84ce2dea0eac753001d072e63f800e83871dec00741c18dba003a0ddc257001d066612a800e83030a84007417784ba003a0b8c25b001d059e1338632829318bc0074147854a003a09ac631001d049e1338316822f09bc007411183da003a07ec2a7001d039e18a800e818b0c4c00740a78d661ee2052c62d199e04f2031c063030102862bf8aa681330abc1658bcb059a073406983d10ed204ca04bc31f0189024e43f808d907e003a044c301013206643a1407d896a10ec5cc890f0ee20d7a029c27f05022aca021c17919fd0096012884f0f4e12a442984a110b2125442d84ad0fbe010c40c805f10be014c60384fb0e5a342c51e86e71792073c0ee81ba80a7014c3fe405f8be21922021c043004a128442c849510b610ec2548853095a1f7c244899d10be08144ed87a102ce03440e38b168087128442c849510b610ec25488530912010c4998c1313b5010e10f8043004b128442c849510b610ec2548853095a1f7c244836f04f60e4430f811100be206404487a50386009409a82c90426025c0c783b3068601f423040898a86268c271885f03aa1242012c489095a1f7c24a885b09422164254885300be20643d380890b86080442f81d50049022624484ad0fbe125442d84a110b212a4429805f10320dbc1de836706f6217c2f081d517e1017e13d861f06de01bc10e80930ece1af2029c0ef09f1014615b805903f2175435182d513ae27244e2831d00a2041c0538121011a028408b80fd024e139427881f9020e0adc4e4831d05aa2714170858b13ae18dc07380a50c16153402f80530111049e18e80a11606153c32b841b044e323c18d40fd814e023409086a30baa03f208bc121022d03f60fc810701f9039e31b841280bf18dc0fc8107056e272418e82d5138a0b844eb80e7147607c402f40e78c6e169423886770a9a1b4420940a7811a1a8c2ea81f9020e014415b89c9063a0b544e289d700b2039c05081170d461b1c05387ed09e61d3455a41178d4617540fc8107094203f2053c44701f902860ca80a1014e08aa073c0510d4607e415b82e10202175408389c9063a0b544e2858b13ae016425685d50c6e1d6436384df0a3206ac2bd87811a66194c32a812701cd041e1ac835d0b59040e69984f713a1023651480518d460b540fc86c7164e0234081805081fb0adc16a89c501f9040e09082b705aa271407680fd91f623d40e981c903e9014604686a305aa1b1c59382b713920c740fc82e10b16275c02c85d501fa1fdc4668051102a2f245dc8759197a2d3a028c10111aa0b5428581c111be24cc02840fd85aa1b1c59381f9056e0b844e48319138a18d41ec800f01da16c43818531062a1f64080880c814b10c4219873b0a65023635182d50d8e2c9c15b89c5101d01e60a380c70291) (ReplayFast.packedGroup 6 0x324017877701e6161c00e40fb8e5a28f40e78c69183214043a040c981a204843b6802d0d32229c33d868111ca02e421d84ad0912145c298852d0006311436086f311f6301c18c8869018a05dc0648ae50619029e09088e50d7602e43b6843b095a122441e81830ee2117c3b082d10eee0074017852d188a029c44940b98eda048424484ad11ca007c001843b01ae1b0405c40d78d3214244d940b99372229a053c4af0db202465008868803f12bc25684890b62007c29880910eda168401b80a7017214142848c44817316c405c855f0d6222ec1a18702814f1b4c16d80a6812312b400f85310d6605442d884a7091203ec0b6867b0d1a1b4c23e809109c60714284895710dd02462ad841f14c6200a00fc121093a054443888e5025a12b4363801f02f6240200fc489093a12b42d8812d024223940aa801f066e054443880910f32280c23040918da604c45b186470b6e216c3428687110e234460b85c70ad206ec06b809082ab12740a88a9910e105460be8311003a036469d40fb8b6203ea09dc571134d04ce06880d9026e060a098c6b5067e2d8a096c4a7116103e6303817304f60e5a077c8591836216a072cd1f1031037668f882681a70f6440d40cb871a2d52058c10b0161029621d84b313b5027e1bd817b0405024e034807918ed01d627184fb08c2018e077801c80c3188c27b86e6804f2a44007c0e70039000e00187f7004e003c0af402780061fdc01382af1526237c03188cd0d32003c00187f7004e0abc44c87d5059623cc634802301a2036400e850b030623540808c83036601843864063919a1a6400780030fee009c157802d11321f5468f862510620b2c4798c69038e008c0e680d101b223dc00e877f0a16154c0c1891511aa2f7408086e10cda1b1403a400f804e0abc16680631062000c3fb802711321f5406880db01a60374466800f038e02645e58bb902fa21e4363895711da26e439481ab09c6184422088df036e084c0d9855308722f54455406380061fdc606807c801f284c0134003800620c444c87d5001e08fc466400f800620c40138a7511be2974157806311561304102800e80c7000c41885e9088e009c47980d1055e0b2c0e481d3038e29d446f8a5d024200b444c87d501da2ee400e89b503fa02f40f982210446018c5e58a4f048a188c0a940638d3212fc2858c9908c224e40248787014232e2001c13111aa04b446f8093119a1a6418080e5013e000c01382af005a0b2c47981c701a2032c0a1823911560e5c07c849900c60294216868708ee0e3424240a5804e0abc5e084630d8e2294130887880c7009c15782cb060204b446f80e5013e23cc068814301f2320c0d98093119a000c03180230d32087c09088990faa122c3c38bc1017a26d438680a5078904c609688df0126233434c830101ca027c0018027055e00b421d89a3059623cc5e081c701a21b1c0c18143047221e4452810d19bd024e04f8092825b1614084c01d0642076c0734093804e0abc44c87d50125039604f8003004e0abc44c87d5097e024c46640e38d320dec3c780e9087e2e0a04fc1ad000722643ea80030b0a007451988cd01de0c040cf8395115605542ef88790c5605f2001c027055e0b3416580231796087c09088991772027c27d84f7003a17e4188873110f20f6400184f301c9027e37389570c4a08aa013c02701c6218c41880070fee22643ea8c0d009b2f2c00e8c6901ce1894099402791321f540a887f702e222ac6348bb9004e237c190818713722fbc1b4813a804f05443fb8171122a31a407188990faa160402688cd08222a4c01389be809b013400e817101c620c443186990a16042402382630bea26bc1cb88cb0962027c0c18c8b01a22812084c699009a05443fb8171122a2ee445585e302120074285844718d200b444c87d501a2036c0c188d5071a090437186e712ae0294062887882130b3447d866f10f202ee06186e0809b038c0a887f7005a05c448a8bb918d222ac41888990faa03640b78bc9197a0b3451e82d3119a114433786750e6e02ec37081d9026201343088213031204b403b810882e3038c0a887f71062057c46f85f102e2007406c8a9d059a2334337837b0dc229b4169417181ce0f64188887882bf22642c283210f62076c115415181c620c40038862826f142c00e41038422066455740e381c601f600e8d1f01cd0186117821f005a22643ea8c6901ba036c4668d1f036a2ee40be88df10f20ac436388ed11ea01844ab862303921ca4228871b00fa133c2f940e391321f5407640bf834e007600e815f0ffe05f400e8c071021014e029865b04e609d455940b78d3a0ac40cd407d97721a6409c88f511da255c1bd81c70c46140c00884cb03da32e2017c4b115c1008647a89570ca231c40ec81cd0a06054438d401d805e00b401080e3101620043cd80b7102a01f41b3837b100a00dc2e985a1101a215c46b849904820e8c1d289570dce1b8c51e83eb003a1ffc4d6813d199e05f203ec0e310161a6403e802d004202dc40a85b1005e038c40586991002049c5f086d7065e22e440686250dc21b9c33784e3059a0b2c48280d1038e1fe423084670aa6122448f880510ae170c12040b781c6202c34c89970c2202fc05b80c30ffd02fe52184e3132e00bc016802101c6202c34c880106f620142e98c3702fa)))) (q (q (ReplayFast.packedGroup 6 0x4240b0405f80be029a058c10901610a461e480a684c7098c053428f8b7a029a146c5f5014d0a2e32080a6808f011c053428982122b02100c201014d0a1e1cd80a6850b103405342838732029a101c203014d07c60f880a683db07b4053407180e2029a13fcc99014d09e652480a684ef247c05342759346029a139ccb9014d09c649980a684df269405341c38386029a136c955014d09ae24180a684cf313c053425f974a029a12ec883014d09664d780a684af19f405341498292029a127c599014d078e0f180a683d707ac0534135826a029a122c381014d090e1c180a6847b164c053423b8b36029a11ac597014d08be1bd80a6845717c405342178d32029a108c2dd0381063e0508211031d067e689808282e7073c0c88256805f029c34c843d005d050e053821b006a0bec0b9410d814e038c0238263135e1a6411a80890d0e122c1cb820909090226053827b096a0c04031819f0112050c3a1873f021a083428640b9814e011c34c859b08de32e412785b3017107de0538263037e051c180824d04760d4a019c0a70d3206440a88505087a00ca0eec0a7008e1a642cc838103ed069605380470d32098c11789968013001c17e84b50bda044c00481a5042d06d600a835481eb03d443241a3803e119a02ec0e902160172095c0431741012e0cc804b037a04aa0cac319036e06d42df82c91891007600e81a282d7209c0038858800714f40ee800282d31f9c5f3885280a70abc029819502d605a416f4225836609120cdc8e90c15029e0538109821208940cd41af839e0d4c14981ae844b301c0be41af8e7e07540ed86351181024e0d784bf012506761ec884c8337341c5de40938602024a0cbc8ed1035058e1f381d50d1e08da0adc199031a06f40ef40b7839e06b417e81a706a6061c093822502ee0afc4b480b704ae042c0ad415783aa061208ec17704b102ee5e4814c816f061c0bb80b7033608f418640b9833206340cb40b782ee08aa053c25d0172090c60687f3016e090c05c817d014d02e608e86c10176090c05c815704b902e642f80b910be0474157824302fa21d418f895711e6058c3ad411d8486097412f809b85f6073c04d8193028e1cfc09381d502ee08da04dc1a7039e0bec0038187033a22ec105894905e2026c161823701920472132c19b05c5097e42f825f017302e412142618c4a199a12fc25d028e23cc0e7825d0486034406c80e10fe623241808929097e0d4c191823884bb090c44887cd01da20b205fc187039e02fc0d382fb06a61cfc0ea81e503b61a3c0c682870bed0086476862d0c360082121c00f0106090a12dc05702d909660d581e482af001c0ab87f284af054411b42558b9a18ec46041a383460272121c3d910e908f60ee82f08343073c0d6806904720d4c39f82a3048608f40ea81db0c7206846378253831a0792128c1a7030e077a127c199037a0634024818e83ef011c0cc846f02ce06f40c6809503ee0e5a0c9c1a7039e0d4a005c00b176a064c62641f7819206240fb414f819206240a7422b830e08aa125c76d094a1f9a122c19903bd08ee0348239836e06d404e4237830e069c0f2411b82361f6a11ac4bf00c604dc231422f8c2218940df85948457066c0ef422980c604dc230400382ee066c00142218c6a077a0cbc04b037a07dc0c780c9072d058655c8572824f058409340f782c203da0adc16102b505660b0815882bb05840ae401d832e0072079c0f30039068e0d1801c833f067c00e40eb81d6007210cc50f00390846374864e80071c1c00141f78dfa000a0f2c7010005077e37f800283b71c0c00141d58a6a000a0e7c5b1000506f616d8002837714e400141b78672000a0dac337000506ce1a1800283570cbc00141a7866a000a0cdc33d00050666145800283231b54001418d8da6000a0c4c6b30005061e35a800282ef1b5c00140778d5601da078c3cb01e102c6157888c8013002405840cb8d56032a0b9c007032105c635588c282db178c122415f8d821bc20aac6db0889027e34c809e8207075c081403585f600d2039c00700e5016e2bb805a802712bc00940e3840a038a058c0e9016103ee16586e7038e03ea0a8c52f0005053606f80d50e8104ce01d803d19061e9a098c57119c504b660687ec818b031400e40fb8c2211ba07ac02d0d8e0ac455c40e788ee335a064c531000502de312800710be02e405b801c817318943e688910ccd02de18888ed10e9029e514887481371a3c50e40838622007203dc43d097e1414231405b8292089a024c2190c1d00be15f8cba803f141c00e401b90f61ed400d8853186e08cc157814d11f5006e00987e70dd221ec3da8489000e208400d886912ae02dc47688fb11ea274c453861101a2071c00f844b1141007e271869919322bac0248463121e122c0ea80a100b6084403d82148037004c3f3800701362082009c01f00062fe400f80030242004c4ae86a311ca1db425682af00361a6409988f2803721ec3da819b114d004e00d812111ca1db421d84ad0912004c45386990106117c0998cb70579004e00d800b0026048405c876d091216041c3846101a203d447d8c07018a21a200dc0b90eda21ec3da8489014e1a64453802f08c20e1c00d801f0006032400e80d9179203ea064c76d014e1a64453895901cd00be090876d0d32229c47284ad10f6) (q (ReplayFast.packedGroup 6 0x20a004c81b0f56015a001c02d00aa010400f82fd034e000c25f8173039e06b40ad835304e608a405b801f05fa015408b82108007010401680170006015403f4003834e085c00f800905fa066402382bf005e05dc13289690216043c001817e802f00b4020806100aa05f400b800f09f628a451385b518061eac4328c8f02790126106828e805b01a4024802d00e201fe68f80d280e3007c093810c809301a4016804100e2011c00f8199097e01240bb8217039e06b40d5815b03ca089413981d5010e027428481e880e305dc0cc8217008e098c12c8071023206f40f1848b0d2e1bd4163827307a6059c11e4071808e025400f821701c609643038071072d01a60168041033201a4662807f120a034a03fcd1304c6007c071804701120e5c04a8119038e284c0ce4069833e00b202bc86501d9012610b843d02aa068c13a83dc805b01040348049005a073c007817d00ae04cc07a80ec80f70544282855e80af331400f821710361b1c16686e101a2184403d88f5038e02e2016c05700d200b4024829f0266007c0908447179605f46628d11059a074c0e48bb900c204240b08b810d8e219443480ed01be05b2038ccc90f59015e0348049053e206440e8821082a007c0908447142623cc5e58bb900c2008c2bd81090e421e2c0b680570102028c5ab40498332007c02384c104020a1c02485ef03ae044421e836101d20a5a034c199003e085c023830104c609640df814705420934123843d032201a410682090d2e08e404e874f07ba033c06681bb03090156003801e808330dc64d8041003e085c0048153072e011c113817d05fa03ec151805d00aa040a020c0f301a900ce072884e803f007c10b80410fc6050c40e805b02a6184441c80410fc6007c01982170286207402d828702a6026404f8135029204440b981b48083007c10b814b00e2010410b801f028601fc68f8084810f087409740858c220f64370881b0cde2cdc041407f803e00cc0b981a7039e056c13982170286086c023823d0476071c0f7821d0596142415680af05a60344233868d046e09440ea834b177d010610b801f028601c401fc4ad005a03e45e5803b007e00f403f8085010e1e7c0e88a4b0596010427184f717c219d43da827101cd01c6019801f042e069c0a1809902e6073c0ad8273040601c409a81f10f0600343ab804a80e3086c0238273042e08ec0e38203044e122c47a80fb0d2e05dc40d8afb0f56219c28480ed01d5005e10d8217008e01c411380fb002e1a5c0c6819102ee09cc4c4881a802f10f424581c3042a075c050801680e3184409a814911da1e0c017881a8067029c3f1801f042e050c40e803300b6347c038405b86ae0d6443d801300b500ce0538217003e1f8c0a1881d06ae0d6401984ad00b621ea053c01f042e029c0a5c1430fb6347c10b81430fb61e5c02540a7986e0a9400f8217028601c4009800f01b2280458c80ed02fa206a038c217045e054c1008287097a027c10381350292044405380708207086c023823b06be040c10a818e81f70b0c38582bf04760156422825e8067326c0a9401f8066213c654805501f6007c01987e306ae0d64143887b0026016c0ac881c80ab03ec0cc8033109e1f8c65486a306ba0d5c1ad8359042e011c143887b0026178c1a88865074a015440e826303ea0a8412c815506a903ee01980f381f6213a02dc5e91699007e019884f0d461f8c1ae835b06b2085c023835111d62194444827b087603ec0bb869702960b1c606835501e60a742718219003e0034523805a81f71a8c072c2af162500ce0198ca90fbe071c1698d1101b2020a025c0ed001d00ce02580d501f600cc0ac80e480671e9c007803301da206207dc0fb009603540ac81a50c4a347c3cf8666834b020c50981d101a505660e7828704c6077207dc04b01aa003c01988f301b202f63cb80ed0fb500ce0e78199008e098c12c82a1032210f4019850502a21bd40f284e1036e033c0ac404b80961e9c3ef80bd01f32f2c12440bd8fbe0266606800e80970abc4d48098809304440eb81bf0332011c10b85ef06c207c411e8273031a06f4024804a8133011c143813301f6284c52e809903b22f2c3ed823104c6096405e87af023203e20b2c21704ba1194428814919c103ee10b82af0266003c60684fb01da03ec13187da8233098c02382170516093c304824502cd037e11181fc81ab035461b87a7001e03b40d2881881ab046415782a5135230dc25f82af0d82011c10b800f0426090c47980d101be035403d813314862f245e082730a02122c2fd8164854b30dc151cc27001d0a8610b824f03da09ca08ccc370231068e36d814a8233068c08c800e853f17941e341198266290c28081190fb62f9c40c421399360972075c0eb08cd068e64d8212822f054c08b8286814f122c1178217038a0d840bd8c2701d6068a005c00b014d06860d080a681af035c053405b80b6029a14ecc95014d03ee07d80a681c7038c05340a5814a029a04fc09f014d040e08180a68223044405341bf837e029a01ac035014d07860f080a6840b081405342138426029a113c227014d072e0e580a683af075c05341e783ce029a14bc9db014d081e10380a68297052c053412f825e029a047c08f014d054e41580a6821304240a941398272029a0bdc17b014d0a4e2a980a682c3) (ReplayFast.packedGroup 6 0x9425480050c26087c0908031800617343128d4100c22ee45e581250dc215ec027866f0e421d74165828903b2096a016c00309521a7c30984150b9a13ec0308bb91796289c203854f0cd6062c3058bf7175d009600280251a260f64014c08310d10096002800f145208ca00fc0051136000c00285cd0d3e184c0998025001e008420a808b003e1f7c312806117722f2c09280530256182a00fc003000a184c00f402580061734309813309f600946068061144e2ee45e584070f7e1f7c335818b0335009660687e680431f9c43d87b501f100563f78a0110e1001600a80250009002e0d6800705fa069c05b818702e6064c0be818101fa070408a802c800b00a4002800b000e01a2005c00500d2000c01081ad098600141158301001500a60018021000a017c0bd8029035a0bf40d3805d016e064c0be80348053000c00280210986017c2e6869f039e06b40148133020e03b2014c0030d3e017c117879f103a20644798cbd17722f24068814d10a21f240ca81fb044204c2012c015000a0094014400b80de0c940058046805330dc0f08068804b08141178021186e027c1098a430222138c24581e6802b0054002816f00331fb406c82cd0cde0ac437080c310dd00560018019008a008425e817b045e0054012802909c6142468f8a3d180603440e38b650f920592014c021039e12f40bd822f042e00140f38a21050a1a44346843f06ee00a401881230772097411c841f1862077a00ac003003201140108005004a00fc271801518161f6a00ac0210a12073c25e817b045e0014115808f04f20edc03680670aa208e424581db052e0ddc00a860904dd00fe25e822f03ce0a14348843f01a20ddc018825d059a184428d4025804200143608ba90d8212f411781e7050a1a4421f83770062244412e4019804201e425e843b01ae05ec0e7814f0192062400c81c50472094a010c025000a008401f8007145a015a01fc205045e13ec373861104ba071c60140218006001427d80210b8200941ce803f008203bc00185c1009a000c0fc80590baa28a427d898b0dc601c44e289c905c219ac3368495050206e42d6870f08e202a2020ca2909f608bc102898b0082271442780ec8083000c0fc80590baa1b9c521898b0c2227144e482e104ba0a040ba81c702521c3a01fc025000a01040358005007e0092026ca91023d0106001822f00be081440c82af1a9618444d4825c80430094002802109760014026807505fa010435d8113035211a44e78065028a034402b84a1141501d6235839d00d6309c038c0030d3e175451484fb0dc6262c3358071145a2162038c00303f2272417085ad028205d41c7832b0eaa1d92035ca2d104d0136002803f89f6291c0f04025800a009460687e30179009600280250456001427d803f148e021201fc22f09f630343ef82af05961b9c0e38611046900960968c29183d008605280d113e50016002802100fa0092017c29904a900960078625004a001c0418196804b00bc0078083004900be01f800e8043003c010800f005e020c03f40218c4a1b843378020807f00bc4138819045e12f409b8a5308c100be31286e10dce020c33786c709c60b3443780d100e1001601f802f0009010617e86bb0226296425d806b0cca0f0a002c00f0082020c002822f098201d452340418106189402086e101c61b1c43740418c4a209c11784c100ea1b9a01fc03f001e12844128797008100fe01f87ed0f822214026403f810208bc00781390106046c432803e810f03e43f0408585f6023c1158147037e099c123826d18720d941058685022901c6047822f042e01c2040c00f0456189411782170dc21b9c33784e3059a0b2c4ff80d1038e09dc142407997f209c2038c29308ce07ac2454035838200b60ae810f02ad005e2b68820800b274c4374003800a005c0168071000e000c03c8035016d01e617e80070006015c0708c1f039e06b40c980fd02c60702038c02d000a005c36080070006243402b4055810601fc00740359a820372017cd41001d001600b8005005e0154038402f806a00bc27f8003185228f2002c017000601e402a800f000a037203cc017006a01e40078005800600841588083000901e601a800301ba003a02ac21b00a901ce54a881a80ab083c131828d028601cc17d83970d021c74148826b0165011e03c80f6802f00b400b802f008e1e9c427823f1031011e548802f8006015a00bc055005a005c017800302de2162017ca91000622143e08261000600bc45d81cf03ee011a02ac02d00aa01c6001806982de015e44287c101da209a02ac02d159e30dc0a381bf000621640238301050607cc2c5804982fa21ba023cc2911e5008e06e8d1f103a1e7c0118818805b000c041800f004f189445e802587b221943d5841080470abc43f402195261f8c3cb887e803b22143e0802110dd005e0018017003a216440c84f3149605bc007401d855e007425084f302662d1443f8026803b000c00b88850f82209c68f804a802f000c00b802f004621643d3802500820072011c02d004501062798b45082100be0cc81b3009100b66a08026803b2b3400e808c8047000c44287c1055e2f2c16682cb004600b411885b50182020c638886e805b003c0be8a2910dd005e15180170006309c63188850f82216404b886e803f04cc07c4017984e))) (q (q (ReplayFast.packedGroup 5 0x26c00185cd000a00240008013003a2ee465e803702de00640a7801f0042005407680170f89008600187db103a20a406c8020803b006c0008009017e003c68f801c8037000c2e6800500120004009869f006e04cc00d8acd197a2ee400c814f02d200943f187df0fde23cc509838d027602ea012c00317ce0364427885b00430b3451e867500ed006e00185cd000a0024000800f0c4a0f6437080210056020c3f080030cde0b2c0ec80f5109a1ab40d8801a80430014014401d8006001441087db00261a7c2e88187003a20a41c682d518d220743cf808310360ac436388fb11ea2a5406d81cd0e361c440788747048202b437286710ed209a42eb84d30611007600181cf000a00dc0a780c9104e04740394013800600dc472814f0025006e00180370fc221c45c7814f003900060018001001200bc001863b0baa087c34f800517ea003c01080ed004a126400bc003007600f406587b4802b016c3f14001801200540168c37035a000c2e6863b0d3e00143608001104212641c68abd15aa16bc16c881905fa1dba000c0050002126400d40018006023400386c10b9a18ec090869f000a2c74291852517ea003c0be8bb9197a3314228875d0e461cdc3a28289002e214c1c68ad50cd20004082402d986e000c002801508d6239434f863b0b9a2fd401688210f3e1f6c0af838d16de2b540b88cb10b5e040407f857104fa07fc05587470c4615ea016c003002a001434f85cd0c762fd43608b1d0a46003c5dc8cbd08a21d1400b802d0006001423588e505f605f43b780910fcd00b600187df10a603644a18170802f000c34f80b103f604c200ac009002a30dc0078017103a009200bc007002e003a012c0030d8218ec34f815f163a2f245dc8cbd0049005e00186c10c761a7c3778abd148605e427785010066149c5dc822c802b002401687c5002e003c0be8014805b30dc007802d0d8200c2009c01304961fb2018c6e309fe1fb45008048805b003c0018009000a00dc00186c1087612c410b863b0dde1b8c28b84e308fe060c3b880c706ed00960bc8392802f000c31286c104aa2af458e8a97052a0a6c0bc84cd0a561e12004c01700aa0024689817c801328a40044021800a007e43d87b501da208200bc017000e007c689817d145230343f0401f800a005c0038083003e003c00184150b9a226c01c861307b2021a00fc017000e0014010800e802f000c002801f02420094099802d0952184c00b800f0f6600c200bc0030c2604cc2e684fb01da01845dc8bcb144e005c20388190cd6010c0cd402d8006001443d88531042347c0768051018a21a2012c005004a04cc0168003001e) (ReplayFast.packedGroup 2 0x6b40e782af001e2a4402b82cb042e12fc03d81c703da0a840e5800d04e6095a00ac003000a00dc00c8017035608e400a8026802f000c18085cd002d006600183010342087c0d681cf000a00dc046814706a60c6411c8019002a05aa00cc8f301a204fa00bc1ad035d00560a7809280270024000801b003a)) (q (ReplayFast.packedGroup 1 0xc0048013035a00040e78005002a0044099800d1a3e18940118819103a1b9c33384bf09c6018c2b2827f016900360998015001a213c0258818801b) (ReplayFast.packedGroup 0 0x2400080130006001c00580548007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h32 h56 h58 h60 h62 h64 h94 h96 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,Z940,(R u37 (R u7 Z1971 7) 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z305 7),Z4082,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),Z2219,(R u121 Z2934 121)⟩,⟨Z503,(R u96 Z1437 96),(R u62 Z2349 62),Z3260⟩,⟨(R u71 Z746 71),Z1755,Z2541,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z2050,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z339 7),Z4105,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1210 96),(R u60 Z2235 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z546,Z1568,Z2392,Z3352⟩,⟨Z797,Z1825,Z2600,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1012,(R u121 Z2102 121),Z2817⟩,⟨⟨(R u1 Z392 1),Z4130,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1276 121),Z2264,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z594,Z1598,Z2434,Z3488⟩,⟨(R u65 Z845 65),Z1870,Z2646,Z3921⟩⟩,⟨⟨⟨Z180,Z4045,Z180,Z180⟩,Z1067,Z2165,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u26 Z459 26),Z4161,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1365 u28 28) u155 155),Z2325,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),Z2485,Z3644⟩,⟨Z891,(R u101 Z1901 101),(R u60 Z2662 60),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u101 (R u71 Z1997 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z315 7),Z4087,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),Z2223,(R u121 Z2938 121)⟩,⟨Z519,(R (R Z1472 u30 30) u157 157),Z2366,(R u96 Z3300 96)⟩,⟨Z759,Z1763,(R (R Z2565 u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z994 u28 28) u148 148),(R Z2060 u120 120),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z343 7),Z4109,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1225 96),(R u60 Z2240 60),(R u57 Z3012 57)⟩,⟨Z557,(R Z1574 u32 32),Z2406,Z3384⟩,⟨(R u96 Z801 96),(R Z1844 u164 164),(R Z2615 u179 179),Z3906⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,Z1020,Z2124,Z2850⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1282 u90 90),(R Z2274 u124 124),(R u57 Z3116 57)⟩,⟨Z598,(R u96 Z1641 96),(R (R Z2456 u64 64) u176 176),Z3506⟩,⟨(R u26 Z866 26),(R u37 Z1880 37),Z2650,Z3925⟩⟩,⟨⟨⟨Z184,Z4053,Z184,Z184⟩,Z1083,Z2169,(R u57 Z2922 57)⟩,⟨Z470,Z1381,Z2333,Z3211⟩,⟨(R u7 Z710 7),Z1724,(R u57 Z2490 57),Z3663⟩,⟨Z903,(R u37 Z1907 37),(R u60 Z2667 60),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,Z2022,Z2753⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,Z2227,(R u121 Z2942 121)⟩,⟨Z526,(R u96 (R u94 Z1529 94) 96),(R Z2376 u126 126),Z3319⟩,⟨Z773,Z1788,Z2579,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,Z999,(R u57 Z2070 57),Z2798⟩,⟨⟨(R u71 Z365 71),Z4116,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2250,(R u121 Z3036 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u96 Z1584 96),Z2414,Z3412⟩,⟨Z811,Z1858,Z2627,Z3913⟩⟩,⟨⟨⟨Z158,Z4037,Z158,Z158⟩,Z1032,(R (R Z2141 u58 58) u170 170),(R Z2857 u120 120)⟩,⟨⟨Z440,Z4141,Z440,Z440⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨Z618,(R u96 (R u94 Z1648 94) 96),Z2463,Z3609⟩,⟨(R u26 Z875 26),(R u101 Z1889 101),(R u56 Z2654 56),Z3929⟩⟩,⟨⟨⟨Z188,Z4057,Z188,Z188⟩,Z1129,Z2188,(R u57 Z2926 57)⟩,⟨Z481,Z1389,Z2340,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1735,(R u57 Z2503 57),Z3670⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),Z2689,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z964,(R u56 Z2030 56),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z330 71),Z4101,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1195 56),(R u60 Z2231 60),(R u121 Z2980 121)⟩,⟨Z538,Z1553,Z2383,Z3325⟩,⟨(R u96 Z790 96),Z1814,Z2591,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z2086,(R u56 Z2808 56)⟩,⟨⟨(R u71 Z369 71),Z4120,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2256,(R u121 Z3040 121)⟩,⟨Z577,(R u96 Z1589 96),Z2424,Z3427⟩,⟨(R u1 Z823 1),Z1866,Z2642,Z3917⟩⟩,⟨⟨⟨Z163,Z4041,Z163,Z163⟩,Z1054,Z2148,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u26 Z452 26),Z4148,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1358,(R u101 Z2307 101),(R u121 Z3149 121)⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1672 1) 37),Z2478,Z3632⟩,⟨(R u26 Z881 26),(R u101 Z1895 101),(R u60 (R u56 Z2658 56) 60),Z3939⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,(R u7 Z1143 7),(R Z2195 u171 171),(R u121 Z2930 121)⟩,⟨Z493,Z1393,Z2344,Z3247⟩,⟨(R u7 Z725 7),Z1751,(R u121 Z2523 121),Z3703⟩,⟨Z926,(R u101 Z1937 101),(R (R Z2699 u120 120) u124 124),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,(R u37 (R u7 Z1973 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z306 7),Z4083,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),Z2220,(R u121 Z2935 121)⟩,⟨Z509,Z1447,Z2351,Z3261⟩,⟨(R u71 Z749 71),Z1758,Z2548,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,Z2052,(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u7 Z340 7),Z4106,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1213 96),Z2236,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z547,Z1569,Z2394,Z3353⟩,⟨(R u96 Z798 96),(R Z1839 u164 164),Z2601,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1015,(R u121 Z2106 121),Z2832⟩,⟨⟨(R u1 Z396 1),Z4131,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1277 121),Z2267,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z595,(R u96 (R u94 Z1633 94) 96),Z2435,Z3489⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z2647,Z3922⟩⟩,⟨⟨⟨Z181,Z4049,Z181,Z181⟩,(R Z1072 u69 69),Z2166,(R u57 Z2919 57)⟩,⟨(R u26 Z460 26),(R (R Z1366 u28 28) u155 155),Z2329,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z659,(R u101 (R u65 Z1703 65) 101),Z2486,Z3645⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u60 (R u56 Z2664 56) 60),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 (R u71 Z1999 71) 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z316 7),Z4088,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),Z2224,(R u121 Z2939 121)⟩,⟨Z522,(R Z1473 u157 157),Z2368,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z762,Z1765,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u148 148),(R Z2061 u120 120),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z344 7),Z4113,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1231 u120 120),Z2241,(R u57 Z3013 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1577 u32 32),Z2408,Z3385⟩,⟨Z802,Z1848,(R Z2616 u179 179),Z3907⟩⟩,⟨⟨⟨Z155,Z4016,Z155,Z155⟩,Z1021,Z2130,(R Z2853 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2276,(R u57 Z3117 57)⟩,⟨Z599,(R u96 (R u94 Z1644 94) 96),(R (R Z2458 u64 64) u176 176),Z3524⟩,⟨Z868,(R u37 Z1883 37),Z2651,Z3926⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u94 Z1107 94),Z2170,(R u57 Z2923 57)⟩,⟨Z473,Z1384,(R u62 Z2335 62),Z3226⟩,⟨(R u7 Z713 7),Z1726,(R u57 Z2493 57),Z3665⟩,⟨Z906,(R u37 Z1908 37),Z2676,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u56 Z2025 56),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,Z2228,(R u121 Z2943 121)⟩,⟨Z529,(R u94 Z1534 94),(R Z2379 u126 126),Z3321⟩,⟨Z776,Z1791,Z2588,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1000,(R u57 Z2074 57),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u71 Z366 71),Z4117,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2251,(R u121 Z3037 121)⟩,⟨Z573,(R u96 Z1585 96),Z2415,Z3415⟩,⟨(R u1 Z814 1),Z1860,Z2630,Z3914⟩⟩,⟨⟨⟨Z160,Z4038,Z160,Z160⟩,(R Z1046 u5 5),(R (R Z2143 u58 58) u170 170),(R u56 Z2862 56)⟩,⟨⟨(R u26 Z443 26),Z4142,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),(R u121 Z3142 121)⟩,⟨(R Z621 u5 5),(R u96 Z1657 96),Z2468,Z3610⟩,⟨(R u26 Z878 26),(R u101 Z1890 101),(R u60 Z2655 60),Z3930⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,(R u7 Z1135 7),(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨Z484,Z1390,(R u62 Z2341 62),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z720 7),Z1737,Z2511,Z3690⟩,⟨Z917,(R u101 Z1932 101),(R (R Z2694 u120 120) u124 124),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z966,(R u56 Z2031 56),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z331 71),Z4102,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1198 56),Z2232,Z2999⟩,⟨Z540,Z1564,Z2385,Z3327⟩,⟨Z791,Z1817,Z2592,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,(R u121 Z2093 121),(R u56 Z2811 56)⟩,⟨⟨Z386,Z4121,Z386,Z386⟩,(R u57 Z1251 57),Z2258,(R u121 Z3041 121)⟩,⟨Z579,Z1590,Z2427,Z3430⟩,⟨(R u1 Z830 1),Z1867,Z2643,Z3918⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,Z1056,Z2154,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u26 Z454 26),Z4152,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2482,Z3633⟩,⟨(R u26 Z882 26),(R u101 Z1896 101),(R u56 Z2659 56),Z3940⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4079,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),Z2201,(R u121 Z2931 121)⟩,⟨Z496,(R u96 Z1425 96),(R u62 Z2345 62),Z3253⟩,⟨(R u71 Z736 71),Z1752,(R u121 Z2525 121),Z3746⟩,⟨Z932,(R u101 Z1939 101),Z2700,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u37 (R u7 Z1974 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z311 7),Z4085,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1163 71),Z2221,(R u121 Z2936 121)⟩,⟨Z514,(R (R Z1469 u30 30) u157 157),Z2356,Z3262⟩,⟨Z754,Z1760,(R (R Z2562 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,Z2055,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u7 Z341 7),Z4107,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1219 96),(R u60 Z2237 60),(R u57 Z3010 57)⟩,⟨Z548,Z1571,Z2401,Z3359⟩,⟨Z799,(R Z1842 u164 164),Z2606,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,(R u121 Z2109 121),Z2843⟩,⟨⟨(R u1 Z398 1),Z4132,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1279 121),(R Z2270 u124 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z596,(R u96 (R u94 Z1634 94) 96),Z2437,Z3491⟩,⟨Z859,(R u37 Z1876 37),(R u56 Z2648 56),Z3923⟩⟩,⟨⟨⟨Z182,Z4051,Z182,Z182⟩,(R Z1074 u69 69),Z2167,(R u57 Z2920 57)⟩,⟨Z462,Z1378,Z2330,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u94 Z697 94),(R u101 (R u65 Z1704 65) 101),Z2487,Z3651⟩,⟨Z897,Z1905,(R u60 (R u56 Z2665 56) 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R u101 (R u71 Z2000 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2225,(R u121 Z2940 121)⟩,⟨Z523,Z1499,Z2370,Z3317⟩,⟨Z765,Z1773,Z2568,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u148 148),Z2064,(R u62 Z2773 62)⟩,⟨⟨(R u71 Z361 71),Z4114,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1235,(R u60 Z2242 60),(R u57 Z3014 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R u96 Z1580 96),Z2409,Z3386⟩,⟨(R u96 Z803 96),Z1852,(R Z2618 u179 179),Z3908⟩⟩,⟨⟨⟨Z156,Z4034,Z156,Z156⟩,Z1022,(R (R Z2138 u58 58) u170 170),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z427 65),Z4139,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨Z605,(R u96 (R u94 Z1645 94) 96),(R (R Z2460 u64 64) u176 176),Z3525⟩,⟨(R u26 Z869 26),(R u37 Z1885 37),(R u60 (R u56 Z2652 56) 60),Z3927⟩⟩,⟨⟨⟨Z186,Z4055,Z186,Z186⟩,(R u94 Z1119 94),Z2181,(R u57 Z2924 57)⟩,⟨Z477,Z1387,Z2336,Z3231⟩,⟨(R u7 Z714 7),Z1728,(R u57 Z2497 57),Z3666⟩,⟨Z909,(R u37 Z1910 37),Z2677,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,(R u56 Z2028 56),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1186 56),(R u60 Z2229 60),(R u121 Z2944 121)⟩,⟨Z531,(R u96 (R u94 Z1540 94) 96),(R Z2380 u126 126),Z3322⟩,⟨(R Z779 u32 32),Z1799,Z2589,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1002,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2253,(R u121 Z3038 121)⟩,⟨Z574,(R u96 Z1586 96),Z2418,Z3420⟩,⟨(R u1 Z817 1),Z1861,Z2639,Z3915⟩⟩,⟨⟨⟨Z161,Z4039,Z161,Z161⟩,Z1050,Z2145,(R u56 Z2863 56)⟩,⟨⟨(R u26 Z446 26),Z4146,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1341,(R Z2299 u173 173),(R u121 Z3143 121)⟩,⟨Z635,Z1659,Z2475,Z3612⟩,⟨(R u26 Z879 26),(R u101 Z1891 101),(R u60 Z2656 60),Z3937⟩⟩,⟨⟨⟨Z190,Z4059,Z190,Z190⟩,(R u7 Z1137 7),(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨(R Z487 u90 90),Z1391,Z2342,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1749,(R u121 Z2516 121),Z3696⟩,⟨Z919,(R u101 Z1933 101),(R (R Z2695 u120 120) u124 124),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z2033,(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4103,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1201 56),(R u60 Z2233 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z541,Z1565,Z2388,Z3328⟩,⟨(R u96 Z794 96),Z1818,Z2593,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R u121 Z2096 121),(R u56 Z2813 56)⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,(R u57 Z1253 57),Z2260,(R Z3050 u124 124)⟩,⟨Z581,Z1592,Z2430,Z3445⟩,⟨(R u65 Z840 65),Z1868,Z2644,Z3919⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,Z1058,Z2161,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u26 Z456 26),Z4153,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2320 101),(R u62 Z3166 62)⟩,⟨(R Z650 u69 69),(R u37 (R u1 Z1678 1) 37),Z2483,Z3635⟩,⟨(R u26 Z884 26),(R u101 Z1898 101),(R u56 Z2660 56),Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1146 7),Z2217,(R u121 Z2932 121)⟩,⟨Z499,(R u96 Z1426 96),(R u62 Z2346 62),Z3258⟩,⟨(R u71 Z739 71),Z1753,(R u121 Z2529 121),Z3752⟩,⟨Z935,Z1958,(R u37 Z2703 37),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u101 (R u71 Z1988 71) 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z312 7),Z4086,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1165 71),Z2222,(R u121 Z2937 121)⟩,⟨Z515,(R (R Z1470 u30 30) u157 157),Z2362,Z3263⟩,⟨Z758,Z1761,(R (R Z2563 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),(R Z2058 u120 120),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z342 7),Z4108,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1222 96),(R u60 Z2239 60),(R u57 Z3011 57)⟩,⟨Z551,Z1572,Z2404,Z3382⟩,⟨(R u96 Z800 96),(R Z1843 u164 164),Z2613,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,Z2117,Z2847⟩,⟨⟨(R u65 Z415 65),Z4133,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1280 121),(R Z2272 u124 124),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z597,(R u96 (R u94 Z1636 94) 96),Z2439,Z3500⟩,⟨Z864,(R u37 Z1879 37),(R u60 Z2649 60),Z3924⟩⟩,⟨⟨⟨Z183,Z4052,Z183,Z183⟩,Z1076,Z2168,(R u57 Z2921 57)⟩,⟨Z467,Z1379,(R u62 Z2332 62),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z700,Z1712,Z2488,Z3661⟩,⟨Z902,(R u37 Z1906 37),(R u56 Z2666 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2011,Z2748⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R u60 Z2226 60),(R u121 Z2941 121)⟩,⟨Z525,(R u96 (R u94 Z1528 94) 96),Z2373,Z3318⟩,⟨Z771,Z1787,Z2578,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,Z997,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u71 Z364 71),Z4115,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2243 60),(R u57 Z3015 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u96 Z1583 96),Z2411,Z3390⟩,⟨(R u96 Z804 96),Z1856,(R Z2619 u179 179),Z3912⟩⟩,⟨⟨⟨Z157,Z4036,Z157,Z157⟩,Z1028,(R (R Z2140 u58 58) u170 170),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z430 65),Z4140,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u57 Z3123 57)⟩,⟨Z609,(R u96 (R u94 Z1647 94) 96),(R (R Z2461 u64 64) u176 176),Z3545⟩,⟨(R u26 Z873 26),(R u37 (R Z1888 u5 5) 37),(R u56 Z2653 56),Z3928⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,(R u94 Z1120 94),Z2185,(R u57 Z2925 57)⟩,⟨Z479,Z1388,(R u62 Z2339 62),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1734,(R u57 Z2499 57),Z3668⟩,⟨(R Z911 u90 90),(R u37 Z1911 37),Z2683,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3980,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,Z2029,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1189 56),Z2230,(R u121 Z2945 121)⟩,⟨Z535,(R (R u94 (R Z1551 u90 90) 94) u126 126),Z2382,Z3324⟩,⟨(R u96 Z787 96),Z1813,Z2590,Z3895⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z1003,(R u57 Z2080 57),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z368 71),Z4119,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2254,(R u121 Z3039 121)⟩,⟨Z576,(R u96 Z1588 96),Z2420,Z3425⟩,⟨(R u1 Z821 1),Z1865,Z2641,Z3916⟩⟩,⟨⟨⟨Z162,Z4040,Z162,Z162⟩,Z1053,Z2147,(R u56 Z2869 56)⟩,⟨⟨(R u26 Z450 26),Z4147,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1353,(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨Z644,(R u37 (R u1 Z1666 1) 37),Z2477,Z3613⟩,⟨Z880,(R u101 Z1892 101),Z2657,Z3938⟩⟩,⟨⟨⟨Z284,Z4060,Z284,Z284⟩,(R u7 Z1139 7),(R Z2194 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z491 u90 90),Z1392,(R u62 Z2343 62),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1750,(R u121 Z2519 121),Z3701⟩,⟨Z922,(R u101 Z1936 101),(R (R Z2698 u120 120) u124 124),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z2048,(R u56 Z2765 56)⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,(R Z1203 u32 32),Z2234,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z545,Z1566,Z2389,Z3351⟩,⟨(R u96 Z796 96),Z1819,Z2594,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1009,(R u121 Z2100 121),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1274 121),Z2262,Z3105⟩,⟨Z593,Z1597,Z2432,Z3469⟩,⟨(R u65 Z843 65),Z1869,Z2645,Z3920⟩⟩,⟨⟨⟨Z179,Z4044,Z179,Z179⟩,Z1060,Z2164,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u26 Z457 26),Z4157,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2322 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1692 65) 101),Z2484,Z3641⟩,⟨Z887,(R u101 Z1899 101),(R u60 Z2661 60),Z3943⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4081,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),Z2218,(R u121 Z2933 121)⟩,⟨Z500,Z1428,(R u62 Z2348 62),Z3259⟩,⟨(R u71 Z742 71),Z1754,(R u121 Z2532 121),Z3753⟩,⟨Z938,(R u37 (R u7 Z1962 7) 37),(R u37 Z2706 37),Z3964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
