import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2435198 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080242740) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 778319) (lf 130307497500845)) (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 3557187603) (lf 5973401685) (lf 7986798679)) (node (lf 118209782161559) (lf 1482909) (lf 9298167940976408625308) (lf 3211543)) (node (lf 123705863905425) (lf 8412670172896167502018) (lf 4353900032388126785574) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 128105521160329) (lf 15101206673) (lf 16040960177)) (node (node (lf 14026940553) (lf 125358687682646) (lf 14026940553) (lf 14026940553)) (lf 3557064724) (lf 119311441764505) (lf 16980599019)) (node (lf 88520954929289) (lf 12819325111) (lf 8265145767599913156766) (lf 3277149)) (node (lf 55528357404707) (lf 3837319124235667931144) (lf 7047274569) (lf 1278019))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 51132995624981) (lf 811059)) (node (lf 46732801122323) (lf 105015777091763) (lf 14832853203) (lf 140204578824415)) (node (lf 837756402579759250) (lf 1564849) (lf 1013431976446263456) (lf 11543830572)) (node (lf 125905692565667) (lf 647245) (lf 15638012073) (lf 11274838056))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 1369121227842879504) (lf 1761367) (lf 1859763)) (node (lf 117110136283269) (lf 12416622745) (lf 123709890978005) (lf 3252619)) (node (lf 12819095707) (lf 55531042054213) (lf 486445941139456068) (lf 14362402902)) (node (lf 56628540153895) (lf 5436448837) (lf 68726792478765) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1827023) (lf 16040943847)) (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 5973401673) (lf 17114783959)) (node (lf 6715326495144419672198) (lf 2072733) (lf 69825498701911) (lf 3178789)) (node (lf 2617548835) (lf 1630279) (lf 131407143526599) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 6107603027) (lf 15906709681)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 123709622493385) (lf 17114816731)) (node (lf 119309428007061) (lf 12819292335) (lf 123710025212121) (lf 3285391)) (node (lf 55528357437477) (lf 119310502125765) (lf 7047258153) (lf 1695900))) (node (node (node (lf 22541666164741) (lf 1695811) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 396363501956268052) (lf 2056437)) (node (lf 46732801122309) (lf 135802505322647) (lf 16846151899) (lf 140203773386943)) (node (lf 10537312397) (lf 1450145) (lf 7181475939) (lf 12214919222)) (node (lf 99517145063557) (lf 876635) (lf 7315742819) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 13893173320) (lf 110512261243017) (lf 110512261243017)) (lf 1450159) (lf 4353854988144777674774) (lf 16980549845)) (node (lf 30238247673875) (lf 549473243359494186) (lf 121510733455517) (lf 3326211)) (node (lf 1318945) (lf 97926681115941660810297348) (lf 128108474179749) (lf 15301927012)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 13429720636300764741676) (lf 116559775957036)))) (node (node (node (node (lf 1597587) (lf 139650057355316) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 53331750363153) (lf 16040911023)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 12282388643) (lf 5973385289) (lf 16577650871)) (node (lf 13745439023113) (lf 1135009372759752860) (lf 140202833862875) (lf 3342661)) (node (lf 12013838499) (lf 127008023060679) (lf 8781695141208057757862) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 12482895930) (lf 11074183301) (lf 11074183301)) (lf 58827831877675) (lf 14430150867) (lf 130857454665904)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 34638307680279) (lf 1008925627905638600) (lf 2072701)) (node (lf 7969822186296669536392) (lf 17114325151) (lf 123710025179297) (lf 3187075)) (node (lf 29140078338053) (lf 114912455598217) (lf 128108608659657) (lf 15302099044))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 119311307415701) (lf 2056439)) (node (lf 117108257235091) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (lf 8117288054694580748428) (lf 680003) (lf 15504023779) (lf 13422362631)) (node (lf 125906229436549) (lf 1794253) (lf 15906726115) (lf 125355600674856))) (node (node (node (lf 7379454317793297612932) (lf 125357748158536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879653521) (lf 9076798002144061571270) (lf 16443416757)) (node (lf 47832447000599) (lf 1532085) (lf 139103322218701) (lf 3227913)) (node (lf 10805829785) (lf 112713432342661) (lf 8707908163813707907236) (lf 17046683655)) (node (lf 100617059377319) (lf 15906480325) (lf 130307900350637) (lf 126455380754476)))) (node (node (node (node (lf 1409359877) (lf 12214460470) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 5436219409) (lf 126458065109076) (lf 5436219409) (lf 5436219409)) (lf 3557179428) (lf 6510288921) (lf 8389615675)) (node (lf 396334361072549896) (lf 69823216705591) (lf 140202833862815) (lf 3195211)) (node (lf 24741763391523) (lf 1646665) (lf 1908841) (lf 11544002604))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 14430134419) (lf 1007715)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (lf 531458844581576742) (lf 6376104027) (lf 16980484317)) (node (lf 1270064574955216914) (lf 140200551833775) (lf 123709622460577) (lf 1278087)) (node (lf 88255274414894044026257412) (lf 8560226109437932765320) (lf 128108608430249) (lf 94569274638376))) (node (node (node (lf 79791760605864921497911300) (lf 15301640259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715651750) (lf 9003002018649834406036) (lf 2056419)) (node (lf 117108525703317) (lf 12416639145) (lf 53332555767885) (lf 1024097)) (node (lf 6375858207) (lf 1728707) (lf 15504007331) (lf 1105999)) (node (lf 30239321546787) (lf 1794243) (lf 9224444023324234498218) (lf 98967589650476))) (node (node (node (lf 647185) (lf 14227767375) (lf 647185) (lf 647185)) (lf 1466419) (lf 9076798002144061472918) (lf 974951)) (node (lf 100615582834835) (lf 12550840477) (lf 121510330736797) (lf 3293455)) (node (lf 123705863938201) (lf 125908377247941) (lf 1892455) (lf 94568200896536)) (node (lf 127005338427555) (lf 15906480269) (lf 16980484301) (lf 102266661453876))))) (node (node (node (node (node (lf 1106053) (lf 13893009460) (lf 1106053) (lf 1106053)) (lf 8486322021408760414342) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 48934106603545) (lf 7986798647)) (node (lf 100615985488019) (lf 2072757) (lf 1826911) (lf 3277079)) (node (lf 15100813465) (lf 7822338331541218279556) (lf 4353927054535982366758) (lf 109961363914776))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 16040927441)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 101716973740181) (lf 123709622509769) (lf 16980599003)) (node (lf 119307817394327) (lf 12819325103) (lf 9371954918371161129118) (lf 3318163)) (node (lf 55528894275619) (lf 3837319128084159971336) (lf 7047274537) (lf 1597596))) (node (node (node (lf 1368199) (lf 13422362691) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 46734814781461) (lf 679987)) (node (lf 29138736029701) (lf 101717107859607) (lf 16846135515) (lf 140204578693311)) (node (lf 981871590655615122) (lf 1564833) (lf 1013430876934635680) (lf 12080021511)) (node (lf 125906229436579) (lf 745551) (lf 1049465172316979368) (lf 13087604776))) (node (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 11879702701) (lf 4353854988144777773126) (lf 1728691)) (node (lf 6641530511650192507012) (lf 12416524441) (lf 139103322218715) (lf 3260675)) (node (lf 12819095703) (lf 55530236715013) (lf 486445941139456036) (lf 15033171975)) (node (lf 56628540137507) (lf 6241787981) (lf 68726792429613) (lf 109962706092076)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 1958095) (lf 17114718443)) (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 48934106505241) (lf 17114783927)) (node (lf 7895918115861830975622) (lf 12148121757) (lf 53332690001951) (lf 3211559)) (node (lf 6644080675) (lf 56630687899719) (lf 135805726941383) (lf 117657945423896))) (node (node (node (lf 10000375941) (lf 12482797626) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 5704933395) (lf 130857723298000)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 12148056213) (lf 123709622493337) (lf 17114816699)) (node (lf 6789122479188201341064) (lf 12819292319) (lf 123710025212113) (lf 3309935)) (node (lf 29139809902597) (lf 110514274869385) (lf 57731139051561) (lf 14228357204))) (node (node (node (lf 40134925950981) (lf 1597519) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 414379549934518292) (lf 2007267)) (node (lf 10182836929063844724740) (lf 7010591510958326464662) (lf 14967070875) (lf 1148555360443678942)) (node (lf 121506572181645) (lf 104465954111648) (lf 6778806307) (lf 12482723847)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 7449960547) (lf 116559507521576))) (node (node (node (lf 6198790635083801870468) (lf 116561655005256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686313) (lf 4353854987594686316566) (lf 16980549813)) (node (lf 47830433718291) (lf 549473243359494170) (lf 123709890928845) (lf 3350935)) (node (lf 53328528744465) (lf 97926681115943859833552900) (lf 130307497435301) (lf 15436144742)) (node (lf 96218610196643) (lf 14832771277) (lf 15906726117) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 123709085556937) (lf 17114718383)) (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 12282388627) (lf 48933972287513) (lf 2056315)) (node (lf 18143619751945) (lf 1564735) (lf 123710025195679) (lf 3211591)) (node (lf 15235063971) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 129204361732267) (lf 14698586323) (lf 129757943038128)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 977398781112287384) (lf 8389615725)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 123710025113761) (lf 3219847)) (node (lf 55528894341157) (lf 128107668971721) (lf 128108608659625) (lf 15436316774))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 121510330671253) (lf 2023651)) (node (lf 117108525670547) (lf 9076653869361651826838) (lf 1810525) (lf 1148553160883421374)) (node (lf 4228128799) (lf 811075) (lf 15772459235) (lf 13422878792)) (node (lf 6641602578041397330052) (lf 1925325) (lf 16846266603) (lf 126455112319016))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 1450153) (lf 8191327264458147414166) (lf 1135041811574325428)) (node (lf 47832446984211) (lf 1532077) (lf 123709890863261) (lf 3162383)) (node (lf 123705863954585) (lf 125908377215173) (lf 9003056068993060733092) (lf 17046757502)) (node (lf 127005338443943) (lf 13758931085) (lf 16980484325) (lf 138550008840236)))) (node (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 128105521160359) (lf 15101206729) (lf 9372022478413690945710)) (node (node (lf 9731940489) (lf 138552693194836) (lf 9731940489) (lf 9731940489)) (lf 3557179412) (lf 5973286937) (lf 8523833403)) (node (lf 396334361072533512) (lf 69823216672815) (lf 140202699612375) (lf 3244363)) (node (lf 29139809902627) (lf 40136939708425) (lf 7047274597) (lf 12080873524))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 1417261) (lf 14698569875) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 531458844581576726) (lf 6241869907) (lf 1139548161054703836)) (node (lf 87421711769747) (lf 140200551833759) (lf 1013431976714764496) (lf 11274616839)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 15638241481) (lf 98967321215016))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 9002984002601856041108) (lf 2056403)) (node (lf 117108257235077) (lf 12416639129) (lf 68725987057749) (lf 3162371)) (node (lf 10805829783) (lf 1859779) (lf 1876069) (lf 1695879)) (node (lf 56627600613411) (lf 1925339) (lf 1941613) (lf 100067101294636))) (node (node (node (lf 647199) (lf 14228774996) (lf 647199) (lf 647199)) (lf 3691421747) (lf 9076798001593970114710) (lf 974935)) (node (lf 118207768879251) (lf 16980074677) (lf 139103053717661) (lf 3326223)) (node (lf 10805813393) (lf 117111747289221) (lf 56631493189671) (lf 98966247473176)) (node (lf 127005875298467) (lf 8707854109071898083468) (lf 16980484269) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 1712335) (lf 1957999)) (node (node (lf 1433745) (lf 15301640271) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 53332287348809) (lf 7986667575)) (node (lf 118209782145171) (lf 1417373) (lf 53332690034775) (lf 3244315)) (node (lf 15100813457) (lf 8412634141899923931268) (lf 131407277777063) (lf 10201194520))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 1728595) (lf 16040927409)) (node (node (lf 14027071633) (lf 138552827412566) (lf 14027071633) (lf 14027071633)) (lf 12416622757) (lf 123709622509721) (lf 16980598971)) (node (lf 88520954912905) (lf 12819325087) (lf 9371950412022486253726) (lf 3244397)) (node (lf 29140078370853) (lf 3837319128084159954952) (lf 57731273269289) (lf 13423050824))) (node (node (node (lf 1630343) (lf 13423370312) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 414379549934633028) (lf 549504032302579762)) (node (lf 46730922074117) (lf 105015642841255) (lf 14832853147) (lf 140204310388927)) (node (lf 981886983952621714) (lf 1515697) (lf 1859683) (lf 12080701492)) (node (lf 95119098552453) (lf 876623) (lf 1925227) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 17047249022) (lf 110511187435657) (lf 110511187435657)) (lf 11879702697) (lf 4353854988144777773078) (lf 9224480056518695862450)) (node (lf 7822230220957683957892) (lf 833265998702641304) (lf 123709890977949) (lf 3285391)) (node (lf 14966579351) (lf 55531042086981) (lf 468429893160960036) (lf 15033491552)) (node (lf 56628540203047) (lf 6241755205) (lf 59930162339885) (lf 11543371820)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 468396903785332744) (lf 1712209) (lf 16040943791)) (node (node (lf 927837191354318982) (lf 16913129596) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 5973401625) (lf 16577781975)) (node (lf 7896026205551422750854) (lf 16980025501) (lf 69825498701855) (lf 3309873)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 6107619411) (lf 130857723297968)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 9002839869819446395028) (lf 119311307448473) (lf 16846250171)) (node (lf 7969714099905612644488) (lf 17114325175) (lf 123710025212065) (lf 3342703)) (node (lf 55528894308389) (lf 119311039013063) (lf 7047028777) (lf 14362574934))) (node (node (node (lf 22541666230281) (lf 1695939) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 119311307530437) (lf 2007251)) (node (lf 10182981044251920580612) (lf 9076653869361651925158) (lf 14698569883) (lf 1148555360443678910)) (node (lf 14832345237) (lf 565315) (lf 7181492323) (lf 12483354682)) (node (lf 125905424130181) (lf 1695949) (lf 4501501009324950700074) (lf 117659019165736))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686289) (lf 119311441748167) (lf 16443547861)) (node (lf 30238650343447) (lf 549471593488007194) (lf 139103322218709) (lf 3178761)) (node (lf 1297089471455674384) (lf 117111747322053) (lf 9003074085041039229124) (lf 16912449543)) (node (lf 100616656707747) (lf 15906513101) (lf 16980484331) (lf 123156845821996)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 14027432137) (lf 140203773485287)) (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (lf 6863008549520194945170) (lf 5973385241) (lf 8389615723)) (node (lf 396334361072549908) (lf 34638576148527) (lf 140202833862871) (lf 3227975)) (node (lf 8338730055520019054755) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 116560715481146) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 14295916691) (lf 974947)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 123709890961617) (lf 10201653272)) (node (lf 55528357404677) (lf 8560262142083443769540) (lf 15638257865) (lf 16912711804))) (node (node (node (lf 79790579942186610048679940) (lf 15033172035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 9003002018649834406084) (lf 2023635)) (node (lf 117110136283283) (lf 9076653868811560468630) (lf 53332555817045) (lf 1040509)) (node (lf 4228112411) (lf 1614019) (lf 15369789603) (lf 647175)) (node (lf 8412526040113556504708) (lf 1794255) (lf 15906726059) (lf 138549740404776))) (node (node (node (lf 918828891648401540) (lf 138551887888456) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653521) (lf 9076798002144061571222) (lf 2023543)) (node (lf 47832447049751) (lf 1532061) (lf 139103322218653) (lf 3211535)) (node (lf 15100813471) (lf 117111478853765) (lf 9003074083391570215076) (lf 10470227992)) (node (lf 127005875314855) (lf 15906611405) (lf 15906676941) (lf 139649520484396)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 123709085524113) (lf 16040960233)) (node (node (lf 10805715081) (lf 139652204838996) (lf 10805715081) (lf 10805715081)) (lf 29140413874196) (lf 123709622509781) (lf 8255266875)) (node (lf 88520954929301) (lf 69823216672799) (lf 140202699612319) (lf 3260747)) (node (lf 55528088969251) (lf 3837319128084159971396) (lf 57731273498697) (lf 12215091254))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 1744981) (lf 1007667)) (node (lf 1220629) (lf 531454995955236886) (lf 6376087579) (lf 2089087)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 1013431976714764448) (lf 11275395112)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 15638241449) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 26941189365801) (lf 9003002017000365523092) (lf 2056371)) (node (lf 117110136316053) (lf 101717107875993) (lf 68725718556749) (lf 3195139)) (node (lf 12819112095) (lf 1613893) (lf 59930162520101) (lf 14228185172)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 68726792478821) (lf 102266124582956))) (node (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 3959857203) (lf 1777753) (lf 974903)) (node (lf 100615985504407) (lf 16980074653) (lf 9298167940976811344028) (lf 3178773)) (node (lf 15100813469) (lf 125907840311429) (lf 4353927054535982596166) (lf 100065759117336)) (node (lf 127005875364007) (lf 663631) (lf 15906480301) (lf 13087703092))))) (node (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 1695943) (lf 13503584176538449985582)) (node (node (lf 1302663) (lf 15302516836) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 6510288983) (lf 17114783975)) (node (lf 118209782210711) (lf 2072749) (lf 69825498701915) (lf 3178785)) (node (lf 1335331) (lf 8412670172895966150788) (lf 128108608413863) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 5839167571) (lf 16040730801)) (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (lf 12416622741) (lf 119311441666201) (lf 17114816747)) (node (lf 119307280490633) (lf 17114325179) (lf 1843297) (lf 3244399)) (node (lf 24741763391493) (lf 114912455614661) (lf 7047258185) (lf 1278031))) (node (node (node (lf 1122313) (lf 647235) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 414379549934632980) (lf 2023669)) (node (lf 46732801155093) (lf 105015642742935) (lf 14967070931) (lf 140204310257855)) (node (lf 10805813397) (lf 1515681) (lf 6913040483) (lf 12214255623)) (node (lf 125905692598437) (lf 876611) (lf 7449976939) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 13422420040) (lf 110512261177481) (lf 110512261177481)) (lf 11879702697) (lf 4353827965996922093590) (lf 16980549861)) (node (lf 1237015) (lf 1531963) (lf 139103053766869) (lf 3293443)) (node (lf 14966841503) (lf 55531042021381) (lf 486445941139210276) (lf 15301640199)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 68726792233005) (lf 13892943916)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 468400752277372936) (lf 53331750395977) (lf 17114718439)) (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 6510288981) (lf 16577781943)) (node (lf 1253401) (lf 16979959965) (lf 123710025195735) (lf 3211583)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 125354526933016))) (node (node (node (lf 13221601413) (lf 109963645616186) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 5839151123) (lf 130857723101360)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 123709622395033) (lf 16846119099)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 123710025179345) (lf 3252619)) (node (lf 55528088969221) (lf 119310502125705) (lf 15638257893) (lf 15033663584))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 117112149942421) (lf 2007219)) (node (lf 86321931657363) (lf 9076653869361651925142) (lf 16846119067) (lf 1148555360443547838)) (node (lf 14832345229) (lf 581699) (lf 6913024035) (lf 1597575)) (node (lf 125905692565637) (lf 1679555) (lf 16040960235) (lf 123156577386536))) (node (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450157) (lf 122610110881991) (lf 16443547829)) (node (lf 47830836387863) (lf 9224227823600260169882) (lf 123709890928797) (lf 3211529)) (node (lf 10805829789) (lf 125907840344261) (lf 9003074085041039229092) (lf 16912539772)) (node (lf 127004935774371) (lf 14832738501) (lf 15906726061) (lf 125355869110316)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 15101206733) (lf 140203773485231)) (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 6510288969) (lf 8389615707)) (node (lf 396330512580509704) (lf 34638576148511) (lf 123710025162911) (lf 3342663)) (node (lf 1351717) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 11275567144))) (node (node (node (lf 73735) (lf 117660227125306) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 14698602707) (lf 974899)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 279253416822489110) (lf 1008925627771322520) (lf 16980599005)) (node (lf 1269787) (lf 140200551866543) (lf 123709890896033) (lf 1277959)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 15638257833) (lf 17046929534))) (node (node (node (lf 79791760533807327459983364) (lf 15033983072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 8117540287063797563540) (lf 2023603)) (node (lf 86321931657349) (lf 12416639157) (lf 68725718605909) (lf 1040481)) (node (lf 4228112407) (lf 1630403) (lf 15772475619) (lf 1695751)) (node (lf 1368103) (lf 1925327) (lf 16040943787) (lf 139649252048936))) (node (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450129) (lf 9076770979996205891734) (lf 1040503)) (node (lf 84023517438318590189256710) (lf 2072763) (lf 139103053717709) (lf 3244303)) (node (lf 10805813401) (lf 125907571875973) (lf 9003074085041038983332) (lf 92369177608216)) (node (lf 100617059360931) (lf 14832738445) (lf 15906676909) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 128104984289445) (lf 14027399313) (lf 16040960209)) (node (node (lf 11879456905) (lf 123159664394326) (lf 11879456905) (lf 11879456905)) (lf 29140413874196) (lf 119311441764553) (lf 17114833147)) (node (lf 119307280507029) (lf 11732696719070832476190) (lf 140202699579551) (lf 3342667)) (node (lf 29140078338083) (lf 3246987285079943315464) (lf 57731273498665) (lf 12483526714))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 11611185293) (lf 51132995625029) (lf 811091)) (node (lf 29138736029715) (lf 531458844581478422) (lf 14967087323) (lf 69826438225983)) (node (lf 120407060603027) (lf 1564857) (lf 1013431976714698912) (lf 11543085063)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 128108474212521) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 16912449603) (lf 110511187370117) (lf 110511187370117)) (lf 26941055115281) (lf 9003002018649834291348) (lf 1859795)) (node (lf 117108525670533) (lf 12416622761) (lf 12839366271999406669900) (lf 3227907)) (node (lf 14966595743) (lf 55530505183301) (lf 55531981545509) (lf 14362001415)) (node (lf 56628003282983) (lf 1679437) (lf 59930565189677) (lf 11543273516))) (node (node (node (lf 9961593105864873607174) (lf 14362992726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 48934106603593) (lf 8523800631)) (node (lf 118208171548823) (lf 1482925) (lf 9298154428528259072156) (lf 3277077)) (node (lf 10805780625) (lf 125908377182341) (lf 4353927054535982596134) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 647239) (lf 139104127590605) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225245ec37308a9 0x1e2a45fc893090e 0x21ba460c4870932 0x21b2461c89f0912) (w 0x230e4618487092e 0x231623286430575 0x7842bf86410571 0x23261b08444918f)) (q (w 0x232e417883b106a 0x23362db81f50455 0x233e35386a907b9 0x1ba2468c6d910e9) (w 0x18c2374c0010dd6 0x812469c42104ea 0x2356115822d031a 0x1ad246bc3db09fd))) (q (q (w 0x1cbc38d48d989a6 0x236e00083cb0dbe 0x237627184f107b9 0xa6a46fc0e70575) (w 0x10dc23d48e184f6 0x239613e829891c7 0x436fc6e10dbd 0x1b7439986f48dc3)) (q (w 0x158a473c00100fe 0x23ae2a388e98352 0xa6a476c4210a7d 0x6b414c48ef84fa) (w 0x23ce2fb856e91e3 0x235247ac683118d 0xcc4139808d00c6 0x65c14c48d585c6)))) (q (q (q (w 0x75c47cc22511ef 0x78415c48fb8572 0x23fe2ed86b491fb 0x24060ba81850119) (w 0xa62481c1b30531 0xc143d24905834a 0x5c40bf808c920f 0x1fc37586fa9213)) (q (w 0x15fc32082bc8dd7 0xbe43d246fb8d06 0x1cc437642f9905e 0x16603f80590de6) (w 0x1bb613981710695 0x188410581970add 0xd2a485c25b0c4a 0x2352484c2e11212))) (q (q (w 0x168c439490d865a 0x34421a8458921f 0x244e30f853e9223 0x21b248ac43108e1) (w 0x13941ee4917891a 0x7842bf491989e6 0x24760b084d09237 0x163a48fc43108e9)) (q (w 0x15ba490c5510b66 0x10c423b49238b7a 0x249e2768458924b 0x113632f844d0ae5) (w 0xf2c37a87330e31 0x9cc318492980fe 0x24b60c187ce9257 0x18b2497c5bb1015))))) (q (q (q (q (w 0x1d3400a493184e6 0x34400a4933905a 0x24de20d8542926b 0x24e63ae887b0119) (w 0xef249dc65f08a9 0x213c00a493d8836 0x12b40688130909f 0x25063448474927f)) (q (w 0x9bc4a1c41b0c65 0x109c22449458bee 0x24d422d49478902 0x24d6336865f0aaa) (w 0x7524a4c43308b1 0x252e116822b031a 0x8aa4a6c2650119 0xb2a4a7c26503e2))) (q (q (w 0x57404649518652 0xb2a125c24b02bb 0xb4a4a9c1ed0522 0x254419489558cae) (w 0x2324abc1f112a3 0x9ec14e4959864a 0xd541ab83ba92b7 0x1a2c366495d802a)) (q (w 0x166c2b2495f865a 0xa4416849618a8e 0x7ac113496383da 0x19b41b9857283d7) (w 0x259e35582ee92cb 0x1aea4b4c60f0d99 0x184c046496b8d3e 0x25be0fa822892db)))) (q (q (q (w 0x25c61f883ef0d75 0x25ce345833b059d 0x15b24bac5f30add 0x7c404649778aa2) (w 0x25ee19082ce92f3 0x25f6115818d0459 0x25fe19783310119 0x1a844c0c6a307b9)) (q (w 0x261620985429307 0xb3a4c3c65f08b1 0xc8c4ac4989866a 0x145434486ce8647) (w 0x262e34582ce92b3 0xf2a4c6c5c10455 0x15542b747198e32 0x264613e829c931f))) (q (q (w 0x15b24c9c3090ee9 0x94c115499586e6 0x26660be834a932f 0xaea4cdc3010ee9) (w 0x18c24cec67f0632 0x11224cfc61304ce 0x31c249829b0c86 0x268621384648927)) (q (w 0x26062f685f91301 0x268e1cb85b90725 0x2324d2c5470ac5 0x2324d3c0a3049a) (w 0x9a404649a9883e 0x1a7c4b449ab84ee 0x26b619686cc92d3 0x16344d7c6590d99)))))) (q (q (q (q (q (w 0x183c0fa858e9363 0x17c1ba83ba9367 0x26de06d845a936b 0x17ac4dcc5530ad9) (w 0x26f60c185429377 0x2324dfc5110d95 0x6144b649c181fa 0x17cc35d49c382ea)) (q (w 0x146436949c58cce 0x1a1c31889ab0662 0x3fc23a49c78c1e 0xe4a4e5c5171393) (w 0x233c2c686cb0a2a 0x15ca4e6c60f0d0e 0x273e33681cd06fe 0x15441b985b10ae5))) (q (q (w 0x274e1bc845493a3 0x33436d87310df9 0x73411440cd8002 0x9c4171834a8dfb) (w 0x13140a149d582fe 0x31c15040b18162 0xd2c28c89aa898b 0xb6c34586ab0d9e)) (q (w 0x1edc3d781830642 0x1ea439c86d50db2 0xe401d82bc93af 0x276e2d9822493b3) (w 0x164a47ec68311f9 0x154434683910b62 0x277e08082d093bb 0x15cc1f880290705)))) (q (q (q (w 0x273c0e682290ade 0x278e13e890493c3 0x279635a86390ac5 0x19642a988dd0d75) (w 0x127c22a48dd8cce 0x279e32d864906da 0x1c841e586e50e39 0x8460d382108dcb)) (q (w 0xb3238ec3790ae9 0x1704319472183da 0x27ae090822293d3 0x1a7c43288911301) (w 0x6cc49188b49303 0x24143eb8299032e 0xc3c3fa86590c92 0x9f43db89811247))) (q (q (w 0x27b6352869f1082 0xa724f7c1b31169 0x1a7c3db49f1818e 0x22d41b0856093e7) (w 0x22444c185db0bfe 0x23924fac69f10ca 0x31c22449f7832e 0x22d42d9856e93f3)) (q (w 0x1fd448281b30fae 0x23940cb8981061e 0x210413e86590c92 0x27cc40886a50d3e) (w 0x151c45a49818d3e 0x22444c185ff13ea 0x1684491869f10ca 0x9f443b89811172))))) (q (q (q (q (w 0x27cc40886a51082 0x16fc2b749238d3e 0x24140d987d7116a 0x26060cb86590c92) (w 0x23944c0830f0fe9 0x1a9434f884104fa 0x27d633c88b89303 0x1a7c4f989811021)) (q (w 0x22444c185f91246 0x46a491c69f10ca 0x18fc224498180a6 0x75c10549838aca) (w 0x27ee080847693e7 0x11124fec5470ac1 0x1c6c1e549ff884e 0x280633e88288e37))) (q (q (w 0xb42186c30d0f6d 0x16bc2b74105820a 0xdbc2dd856c9407 0x281e2138446940b) (w 0x248a504c1f50599 0x1152491c69f061a 0x12ac505c54307d2 0x1172506c65b0c92)) (q (w 0x196c32484550252 0x196c3248a0a8253 0x283e0d988e49417 0x1174508c0bd0535) (w 0x28360c18a0c9427 0x285622e80bd11dd 0x204250bc5470af9 0xc3634f89ed061a)))) (q (q (q (w 0x2324f6c6f500fd 0x1602131c26d04c6 0x1a1415d426d8716 0x190c2234a1981e2) (w 0x27f61b089fc9437 0x239a50ec1ad12b5 0xa6250fc0ed01d2 0x153c46d4a2184f6)) (q (w 0x18f435a4a238a9a 0x289e32882cc944b 0x115e22b864d08bd 0x19c4156866308b5) (w 0x11d41d7847a88bf 0xb3c129815c875f 0x10441d1415d85a2 0x28ae27d84589453))) (q (q (w 0xaf2516c65508a9 0x1c7c1e54a2f84f6 0x115c21884b48797 0x494036471f88ba) (w 0x148a092c09d004a 0x28c623b8479086e 0x1b324abc2d912ad 0x1632160c65d0582)) (q (w 0x1bc2519c6870c1e 0xd7422246f18e5e 0x28de034822a946b 0x251cc3130571) (w 0x118a36dc7310db6 0x8aa282c42d0a0a 0x28f613a8a3b80ce 0x186a2ebc5d7046d))))))) (q (q (q (q (q (q (w 0xa6a51fc5510aa6 0x125450dc0c71436 0x20b44674a4189a6 0x1d340464a438d56) (w 0x291e139834a948b 0x15445194a4985b2 0x293631b829a9497 0x148237ec0610df9)) (q (w 0x40407e86cf097e 0x1a2c16682d30cba 0xc440a6812a949f 0xb3c1a5828f0432) (w 0x7c404680fd02e2 0xcb434589d5149e 0xf4427e4a4f85c6 0x5dc52344fd8a02))) (q (q (w 0xb8c358843d09fa 0x53446f812a8a03 0xcbc198808d00c6 0x19f413d85010626) (w 0xa5c1718a4f1042 0x5dc44187650476 0x1406358843d09fa 0x13f417a89e31071)) (q (w 0x14043e786b1087a 0x52280ca410f1a 0x8b44be80fb039a 0x293e13880630256) (w 0x15c2528c42708cd 0x18c22b8c5770c96 0xe4a2bbc40b080a 0x28cc09a80a9075a)))) (q (q (q (w 0x235452780630aa2 0xcc4196832f011a 0x16f42bb82e30696 0xfc09543ad84e6) (w 0x53c1d688d58082 0x14021d6c2e3029a 0xf4c46b45018db2 0x2340a688d491af)) (q (w 0xc9c19783310622 0x1dd246ac2e30696 0x293e30583dd09ca 0x1cd4467897f0da2) (w 0x105c29588d50f02 0xa5c20284210a6e 0xc4229bc2730d62 0x294e35588cf09e6))) (q (q (w 0x1b4636986510da1 0x16f414c81b30f1d 0xfd430583dc8da7 0x18c41fa8a4e94ab) (w 0x1df413d86d30c66 0x14dc13987810f0e 0x18c05446d38476 0x18bc1d68602949f)) (q (w 0x235420583d7109a 0xc44279814f149e 0x60c171834b064e 0xa5c13985370da6) (w 0x1404520823b0d62 0x14643b0808c875b 0x12042a084090a2a 0xfc099453788fa))))) (q (q (q (q (w 0x102428c808d0082 0x25fc36746d38a82 0x23560808132909b 0x295e19c833b0119) (w 0xb740c1832d148d 0x2536138894c94b3 0x296e29685190696 0xb6452d8a530d9d)) (q (w 0x1e0439a8787065a 0xa5c1d6868b14b2 0x1404520823b0d62 0xf742798774875b) (w 0x12fc52986cd0c16 0x1e0411d86b1052e 0x278c3bf4a598f0e 0xcb452c86cf0d56))) (q (q (w 0xeb42808a410eee 0x1c11b4a598d16 0x2c4072828f05de 0x534057831111ae) (w 0x1b4c04f81350266 0x14ac2948519049a 0xd2c34586cf0d9a 0x2c619682db0306)) (q (w 0xa5c529874f1355 0x1b4211bc23b0d62 0x3f411b840b0812 0xd2c058865d059e) (w 0xa5c0c182db065a 0x1a2c11d843d0d62 0x2882058c50114b2 0x1141de4237834a)))) (q (q (q (w 0x150428c89ab007e 0x1d4a126c183095e 0x1b42369c73d0b5a 0x26ac52cc97f0a32) (w 0x9dc12686d314b7 0x21a252ec5990c62 0x1f242a085ad095e 0x29760c18a5d0812)) (q (w 0x1b4c52fc97f0da1 0x1014210841b0a56 0x243c3e246d394ba 0xd541ab83b4921f) (w 0x1e4420d89c694bb 0x1e1c2d685a30f06 0x29862cc87770e6a 0x1ad417a86991059))) (q (q (w 0x176c1fa84ff07ba 0x9342a08633097e 0x134c358841b095e 0x298e305840b0306) (w 0x243c2d685a10fa5 0x1b4c3078a63121f 0x1b4e21e859914c2 0x29863e189190f2d)) (q (w 0x298e40982f50f39 0x29960d289e31442 0x299e205860b14c2 0x297e210852b14bd) (w 0x29843e885eb0c56 0x241448187c90e7a 0x18ac29586d094d3 0x1ad440985db064e)))))) (q (q (q (q (q (w 0x29a431e827b04fa 0xbd44094a6989a6 0x29ae3de879d13c6 0x14ac28c89ab0c5d) (w 0x1efc34c82e894db 0x29b43688313064e 0x17ac2a985d9045e 0x1f2439e8a610d4e)) (q (w 0x9ec5354a6f920a 0x299c53485c314de 0x271c20b89cc94cf 0x28cc0218357080e) (w 0x1a1c2d785510b1e 0x297c4e349cd8c1e 0x1142ca4a5f8c1e 0x180c3154a698086))) (q (q (w 0x297c1e6840507ae 0x29be307868714d2 0x29c60d981a50fa1 0x208c2f18a250531) (w 0x299c4e68a711442 0x101c5194a6789a6 0x29a45378a5f0aa2 0x297e343860f0b6a)) (q (w 0x2224368831311f9 0x102c204881b0f92 0x18cc25f8a5494d3 0x12bc12685410c62) (w 0x1ddc3e1892d0b76 0x149c0d28a710f92 0x9f4531424d8836 0x93414c892d84f6)))) (q (q (q (w 0x2c41d68a4114ce 0xd741da40b18a02 0x1074467884c849b 0x1a2428a854107d6) (w 0xcac194808c875b 0xfbc1f583b48a03 0x233e33b89f4909b 0x130626084bf08e1)) (q (w 0x13f2072c03101c9 0xf724fac1770306 0x18c431983f50b9e 0x298e17a87b694ab) (w 0xa6413e8a679082 0x293a537c6d5034a 0xc44046814f0842 0x60c19083290656))) (q (q (w 0x237c0974a7384e6 0x13940a68a550a6a 0xd2c18988651122 0x1da46fc8290306) (w 0x293c11683f7005a 0xc4419180630842 0x9cc1a58a7311be 0x22443b9818305c6)) (q (w 0x27bc14c48df8d62 0x19f413d88df0b7a 0x9cc1a58a731052 0x60c53787d705c6) (w 0x22bc44887730f2a 0x1ac414b86d90daa 0x3f44bc48df8476 0x29524bcc2cf059a))))) (q (q (q (q (w 0x2c446f49ef89ca 0x75c51c40b19482 0x28e607d847491bf 0x110e31f84430ac9) (w 0x1112520c1ad0539 0x11c2537c4270902 0xc1427e4a738722 0x1ac42dd894514eb)) (q (w 0x9ec4784a77887a 0x25fc30986d094f3 0x29ee29681851202 0x1f321d6c4a30759) (w 0x1eb253ec5c114f2 0x27be20d8a7d13de 0x29f630585ef0c5d 0x29542e08a7914c1))) (q (q (w 0x12bc3ba4a7f8836 0x29fc25f84e50a82 0xeb44f78a07018e 0x27be53d84d30836) (w 0x29f44f783050f45 0x1ea24f7c26f0836 0x246439c4a7f860a 0x29f453f89ef0e9e)) (q (w 0x1ec24f7c26f0836 0x27bc42d88871232 0x9bc20d8a7d14ee 0x29ec1d687ac93df) (w 0x9bc20d8a7d1232 0x1cd44fa853694ef 0x125421e80810112 0x150428a88528a6f)))) (q (q (q (w 0x14dc20d8a7b14ee 0x106c4f7847d0902 0x1eda29bc6b114fe 0x29d436a8537060a) (w 0x269229bc43d0d62 0x176c3dc87ef035a 0x18bc2cc85c10b76 0x27be3f387e114aa)) (q (w 0x182c4f7827714b5 0x1d043f084e51232 0x1fc43cc841b0fce 0x14dc3fa87ed14be) (w 0x1b5436c80b10d62 0x29f448c879c8a6f 0x206c410826f0836 0x14dc3ed8829102a))) (q (q (w 0x14de05886d90daa 0x27be2da860f0c61 0x296e41689190f3d 0x29521c3c355070d) (w 0x9ec15c4a5594ba 0x19ec33e881e94bb 0x123c240889e94bf 0x29fe13d88fc94ef)) (q (w 0x29d6358843d14e9 0x1e32540c1ad0fdd 0x2802541c48f092a 0x183c4d84a018cee) (w 0xf341ea84fe9363 0x11cc32a8478950b 0x20b41d6883688e7 0x185436643ad8e9a)))))))) (q (q (q (q (q (q (q (w 0x1bcc398870688f3 0x1244247886e8de7 0x1bce379807e8e0f 0x1fb2398c60f0c59) (w 0x20b653a80b10db2 0x238253ac3270da1 0x23fc3174a87818e 0x18ec34c88ca9513)) (q (w 0x176c2fb88cb8d6a 0x2a2e24884d3087a 0x23f4095806314c1 0x2f406387b30eea) (w 0x183c15d829b01ce 0x25fc19f84210c5e 0x29ec13d867d0626 0x83c04c83a2867f))) (q (q (w 0x1fc07b80510716 0x1c0418a8317057a 0x1ccc47e81e10dea 0x44e686dd0f66) (w 0x1e5c53c819b0f62 0x1e9c3ba82e30da6 0x32406080c70f42 0x19f44ec82990536)) (q (w 0xcfc1a5849104f6 0x296c1378a7b1516 0x1ac421e88d7150a 0xbcc3d287b70e72) (w 0x14dc36a83050f3a 0x17ac465433f905a 0x108431746d38bb6 0x29b4368897f04ee)))) (q (q (q (w 0x1b543fa860b0da6 0x1d04269843d05ea 0x246429b87e30922 0x2c419f87e70fc2) (w 0x2c419f8799105a 0x14de30586cc867f 0x2912369c0690269 0x184c31746f59066)) (q (w 0x232e36a87b6905b 0x27d416d834b065a 0x23ba46bc6b1087a 0x1e5442089cd818e) (w 0x27d6190832d0daa 0xb32522c65d059d 0x1a2c16a4a618cba 0x2a2e02080430ee6))) (q (q (w 0x130e26184bf0d9d 0x1e2a50dca1b0ee9 0x120424a85410a2a 0x134c50d4a8d88fa) (w 0x130c27f83eb151a 0x27d427e88cb0d16 0x286e358843d11ae 0x240412a83470599)) (q (w 0x1b44367865d1516 0x286c29688cb0d16 0x13f446b89f50daa 0x13f6358843d150a) (w 0xb3a46bc65d0d9d 0x13f24fac691020e 0x13f619f830504de 0xcb450dc6d50fe9))))) (q (q (q (q (w 0x294c29b8918950b 0x1b643fa87ed0d16 0x1f8435882970daa 0xfbc2ba45378fce) (w 0x14de54285369233 0x4d41fb802b00ed 0x1e62015c063149e 0x2c419f84fd0a6e)) (q (w 0x436f87048163 0x128c29d41398272 0xa7219fc5150836 0x19042b144fd8c82) (w 0x1b7e32c858e8a6f 0x92a382c0c70535 0xd842b340a38146 0x294e1b0839c8497))) (q (q (w 0x2542c1e10419 0x191c2ba46dd8dba 0x3c415e4a8d8ca6 0x109c0788464951f) (w 0x1a341c8858c9523 0x2a5628a853c9527 0x2a5e41e85a1105d 0xd2a54cc5470afd)) (q (w 0xfc0924a9b865a 0x94612885d6824b 0xe52038c03f00e1 0x10c101439586ae) (w 0x175e205861a8407 0xe5a1c9c3570725 0x1024290439786ae 0x149620485248a43)))) (q (q (q (w 0xe021c2c3550709 0x1024291438186aa 0x186e53b88be8a47 0x7fa102c0430409) (w 0x10c10041ff8086 0x42602081088403 0x42a086c0410219 0x1014211410b8082)) (q (w 0x1b601f806c8847 0x1ba035c03f00d5 0xd541c1406f807e 0x22fe33689d08707) (w 0x28fa4d3c40b134d 0xe407b49d18816 0xe3601e838c81ef 0x15201ec03d071d))) (q (q (w 0xdc02b4055806e 0xda61a6836880af 0x181a1b5c34d06d5 0xec0f4438f8806) (w 0x79e01d81e683d3 0x253a303c5bb1289 0xa0c4ce494585b2 0x26761ab89a2929f)) (q (w 0x26d24d1c59b1349 0x195c16049a5895a 0x26d64198a5a8583 0x1bb251ec5c11479) (w 0xd6c46e46ed85c6 0x282e2758a0a91bb 0x2a42506c4eb1419 0xdc02c44838906)))))) (q (q (q (q (q (w 0x1662cf88ea806f 0x281a475c35b1269 0xd4c51149358902 0x278600489e0940f) (w 0x295250fc039143d 0xb744bc4a238aee 0x28fe2048a6c92f3 0x2371c6e30001)) (q (w 0x1bdc03f40018dce 0x1fe37c807e8dcf 0x1c6236ec7330db9 0x1cbc38a46f78e66) (w 0x1b8e39486e28df3 0x1fa000c7230001 0xd6c00a407f8e46 0xd561aa801486b7))) (q (q (w 0x521e7c3cf0029 0xd5c00a435986b2 0xf661ec801486af 0x5238ac84b0029) (w 0x1f8400a4719908a 0x1ca63e180148e47 0x52397c8650029 0x1e8c00a473390b6)) (q (w 0x1f0e42e80148f47 0x523f0c8530029 0x205400a47fd8ffa 0x1e063c08014902b) (w 0x52422c8610029 0x441ee401590ae 0x2600483dc8023 0xf72009c01307b9)))) (q (q (q (w 0xd3c1c643dd8e9e 0xf61a7803c871b 0xf21c6c3ff0719 0x101c1ca403d87fe) (w 0xe4e2038392872b 0xd5a1cbc407072d 0x1d6438a4357808a 0xf763ad83dc8e2b)) (q (w 0x1c623a7c4071339 0x1d0439147198ea6 0x1ca639e87288e47 0x1cca397c7730e5d) (w 0x1ce43d147338ed2 0x1d663b587c28e73 0x213a3adc7610fc1 0x1d143fe475d8eba))) (q (q (w 0x1e8e3a488148ec3 0x21123c0c7350f01 0x1d9400a47c38ede 0x120e3428482802b) (w 0x24321d6c8330759 0x443ae47e1865e 0x164432985948ffb 0x165613d82ba8b23)) (q (w 0x20563cb81ad0f61 0x2116327866308b9 0x212e324865b08b5 0x2a2427c66d0ae9) (w 0x7ec397485380b6 0x117242bc677119e 0x1b8242dc3f507e2 0x22f242ec27f0502))))) (q (q (q (q (w 0x107c05448618cda 0xcd44b3486580ca 0x154c33248bd851e 0x1a341ca490d8cda) (w 0x1e0a4b3c47308ea 0x1e2a4cec499092e 0x1e0a52ac4890936 0x21da48bca55122e)) (q (w 0x1e3252ac7950936 0x2306460889f091a 0x296e43484971105 0x18ca4c3c64b130d) (w 0x196c22c4a6d8842 0x16a43e74a778c92 0x18542c64a919152 0x19fc15c4a9d8d0e))) (q (q (w 0x15bc1f883828cff 0x6641064a9f8ae6 0x76450f4aa183b2 0x4c3fe4aa383ba) (w 0x4c00887388ffb 0x4c0088932954b 0x4400987229267 0x440048760954f)) (q (w 0x443994aa98026 0x2a9e0048aa69557 0x46a556c7e70bf2 0x24a20b5c04d02d6) (w 0x24ca283c5070a1a 0x13641e5450d8012 0xd842b244d589aa 0x24ce1ae856489b3)))) (q (q (q (w 0x1e8a557c0b70cc9 0x206c00980090022 0x2aa64018aa89563 0x2ace2a3859f0ac5) (w 0x2a0255ac4170c65 0x245524a81834a 0x1ff600487fc954b 0x82c2a281d70b1d)) (q (w 0x443944ab78ac6 0x2ae63e480090026 0x2aee1a883530c89 0x19920b6c6f302d9) (w 0x16021adc35906b6 0x14c10646f38a9e 0x82c00d820e957b 0x6760ce85628037))) (q (q (w 0x1ec255fc67d0fed 0x17cc3f74ac18be6 0x2b1620d853e9587 0x1e6a563c67b1341) (w 0x17cc4054ac98612 0x4c0048aaa9597 0x2aae2f988870bf2 0x1f0a3fec87b0ff9)) (q (w 0x223400980090022 0xb5c19682cc959b 0x22ca567c68b0512 0xc043da4ad18cde) (w 0x145429f4ad3901e 0xae455182ba95ab 0x6640ec820a9547 0x1b84024821095af))))))) (q (q (q (q (q (q (w 0x10dc332421195ae 0x2b66196895895af 0x1d1a0cec54b0339 0xd3422249d993b2) (w 0xa343d1435186a2 0x2b6e02983a28f47 0x2b7618082ff0f31 0x137a4c5c32d1315)) (q (w 0x126c43544df8dca 0x2b7e21484448dcb 0x98208dc0950235 0xa0c47e42618e1a) (w 0x2b8618087aa8e1b 0x1a3c2ac81fb0b1d 0x152c3704ae38b6a 0x1a9c365454b8e36))) (q (q (w 0x18fc2c04ae58c16 0x914121820a95cf 0x2ba618087a68487 0x23a2575c3050fb1) (w 0xc043cf4aed8a92 0x2bc6326856c95df 0x2bce4f183050fd1 0x2bd62fa85eb0a19)) (q (w 0xc5618b83150dcd 0x111218bcaeb0f35 0x16ac575c5610c7e 0x11bc3684af786c2) (w 0x2bee12a81fe95f3 0x2be257ec5e311d1 0x1b3257cca4b0c1e 0x197c22d46178c2e)))) (q (q (q (w 0x145448a4aff8c96 0xdcc57f85729603 0x3c415f4b038cda 0xa1414386dc960b) (w 0x3bc07588e6850b 0xa44149835481d7 0x10b421788da81df 0x2bb62ef8aec960f)) (q (w 0xb3416781fd1381 0x14f24e0c2db0a02 0x432584c4e10a22 0xcc1c24b0b816a) (w 0x195c4e54b0d88b2 0x106c1df49cb8cc6 0x13f40d68564961f 0xa3c4bd44fd835a))) (q (q (w 0x2c4620a83fa92f7 0x2c4e36e87130719 0x1b8c0ab870301ed 0x50a381c2bd0572) (w 0x209a0a1c2ef05ea 0xd52177c8130d32 0x12b422d4b1586fe 0x25d62de8974962f)) (q (w 0x2c5258cc5510b25 0xab422f828d0516 0x117e0188572851b 0x1c4227ec0c709f9) (w 0xe2c2be4b158dd2 0x2c7601a83829637 0x26da559c1ad1565 0x155c3324b1f86ea))))) (q (q (q (q (w 0x2c8e31f857c9643 0x10c422a4b2588c6 0x2ca62138462964f 0x15b2595c35d0ad9) (w 0x59c4fa4b1d963a 0x11cc23b8a310cc6 0x59405781089463 0x165a596c47708e2)) (q (w 0x26be343860f135e 0xa4434781fb05a9 0x2cc646b82ce965f 0x1162599c35d0ac1) (w 0xc41144b35817a 0xd7422e4b37804a 0x2cee57787f89673 0x13f259ec1ad0acd))) (q (q (w 0x57c59844fd86c2 0x5944b94b3182b6 0x18944d686d10cba 0xa624d6c32d1356) (w 0x13ac5214b3f8a6e 0x217405f829a9683 0x2d0e4f686e70dba 0x14325a2c65508b5)) (q (w 0xe2c5284b478bfa 0x2d2e34180f11693 0x11aa5a6c64308cd 0x11ae0788a190c86) (w 0xe2c23386430579 0x2d3e34180f10916 0x239a5a8c209022d 0x24020eec1dd03b2)))) (q (q (q (w 0x178c3ee48e7865e 0xd2c4e186d096a7 0x69418287dc9387 0x1efc2628b558f3e) (w 0x124a5abc7f90b7a 0x1fe45ab883b06c2 0xc143cf449395de 0x2d5414c4aef8fba)) (q (w 0x204c3fc87bf04f6 0x2d5616d82e105c6 0x4ac0ee80630f7d 0x3d405580bd0192) (w 0x2b1c52e829b01ce 0x23b456a8503106e 0x20ac41880b104f6 0x108404783130e96))) (q (q (w 0x1d34419834b12fe 0x210454d88130cfa 0x1b6441c81830daa 0x124c3bf8b551676) (w 0x189452c44938922 0x2b12312c2771356 0x182c3098901136a 0x20cc3a686d114b3)) (q (w 0x77c0d780ea9677 0x2b1c2bf819d1346 0xd2c0478b550efe 0x18143098901011a) (w 0x16643a5882b1062 0x19e43a688330c4a 0x2d1a075c4810a8e 0x1f720cec83314fa)))))) (q (q (q (q (q (w 0x77e317819d15fa 0x144428a883701d6 0x166459d85030a32 0x20f42a385c10f7e) (w 0x16ec41d841b13de 0x21043128493105e 0x20cc36c88390daa 0x1b240ef40eb8e9a)) (q (w 0x210436c88390a22 0x2c143bf41df8daa 0x23b42a083ad095e 0x204c48081e103be) (w 0xc4c196832f12fe 0x20ec33c854701d6 0x27bc2dd87bf107a 0x124c41785c10836))) (q (q (w 0x20cc3a685990c4a 0x1b5442086d91072 0x106c52c863081d7 0x1b6441c88330e9a) (w 0x77e07586d51082 0xeb648489590965 0x2404249c9b50a7d 0x1d34318860b0c26)) (q (w 0x210436c88391066 0xb8c3df457f8daa 0x2d2c2c1877f03c2 0x20f454b88130716) (w 0x183c33a868b106e 0x1b4436789590c0a 0x105c4bf8a431386 0x20bc248857f0842)))) (q (q (q (w 0x20e4419874d03be 0x3ac36a88410db2 0x20f454b89fc83bf 0x1b342f586871076) (w 0x290c28686130c5a 0x108420b897f011a 0x15fe41788330e9a 0x20f4484c38b08c5)) (q (w 0x1d34417857f138e 0x144428c85031066 0x20dc21384810cf6 0x2bf43df457f8a2a) (w 0x19c2cd89fd8a8e 0xfc42fa83b91076 0x674286808d0fba 0x20f41cb860b0c26))) (q (q (w 0x106c4f786310c66 0x146428885150afe 0x20e4419874d03be 0x3ac36a88410db2) (w 0x15f431c86b481d7 0x182c313849283bf 0x25fc0ba85190da2 0x1d3407582771356)) (q (w 0x210436c88391066 0x29ec29d40eb8daa 0x24541ca841b0a82 0x15fe3448515093a) (w 0x1f742cc85c113f9 0x17ac0ce8a231076 0x182c28c8a3f1356 0x138453d850d0a82))))) (q (q (q (q (w 0x20cc36a884109d6 0x3ac41a84a90e9a 0x27f636c88390836 0x1efc41d80590fb9) (w 0x18bc2e085bb033a 0x24044d586130c62 0x14ec2a185190a22 0x20d4254841b13fa)) (q (w 0x20e436a884101d6 0x27f63a688330db2 0xe8c137840d0c61 0x2bf42c082090fba) (w 0x156c2a389a30b86 0x15e454b882f0cf2 0x239c29f4a59840e 0x239e28884e10da2))) (q (q (w 0x18ba57ac83315e9 0x239c57a862b0c4a 0x28b257ac8330e9a 0x1b44366852b0a5e) (w 0xe744bf8a4306ba 0x2bd42068421082e 0x2a5c52c883b0cda 0x20dc417838b0912)) (q (w 0x1b5442085790afe 0x1d3441986d91072 0xcb446b82d494b3 0x204c28180e70d16) (w 0x75c0f0846308ce 0x18142be85830c7e 0x122454b867914b2 0x15fc41b882f0716)))) (q (q (q (w 0x20e436a88410af2 0x235e3a688330db2 0x103430f8b2b0739 0x140c33685bd0a7e) (w 0x151c26984631076 0x77c48085450c7e 0x19e430286130afa 0x20bc1c58489152e)) (q (w 0x21042bc857f106e 0x20cc36c88390daa 0x27f446b87bf0e9a 0x28620efc0eb106a) (w 0x12ac35a877f0c7a 0x1084476854109a6 0xcbc4bf88131202 0x1d343688313065a))) (q (q (w 0x210436c88391066 0x18f607588350daa 0xad423580dd0efd 0x1c2c33881e708ba) (w 0x6240d986dd0ff2 0x268c3ee835d06c6 0x18bc41d819d0ac2 0x9cc3a5882b15ea)) (q (w 0x10bc21284690f7e 0x18fc2be8581048a 0x122433c838b08c6 0x20cc2bc857f106e) (w 0x191c22a446b8e9a 0x25fc521835d0d9a 0x108420b852f073a 0x1ad4269846b081a))))))))) (q (q (q (q (q (q (q (q (w 0x144423184250c76 0x235c0ef863d0a06 0xe2c2448a970cf2 0x15fc41b89fd105e) (w 0x210407588350af2 0x20cc36c88390daa 0x75c10641df8e9a 0x26bc02981a908d7)) (q (w 0x20bc1c987bf0fba 0x16642db883b033a 0x271c57a862f13de 0x28344d584170efe) (w 0x146428885151486 0x20cc3a686d10d9a 0xae22bfc6870c1e 0x3d4320836303ba))) (q (q (w 0x23142b1856701e6 0x140c28a88370912 0x19f43a5882b1062 0x23b45a086ca83bb) (w 0x1efc3ee81a903ba 0x16dc41d819d105e 0x2bd431789ef0b32 0x23c21089c711ce)) (q (w 0x25fc40989ab1202 0xc4c1968331065e 0x20f430786870afe 0x1d34075883503be) (w 0x210436c88391066 0x138428640eb8daa 0x2d4a0cec83309d6 0x1efc2de883b05fe)))) (q (q (q (w 0x20d405887f9118e 0x1b2441e88ed033a 0x1664302860b0c1e 0x1084536867d0c5e) (w 0x25fc40989ab1202 0xc4c1968331065e 0x7762ed88330e9a 0x270c48085331059)) (q (w 0x14cc36841df8696 0xbfe48086130c5e 0x14342f182330fb9 0x86c288883b04b2) (w 0x18b436884170b7a 0x176c41986130c5e 0x108428c808c8467 0x19122bfc62f0da2))) (q (q (w 0x6dc0d185dd160e 0x16f414c883b0aba 0x143441b8a6d07be 0x14642888515011a) (w 0x1acc3a5882b1062 0xb7c3fc827b0cfa 0x15fc30582d91026 0x77413981df0466)) (q (w 0x1b6441c80eb0bb6 0x1b54420874d1066 0xbfc4da88ec8347 0x6de3a6883304e6) (w 0x13421efc6230925 0x26d432a855d827a 0x290c28686cf0f3e 0x2341ef8633082e))))) (q (q (q (q (w 0x15fc30581a3036e 0x9cc0ef82ff0466 0x7742ed88330e9a 0x20e436a884101d6) (w 0x7842c141a38db2 0x20dc345838b1026 0x20bc52189590d9e 0x1814419841b082e)) (q (w 0x183c41e85a30cf2 0x246452141b78da2 0xeb415482a50cb2 0x2c459d87f90b86) (w 0x14fc2a0819d106a 0x184c30781b70c66 0x77c3df86d10c16 0x6763a6883305fe))) (q (q (w 0x183c41e838b1649 0x77e244867b0c0a 0x784119cae708c5 0x1a2c41e88130716) (w 0x105c52186cd0d0e 0x20cc24481df0c5e 0x178c57741df8cf6 0x77c41785bb1076)) (q (w 0x18b20efc5db0b32 0x20dc0ef8a6d12da 0x67428185190a2a 0x7742ed88330e9a) (w 0x182c249419d8f7e 0x5d428c86d1036e 0x68c3df819d1356 0x3ac0ee88330e9a)))) (q (q (q (w 0x1b6441c86d51082 0x1b2c0b386cc81d7 0x26520cec60f0d0e 0x145436541a38cda) (w 0x7762d78a4a836f 0x77e4f7819d1351 0x25d2152c16f0119 0xe2459442a98cce)) (q (w 0x18242ab858e85ff 0x18242ab8a92875b 0xa960bd82a487bf 0x1544249c6670ad9) (w 0x1a1c4b445dd8b5e 0x18ee24884488c47 0x18f616e80fd0265 0x1b32359c2dd12dd))) (q (q (w 0x77a3a5c619065e 0x1a1c4b489ab065e 0x257a0efc69f033a 0x1a3c4e0474d8c16) (w 0x1d2e343874a905b 0x40434884a11249 0x23407e82d2918b 0xb8c13882650a02)) (q (w 0x15262a4854a85a7 0x1126224863f0ac1 0x178c2a5c1b3167d 0x235e5a882bc918f) (w 0xd6a473c4a9126d 0x4400483dd052a 0x24660d287bc852b 0x24de008800901c5)))))) (q (q (q (q (q (w 0x238a14ac0130529 0x1d6c1ab80410d12 0x1a2456b48e387b2 0x255416549698d52) (w 0x1ea63d48aa48597 0x7340df83570b25 0xa4c08249558aa2 0x89404f8228820b)) (q (w 0x13f62d584fc92db 0xe1a4b7c29106ad 0x161c1ca49758052 0x4bc01281328b0f) (w 0x26a60378132932b 0x26d628886a90d9d 0x8b2493c49d124d 0x173c2eb49c180ce))) (q (q (w 0x102c20486ca9387 0xcbc30986cc938f 0xd2c0f882a493fb 0xd52506c32d059a) (w 0x290e22c845501aa 0x8b2525c3910775 0x29b60308a59839a 0x117254bcae708cd)) (q (w 0x2a964e780df0cbe 0x8aa390c2910e41 0xb3256bc225004e 0xb4219cc1f10672) (w 0xe12573c0410086 0x2bbe22d845907de 0x154c27c84e90011 0x2a964e7837f154a)))) (q (q (q (w 0x2bd63ce83050fb5 0x108a583c2930215 0x18b431883ed014a 0xd7c1b188da964b) (w 0x104620883a486c7 0x9b62ce854704d9 0x8b22e6c2310b99 0xb3202dc27100b6)) (q (w 0xcce14781f10666 0x2cae4b6806d0451 0x2cee28089f50119 0x2d06042806d1289) (w 0x8921c9c0450725 0x7c41328b41004e 0xd741ce4b41928a 0x2c662d98b18968f))) (q (q (w 0x26e61b985bf1371 0xb3237ec5bf0df9 0x2c625a8c321051e 0x15ba5a9c1f50d1e) (w 0x119a5aac6530c8e 0x443974b239646 0x4a5abc8910026 0x2d3a5acc4e109d6)) (q (w 0xdcc22d4b4f83c2 0x2d76050806a96b7 0x13662a3859d09b1 0x1676448800916ad) (w 0x194c12782570bb1 0x1141ca424f8ca2 0xe5e0228396872b 0x161a3a7c0450e9d))))) (q (q (q (q (w 0x20cc28645878086 0x2a9e3f38aa68a1b 0x2b0a54ec5571539 0x2b7418b4ac38bf6) (w 0x272e25289ca862f 0xf7a2eec5f30bb9 0x1a4408243df8b6a 0x215e42b8a00820b)) (q (w 0x2b1a556c5fb1559 0x17d45024ac78902 0x280e2a88a02940b 0x6da4fdc69113f5) (w 0x1a2c19c41b78d12 0x249e33489268673 0x26e2536c5bf14d9 0x1a1c4d849b98cda))) (q (q (w 0xcee19d8b309363 0x2d02598c47f1695 0x19b45524b4185b2 0x25562d98954954b) (w 0x57237ec6fd13c1 0x19b4146415d95ce 0x27862d78af8851b 0x2c8a521c6711485)) (q (w 0x10042834af98d02 0x2c163428b048a0f 0x28321b1c34d06c5 0x102c2c84a0d8d16) (w 0x10c44934b23880e 0xcee345833a924f 0x28324d6c68b1359 0x18c0954a0d85b2)))) (q (q (q (w 0x6cc3fa4b4b85c6 0x19a427386ba96af 0x2bfc2b64b5f861a 0x197c5784aff8cda) (w 0x17bc30485d895e3 0x17bc5664235846a 0xb6c1674b618bfa 0x17d42f58acc96c7)) (q (w 0x257c3a581fe96cb 0x16442c686590ab2 0x66c370474b8d0e 0x14c08c4b678356) (w 0x2dae2cf8afc96d3 0x2ac251cc4391471 0x13a45584b6d8bda 0x17ac2b74b6f89f2))) (q (q (w 0x264605e899096e3 0x1e8a5b9c6590d9d 0x183c36847a38516 0x2dde30586d096eb) (w 0x117438f85bb15e1 0xfb4316471f8cda 0x1aac4fe4af18c62 0x2dee32e89fc96f3)) (q (w 0x4b2223c0c7088d 0xc6433f4b7d80de 0x1460288a288cff 0x2862514c0f116d1) (w 0x180438e4b6984f6 0x1b7238ec1c10c03 0xae21a8c3510182 0xe4a5bfc6410c6a))))))) (q (q (q (q (q (q (w 0x18dc15b4b818a2a 0x13d429f42b7857e 0xa0c33f42bf82fa 0xa1c07482bc8cff) (w 0x10242058a7481d3 0x16f4139857694eb 0x2e0e0d989a28aef 0x1ea25c2c9a31111)) (q (w 0xbf43d442bf857e 0x2e1e1ea83d7079a 0x200a5c4c69f138d 0x2e1c4198303141e) (w 0xf342bb88870c06 0xa322bbc7e707ae 0x15dc3e44b8781ba 0x2e2e05582bc8aef))) (q (q (w 0x22445c6c32d0da1 0x2e3e204840b0daa 0xd0c34c88d90a7d 0x220c17986d11066) (w 0x102c36a86d91122 0x2d842ed84050812 0x15de2bb83d50bf6 0xcb440d828314d1)) (q (w 0x77453a86d11066 0x102420586d51122 0x17cc4468207080e 0x27cc59148d98aee) (w 0x6a45c288870b52 0x18c412d826f0fce 0x221c2ed84050816 0x2c8e0f0867e93e7)))) (q (q (q (w 0x23662bb88d913e5 0x27ce204840b1719 0x29d453482831065 0xc2c3d44a699036) (w 0x200c1ea83d7079a 0xc2e44388891566 0x5a443f8a290f0d 0x14fc24e84ab08fa)) (q (w 0x5a620284090a76 0xae432c81d70b2d 0x20cc18989c70506 0x224453a86d10d0e) (w 0x1024205830b0daa 0x2e3c40d867d080e 0x22341eb83cd0c06 0x29a2185c5db0aee))) (q (q (w 0x5a24e3cb890d0e 0x1b5c441416989da 0x92c0b4887a9453 0x16d45c24169910e) (w 0x2244514816910d2 0x1664103881b138e 0x21fa0b4c8870352 0x141c3c38463118a)) (q (w 0x97412f80530736 0x165c0eb820b041a 0x159c2a2863f06be 0x220c52d8aed11d2) (w 0x21243ab84070816 0x19dc125887b0d1e 0x16d415f81a910d2 0x27cc44880591112))))) (q (q (q (q (w 0xf341858aad02d2 0xf541eb84050812 0x23642cc85770bb6 0x29a44484169910e) (w 0x16bc44686d5171e 0x81c46c81690be6 0xc043d441698aee 0xafe1ea83d7079a)) (q (w 0xbd43f389e31065 0xafc3d48803060a 0xafe1ea83d7079a 0x18ba185c2830571) (w 0x102c15f87c904e6 0xada0b4c169080a 0x196c23d42bf83c2 0xf560738468879b))) (q (q (w 0x70c0e8843506b1 0x10161ae856687af 0x1ba2203c4a1170d 0x1ea2204c0bf0186) (w 0x102e27d84e709ee 0x1ed427c84e91599 0xdcc22b44fb9136 0x2b0c2fb87f28a0f)) (q (w 0x116401980ee8aef 0x16d420d83b48eaf 0x6b431b89f08f0f 0x15b41ae83a48f93) (w 0x200e24f88608fcf 0x8d240dc0bd0539 0x116211ac5570d5a 0x199240dc6371036)))) (q (q (q (w 0x29c11548338992 0x1bf459548498142 0x1162434c55112aa 0x21a243dc4550066) (w 0xa41c248698b66 0x21fe4aa89da870b 0x292a441c35d08ad 0x232030c06106e2)) (q (w 0x5a43f0408d82d2 0xc8e0b4832286e3 0x23723f0c1691201 0x5a44d5488782d2) (w 0x5760b4815c9113 0x25e2131c16904c5 0x5a453d488d82d2 0x23660b4897e9123))) (q (q (w 0x28a46ec16914ad 0x5a428040a382d2 0x4e0b480128a03 0x22008c1690021) (w 0x5a44a6400982d2 0x20b60b4882c9203 0xa920efc16903bd 0x5a42bf42a582d2)) (q (w 0x18960b486248aff 0x28c24a6c1691359 0x5a4506495582d2 0x25fe0b48aa492f3) (w 0xa524d5c1691675 0x5a449b429582d2 0xb4e0b482d2926f 0x200a0b4c16916b1)))))) (q (q (q (q (q (w 0x26b627788038862 0x71e0e3855111e5 0x23ce5388a810f71 0x7fa4e3c60f0b1d) (w 0x55c08c41ff831a 0x225427a87aa93b7 0x22d427e889c93e7 0x10c1654a0d8fae)) (q (w 0x28c60638a4c9453 0x226a514c0411451 0x21da525c8b309fa 0x292c43a4a0d941a) (w 0xe542384a4b8faa 0x296e309808c94af 0x116020804508ed 0x2272534c6371481))) (q (q (w 0x4c38c4a758e0a 0x2a9647888a894f7 0x2b0e30785b50c55 0x2cee1c981dd1145) (w 0x14f4057814701c5 0x13b4493894110f6 0x51e28a8431093a 0x51a5acc60f1131)) (q (w 0x128c53941478cd2 0x2626147898894e7 0x1d2a5c2c60f036d 0x1d2e1c8860f0b6a) (w 0x19dc5c3c3090f6d 0x2e2436c88ba9713 0x257a5c4c677115e 0x17fc4b54b8d8c2a)))) (q (q (q (w 0x2e4633684f7171f 0x4400980090eb1 0x2e5619686229727 0x19f433c87b30f3a) (w 0x183c4af4b978612 0x2e5c41388b71733 0x2e5e5c4867d0cf2 0xd525cdc3050fe1)) (q (w 0xf745cec0110026 0x2e5a1bcc37f06f2 0x2e644104b978db2 0x19f433c8b971156) (w 0x2e6452f4b979712 0x1c744f187f2973f 0x117406f80d30f86 0xde441f8acd09f6))) (q (q (w 0x2e8600481d28e3b 0x15cc42581971321 0x20e419685af13c2 0x1c7436c889f1042) (w 0x192432c867d0cf6 0xde4355869f0cb6 0x2e245cb86a70d52 0x22dc36c88aa8e3b)) (q (w 0x2e5c34f86790e3a 0x11ac2cb471d9712 0x183c02986d108de 0x6b42d488751036) (w 0x13ec459832d13ce 0x19d441388a5159a 0x192432c867d0cf6 0x1aa4353869f0cb6))))) (q (q (q (q (w 0x11ae38e8b89172e 0x212e2d685a910e1 0x2a92478c63711e1 0x1c7431b846b0db2) (w 0x11ac47888b088d7 0x1eba235c6790e3a 0x11ac34f87b50db2 0x20d2235cb89172e)) (q (w 0x1aac23587ab15e6 0x11ae5188b89172e 0x4400480130029 0x19943ab8b268e3b) (w 0x1d5e2768431093a 0x19dc478cb871175 0x44009875a9323 0x2b6445249e18012))) (q (q (w 0x13c45c749e7904e 0x18544f04aa58cce 0x228c196895f136a 0x19ec33c867514be) (w 0x134405c814095b3 0x2ac4271843712d2 0xc9c41285510c2a 0x2564365832d0662)) (q (w 0xc245528ad90a2a 0x19f433c86750cce 0x2e633e867b13ce 0x25dc083858505a9) (w 0x10641f683e9011a 0x2b5427987b4820f 0x1b4430c87e1020e 0x1dbc566832d0a2a)))) (q (q (q (w 0x1aa441388b7114a 0x1974324869f0d4e 0x19ec33e89910172 0x206a05cc6750cf2) (w 0x13b43348431093a 0x128c1ae87868283 0x31c24a89830722 0x5041f6c89d141a)) (q (w 0x19ec0d685a9114e 0x19dc46788bb116a 0x228a0a0c46b0172 0x19ec33c84d1973e) (w 0x128c2a045858d3e 0x23440b841d0f0f 0x20743a484fd0fc2 0xcb4198832f1046))) (q (q (w 0x161428a814712b2 0x19f408782970d3e 0x13f624e8a0a828f 0x1f8427e8a731495) (w 0x196c3538619159a 0x14544ac89b50da2 0x22dc452876f065a 0x19ec33e8147104e)) (q (w 0x19d405c81410cf2 0x117c22d40b988d6 0xa442d7872f06fe 0x10c424e86650526) (w 0x154450086750cda 0x19dc33d88a7119e 0x51e0fe808c8283 0x1f9a22fc9dd083a)))))))) (q (q (q (q (q (q (q (w 0x16b402985af0bd6 0x143c2ce845f10ee 0x150c29e840d0a2e 0x233c2a88a010ee6) (w 0x117e33b867b114e 0x11ac0a08a311139 0x295422f41418cee 0x5f44d684ef09fa)) (q (w 0x229c24e8649021e 0x19dc3db86770cf6 0x19dc31b814114ea 0x12a44c2414188d6) (w 0xbd40a2445f89d6 0x13ac14a458582a2 0x2d454a8b09121a 0xc9c19781090fc2))) (q (q (w 0x19b44ac832d0662 0x127428a8941008a 0xe4c0a38596816b 0x261428c86c10832) (w 0x51e32c853d0a86 0x11c429d84130729 0x19e44ac84d08827 0x10c405a44d18cf6)) (q (w 0x13440a040b5903a 0x23b404644d188d6 0x297c3a485150fc2 0x13441968331065e) (w 0x134633e846b0282 0x2b642cec4eb1125 0xcb405a47e78cf6 0x134405887e712b2)))) (q (q (q (w 0x2e408782970cea 0x2d633e846b0282 0xde422a84a91675 0x51c50284b289a3) (w 0x19d426887ad02fa 0x192432c846b021e 0x19e44518a5f0cb6 0x2d435486a713c2)) (q (w 0x16720a3c67b0282 0x278454581470162 0x2e4235867714be 0x1aa4353865d0cf6) (w 0x2c9a0a3c141016a 0x14fa268c49d06f2 0x186454581070fc2 0x1b4444c881d0ffa))) (q (q (w 0x20f2083c4d10a2a 0x31c30784d191de 0x19e433b8675020e 0x1aac324865d0cfa) (w 0x1b4405a86a90d4e 0x11ac0a081470a2a 0x167649b845a820f 0x13ac277849d06f2)) (q (w 0x1ff427987aa8fcf 0x51c08380b10fce 0x2e4235810f052e 0x1aa4353865b0c92) (w 0x14fa083c141016a 0x13f420c881d0162 0x1d24558808d0fc2 0xcb4198832f14be))))) (q (q (q (q (w 0x1a9c35481070d86 0x11ac0a0867d016a 0x24cc22b40b58172 0x18dc14e8635017a) (w 0x229c24e85a9035a 0x11aa083c6770cf6 0x16a40d688cf07da 0x19ec45380b5116a)) (q (w 0x13bc3db41418cee 0x19dc45a8141020e 0x2e32083c0b508d6 0x18643f041418d4e) (w 0x145424e84fd0826 0x7f42bf41478cb6 0x26bc545885b0c4a 0x192432d860f1362))) (q (q (w 0x117c1c98b9f0cba 0x29a405e87ad02fa 0x228c450814113c2 0x19d44da867714be) (w 0x24da0a0c67b0cf2 0x11453b817d028e 0x127436886a7152a 0x50428a89590862)) (q (w 0x19d44da810f052e 0x22843e48892828f 0x14545ba43ed8cf6 0x2d40a383ed0827) (w 0x134420cc46b020e 0x51c1f689590d56 0x11ac05a81070cf2 0x31c20c889887db)))) (q (q (q (w 0x2d433c814707da 0x23620a3c46b020e 0x1d2428a87e111da 0xcb4197867d14be) (w 0x51e2358107028e 0x50633d81411125 0x2400883571229 0x5a6275849d02d2)) (q (w 0x256436886a716b2 0x19d44da81410a2a 0x1b2a0a0c0b10cf2 0xfb60b486a70c2a) (w 0x209440e851509c2 0x2c40a0832d14be 0x41c0a386790cfa 0x19d423580b9016a))) (q (q (w 0x1f4c31187d4816b 0x19f43de832d0cf2 0x1b6405a86770fae 0xcb420980b50f9e) (w 0x19f43e987cd0f7a 0x2d43eb86790cf6 0xa4c4b740b58cee 0x41e21c86648173)) (q (w 0x18dc13985b711f1 0x2d446781f505b2 0xde42b941419402 0x23220cc6a9028f) (w 0x102c27d445f83e2 0x2e458c446b887a 0xf941ce44d183ea 0x273c268866489fb)))))) (q (q (q (q (q (w 0x11722bfc5b30aa2 0x27821d4c4590752 0x197c1d484e909f2 0x16442c783930c96) (w 0x16dc30780bd075a 0x297c0fa87ad149a 0x19ec0a080b50cea 0x2cb45b789868753)) (q (w 0x127c1ef83911526 0x1a9c48643ad8862 0x164c56b80b88c4b 0x2e62325c66103ea) (w 0xcb416c82cd0cba 0x2d40a087c983ea 0x146c14a47e78cea 0x209c184879c852b))) (q (q (w 0x23e633e87e71037 0x1f2605a86750f91 0x2ac214ac2950d95 0xbd42f582950d52) (w 0x9cc307873115e2 0xa5c33a85b30cda 0x169c46342958cfa 0xeb457a8817118f)) (q (w 0xa5441185b70c1e 0x19d447c87c90f3a 0xea40a080b5021e 0x19ec45142958cfa) (w 0xc243d943a98cf2 0xeb436c88b6875b 0xa5433c88ab0f93 0x2436518881c91f3)))) (q (q (q (w 0x2432499ca311131 0x1f9e33e88f90fce 0x1d6600580030eb1 0x23e433c87e71265) (w 0x6de36f81b68fcf 0x1b7e2db860f0b21 0x13840b448f98726 0x165c3a7858e82d3)) (q (w 0x6de2db81b68e9f 0x6da372c4950dc9 0x1c1440e41b78c1e 0xb6453086ce921b) (w 0x2c1a499c1f5065a 0x24cc16582cd0a32 0x25660fa832d05b2 0x26ac3f082711535))) (q (q (w 0x256452f49698672 0xa5448649598cea 0x19d44ac85151266 0x19f405a810f0c6e) (w 0x25a214ac7e70282 0x1b3c390865d0eb2 0x209428a832d05b2 0x19f40a082950752)) (q (w 0x19d405a87e70cf2 0xd842d58564816b 0x1a8435183788283 0x199c2768757164e) (w 0x50631a8140852b 0x1bf22d5c0310445 0x19404646fd8b66 0x1d5e28186d08e43))))) (q (q (q (q (w 0x22323acc3130c0a 0x164a3f3cae711ba 0x1aa41bc490d83f6 0xe4c1d38ac29267) (w 0xe9e0ee85f30bba 0x1d3a4acc0a70c59 0x1f9c04686610c32 0x23323a7c1f505ba)) (q (w 0x13a41bc49699202 0x44009873292df 0x18c04649858012 0x261e097813501fe) (w 0x2324c8c0110f01 0x29c21149ab83e6 0x2a4c315862d12e2 0x29e2a885af0bba))) (q (q (w 0x26be354851b0d95 0x5024f3c10112f5 0x5c40464141835a 0x73c4274a0b82fe) (w 0x95404641cf86fe 0x16c44ee8a9300ca 0x147c04640658aa2 0xd2c367809f141b)) (q (w 0x11e635384789463 0x25ca525c1f505a5 0x222432e897381fa 0x147c3684a4d9732) (w 0x27ba530c34b1112 0xdfc4db4a69883e 0xb740fa82ca936f 0x5060a088b494e7)))) (q (q (q (w 0xd439780ef020d 0x1774333830d1406 0x41e2a887730be6 0x41c4b880070705) (w 0xa542ee8667061a 0x164a14ac5510ee6 0xa440fd866508da 0x15442d78667020e)) (q (w 0x215c06787b6820f 0xb6c4aa80b905a2 0x229c50081010cea 0x19dc05a87950cf6) (w 0x2e442b82d083f7 0x40433a88c501a2 0x19dc33d88a71402 0xcac4e589f488db))) (q (q (w 0x2c445d485785b6 0x1bc0508295137a 0x4cc3b9867500ca 0x215c103846d113a) (w 0xb6c4ca812f03f6 0x1e5433d88a70202 0x1965008677016a 0x18dc0328a411169)) (q (w 0x229c080812f017a 0x1e5450082db0cf6 0x1402032c677016a 0x1943eb8a7300c6) (w 0x229c08087730266 0x2d43ca82db0cf6 0x41a032ca010cee 0x22bc36c88bb1246))))))) (q (q (q (q (q (q (w 0x194250889d094a 0x19ec4538a010cea 0x50433b80b50f2a 0x129c43b84a1113a) (w 0x1e5433d88a700ca 0x1cba032c677016a 0xa440318b4b0b56 0x29cc08282d10a02)) (q (w 0x1943eb81f51496 0x4043b9867505b6 0x1e5433d88a71402 0x2542032c677016a) (w 0x41e16d8a0b03fa 0x19ec453810100ca 0x280405a87950ee6 0x19b44db40658cee))) (q (q (w 0x29e2f980a68283 0x24140cb85771405 0xc3c40a41fb8532 0x81c31b82991502) (w 0x250432d8b84852b 0x1a9c354801288db 0x1ac431b81fa8b57 0x7ee14a86670ab6)) (q (w 0xa5600480131321 0x1ed2053c667014d 0x1e4a42bc7f3060a 0x2292491c78d0db2) (w 0x1c8a4a8c89f0db2 0xa7418881a501ae 0x4ac28f80bd04c6 0x7f41a58a310d9e)))) (q (q (q (w 0xb2c083865d0526 0x4044f38b63165e 0x19d419682db1452 0x248c03282970c6e) (w 0x19ec0fd8951016a 0x208436c882692a3 0x19f40fd895112ab 0x60c526834a92a3)) (q (w 0xfb24b8c2db1452 0x2a54058881d1612 0x209c28a84a50306 0x2d433a8a5f0efa) (w 0x7ec03289510cfa 0x25c4209878a83f7 0x2d44a881fb065a 0x1aca0fdc0650cf6))) (q (q (w 0xfb603485b913ee 0x19840fa86fd09a1 0x2e5403244138c9e 0x26bc5b6862c89a3) (w 0x16dc0ce890115e2 0x6763a4869f0c1e 0x2754359ca0d0d9d 0x297c0ce87bc8dfb)) (q (w 0x19433e867509a2 0x18c4b4419d83f6 0x29cc51480fd0e9e 0x1f3416e80650cea) (w 0x2d433d878b03f6 0x20dc1f688f889a3 0x1e2c03284d1066a 0x7ec3e681f5016a))))) (q (q (q (q (w 0x1b643e743ed8cf6 0x4041968a730faa 0x19405a83ed1246 0x2552268c19d03f6) (w 0x67633e84d1033a 0x40428a84a508d9 0x19ec05a87770f9a 0x11b60ce81fb00ca)) (q (w 0x11b41f681f5036d 0xfb633a8065033a 0x196c12989c90119 0x2e140db88d30da2) (w 0x129428a860f0b6e 0x297c3be87bd0e92 0x1940fd819d07da 0x19633e80b50cea))) (q (q (w 0x6763d9830f0fe1 0x197416589fd0401 0xcb45b182db0522 0xea40808675119e) (w 0x19f441280b50f22 0x1bf20fdc67900ca 0x28a432e81fb12ae 0x19d419682db16c6)) (q (w 0x2d43c88101119e 0xea433c867d104a 0x1564486406580ca 0x33c06b875a816b) (w 0x33c06b87c283f7 0xea636a87b4861f 0x21021f6c52308f5 0x17b4556446d93c6)))) (q (q (q (w 0x14262848ac689a3 0x1e922acc03f0e41 0x1b5445b46fd8716 0x1d3e36a87d48e43) (w 0x117e514845f0595 0x2292467c6d50edd 0xbf43d948f98daa 0xbee17d879e85fb)) (q (w 0x243606b80cf0029 0x248e2e0890112f9 0x254621780ab08cd 0x1f544aac9e3107d) (w 0x198c05c89fa92e3 0x264636a880e8173 0x2d6a205c40b0f55 0x2740ae49b78cda))) (q (q (w 0x1a440808131025e 0xdcc2dd83b4813b 0x26f62a38b6a82bb 0x118a4e4c41f0779) (w 0x241c149cb884a 0x27262e089c88707 0xeea4f3c0d91455 0x27d603483730b7e)) (q (w 0xd5a4f3c66913cd 0xa6a49fc93f01b6 0x22d24fbc2810182 0xd422d4a0d89b2) (w 0x70c3944a2b95de 0x63457d472983a2 0x2a622c9c5930b1a 0x3fc2394a3183c2)))))) (q (q (q (q (q (w 0x109c21580f688e7 0x16941c582329483 0x67c14c4233890a 0x253c17d448590ba) (w 0x21762cd8a1685f7 0x288250bc5a70a95 0x2c345934a738366 0xf6389803c94eb)) (q (w 0x116a540c0db11d5 0xf5e1b988bf07ae 0x89a126c24d0889 0x70c4c74a938b82) (w 0x28263478a08931f 0x2be2394c1cb0e51 0x11fc4844a998d7e 0xd4c2be447f884e))) (q (q (w 0x170449e434f869e 0x15b249ec4af00d2 0x199c2de85f3110e 0x2ab60318134954b) (w 0x232558cb371655 0x27062e089011382 0x24044e081f10449 0x14c1074ac78b82)) (q (w 0x440048a7a95ab 0x2b5e2ed862a94f7 0xa6a4efc69113bd 0xa243d142818502) (w 0x2b662f98b648f47 0x15da579c5fb16c1 0x1a3c05a45778ab6 0x11e63438478816b)))) (q (q (q (w 0x26ba4c4c68b1311 0x19bc4c749af8d12 0x29760328a5c931f 0x2d2a2cac0650b29) (w 0x16bc0e34af582fe 0x104e32b8412838f 0x9b2226c66d0899 0x19c4e4426d8d02)) (q (w 0x2bee2568b1e9393 0x28ba23fc68108fd 0x16e40304b0780ca 0x6de34481b680c3) (w 0x292a325c6570c95 0xb743f34a4b8d1e 0x167e2cf8a308fcf 0x15fa518c2db1499))) (q (q (w 0xd4c2a4457f8d1e 0xf5e33683d686a7 0x1f9a119c6810465 0x1a0c2cf45498d16) (w 0x15fe336857e8b3f 0xd42125c5a70495 0x19ac40543518192 0x15641db466b8cce)) (q (w 0x24009835a876f 0x2294080879286b7 0x16842cd88708ab3 0x29365b382988fcf) (w 0x1152441c0bd1105 0xd41aa4b0986f2 0x280c2b680b5161b 0x2c0a05ac5510b5e))))) (q (q (q (q (w 0xdcc2df89651502 0x2c7e2a98b709503 0x12e625c842d08c5 0x115443d80d306a9) (w 0x2cb643d8a429657 0x116259bcb4d1431 0x3c459b4b2b9656 0x1abe3578664966f)) (q (w 0xf2a59dc5f50ad9 0x1eca1e5c5e70bc2 0x17863d6879d169e 0x2c222f3c2831431) (w 0x2c2632d86a10d46 0x1ac01380251605 0xdcc1dd83b50142 0x7940f18a1e804f))) (q (q (w 0x1e025a5c2b90576 0x2b7a3c0c00b0006 0x17942b04adf89ae 0x121624286e0969b) (w 0x2d6635184e31389 0x2ad458ecb1d0add 0x21443af8928956b 0x2d8633d8b2896b7)) (q (w 0x1b3c366851914b5 0xffc594887c94b7 0x2d6e43e8b5a9653 0x22b25b2c4011651) (w 0xd6a5b5c7b509e6 0x209a1adc3dd0022 0x17e43d44b6d950e 0x17d42dd862a8bf3)))) (q (q (w 0x8b4050863096df 0x9d613a81cb0b7a 0x1e1e20d85150f0d 0x1b3a5b8c6a71551) (w 0x19c1dc4b758a3a 0x2cde3428b369713 0x204a5c6c5ed1555 0x296a5c7c27b04fa)) (w 0x27a252dc68b11ba 0x273441f49e9883e 0x19ac568880e972b 0xcd7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,468400752277372933),(19,574473397201542202150809305240),(21,300845505733192607123278528083850012336273),(27,193140408490553001469529890820),(30,215511124738119),(34,1108004270019068039),(40,31435650374687562276347921),(42,9740061028098951421956),(43,9740205143287027277828),(44,486445391383207977),(45,8560118005452407709829),(48,69823436044571310682349701),(50,974901),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(63,14942214005766452543494),(70,95668115996806),(78,65289927187904619238072468),(81,105015240040582),(83,76473782534645870352924887),(88,121504424173621),(90,604186074318050032504494243974),(92,7969961814379738636420),(102,207993875130454222513822023684),(114,7822230225905956069522),(116,531454995149824019),(117,12483272762),(119,887309743919513732),(123,10256777031044749778962),(130,968375087236694163),(131,8523220009306576568454),(132,819742003801809042),(133,963857191877664914),(134,963870386419851410),(141,3246847647099859902472),(146,109961968525449),(148,9261256434031359631513),(156,222849155601905810708910620676),(160,8449581680390569140357),(161,619035913110464153747476168850),(163,604185469892033728732838142116),(174,8449581680390435315910),(180,74357571995958167096451285),(181,3579064689608527872017),(182,29017097570010325697298438),(206,139103656788012),(209,8707908163813708046537),(219,9408879932815281823910),(227,1099005318040756393),(231,8707894651364685750405),(238,140203236565190),(239,1148557008704184454),(243,10846928735012546469922),(244,10847144907794660253730),(245,70124191579785292424700040),(253,7895936133009253769302),(255,819750800968704165),(256,1035923583082487970),(257,1035927981128999074),(258,1035927981531652258),(264,65965048824849939653355528919397318662),(281,31133418946813199529615398),(282,129208119943341),(283,30240126902313),(289,499956736397221924),(293,486444290798067748),(294,4706053881015717925476176705003602),(295,1112518866104737967),(296,131403183644834),(304,1819481190579929104),(305,97318390186118),(310,463926292795432998),(314,8781681604567632257169),(320,3556933651),(322,14499438109751106387972),(326,567041827846105093127747567750),(330,1053962173263577112),(338,95668317429894),(340,1139536614974103716),(347,34088551759894),(351,463904850170945558),(352,1148548759279820979),(357,855785096552431766),(361,74355690211860725858771078),(375,1135009372893569078),(380,109963310071866),(381,9334867738600017420310),(382,139103657484390),(383,7342335617775384059989),(389,531458844850053158),(390,16980598910),(391,9297888682611179692156),(394,119686534117683002794442758),(395,426028),(401,105015910989958),(409,9076640358562769789097),(412,9408668240540568248489),(413,1148519072331473055),(415,1148541614803312841),(423,531485236149411907),(424,973048679419169824622277468166),(425,250093812170447533423001124868),(426,887298196832829572),(427,109412279795844),(428,950348591616016516),(429,75566940623005555088785586),(433,2150185509078721673959301611405318),(436,11953940565910847266820),(437,11953940565911115702276),(440,77077581325615740117786758),(444,1053968221517553861),(448,1026937276964864197),(449,8634058127776761315525),(450,1026932878649893001),(451,1026937276964839556),(454,179226167279687),(455,1648386740300103726),(457,14362935495),(458,15436677319),(459,15436792007),(467,1148557008704413910),(468,16912711807),(470,16980426854),(471,74357129229057803381031049),(475,534852968530387177594783252633),(485,123315045777652445849600045),(486,9261373532570748764310),(487,923326993851793540),(490,5571448186699267104838),(491,571997517122971441599870042246),(492,986377388634980484),(494,128657491853447),(495,129208120172745),(502,5152341173534742342002605238239382),(514,887268507200036900),(515,567041525614650189470453932166),(516,123615100264523036400721926),(517,1139539363417522260),(520,31435650374687562141933576),(521,8523427187535832834217),(524,5172635968584006336684446965211300),(529,1008921229187940496),(545,3837377677628765667349),(547,3394597273064513642521),(548,32644834507274265884655636),(550,8560320693827207323812),(555,990910679573102740),(559,57430765657765662059315344),(565,128657693253756),(566,9371783728247932821545),(569,8191327264457341788313),(572,140203505017022),(575,463922444504834121),(577,423386199433338905),(578,119988322805685195720671236),(585,9335115478367811158212),(604,4353850486194484994118),(608,9076793500193768792262),(609,1148553159742546110),(610,46732801245209),(616,139104127500332),(618,123314344747336099095494722),(620,463926292661215268),(623,262472305979671137239970709570),(637,1135035763789889620),(638,31435502800738821360656454),(640,105015642554502),(642,4353868500592994476102),(643,8449599696438547783828),(644,572010484829167638),(646,1053962173263855674),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915530088606),(667,486445941139071012),(676,9408663734191557648528),(677,486445941139087405),(684,9297983254902872915992),(686,75566055071195379098968221),(696,1062977070777794724),(699,130307496837164),(703,75566387153117803982545065),(706,544759509646406076895413289100),(707,128106528039079),(712,1071984270166769830),(713,609136625549358428175966994597),(714,34088551882774),(718,332154474455812797205619935741225945235608),(719,495452590638030889),(725,140204578537635),(742,36876296268389996135145517),(747,1144045712696983726),(750,139103724937412),(752,69521130654045624221376537),(755,391847256401567769),(764,1139541013557887132),(768,73752924623208766164541604),(771,125909182521517),(779,9408965512754416304303),(781,123159665344601),(785,140204712976574),(786,77078097856988695796269234),(797,382851053202735124),(798,65288746528717261757423752),(805,70126220762173494709846185),(821,134698496720948),(831,69822948237350),(855,74357940935341590908985522),(857,631424986976036317172239302790),(872,140203706269886),(873,65289410679062857581273236),(877,14351864145614343290884),(878,14499438098204019703812),(879,1148544911861424294),(880,14647012050793696116740),(881,14794586003383372529668),(882,116561655046169),(883,14610172612439680614406),(884,15089733908562725355524),(885,15089787958356128956422),(886,104464947339417),(888,3252489),(889,4353900032386247475235),(890,837765198806908986),(891,14499618272979467206722),(892,3252551),(893,4058752127205888016406),(894,900805694293991495),(897,160627567726412864958653021312499385942020),(898,46732801359897),(899,123158724812885),(902,463904850439495721),(906,89070240825423),(908,900808995714924616),(909,14610298737421724516418),(910,1053965472738410592),(911,584376917811004681323682136212),(912,138553901178982),(913,774708206148550700),(916,1031423831544315944),(919,1144003375592931454),(920,1148547662922703024),(921,1026909785281298532),(924,89070912028804),(933,1148544913002537128),(934,140204511682743),(935,138549740429352),(939,140203706007647),(940,140195182403647),(941,963859390498111574),(942,954852191243370580),(944,810737003167514676),(960,89070643503128),(963,1148541614467653792),(977,99517815881782),(980,128657491853468),(993,1134996176338190460),(996,15435874401),(1008,123706736386182),(1011,125357748199527),(1022,1053962173800874068),(1025,1031445275377049801),(1034,1026913084486623269),(1037,12214829110),(1046,8523220018652425355398),(1049,74357940935343790536409266),(1058,990909029164671124),(1060,8560230603689764896913),(1061,125357748199465),(1062,8560284664479895593158),(1063,8707894651364685938852),(1065,62870636635070970534658181),(1067,16912449580),(1069,9003078578194030895252),(1070,531485236082286662),(1072,8449599696438547857609),(1074,7416383839136856023180),(1076,40878710350326970631920519491712385170),(1085,9003002018649834406021),(1087,609136323243927384943985213586),(1089,990910679572062229),(1091,1139540463466602721),(1092,11879563398),(1094,609123930057148854766536884358),(1096,1148541614869979270),(1118,1148520721598988442),(1119,1040457422299799716),(1120,123159664853081),(1121,123159665246297),(1122,968391031162069145),(1123,563005483657895981),(1124,3726656682439264059465),(1125,17046929533),(1126,8523224525002375504008),(1127,16912539775),(1128,138551887667272),(1129,1071984269763879057),(1130,65289927187904618030112904),(1131,2393542227302386215730607370190868),(1132,140200551514246),(1133,2150158270771006118228631549427716),(1134,1148522920622030982),(1135,860279345967980594),(1136,3691421716),(1137,77077212341178725563400278),(1138,3959857188),(1139,1013430876733251744),(1140,3984965149814423920681),(1141,567045152502920110435027959940),(1142,1013431976714305681),(1143,3959857172),(1144,17046683772),(1145,1026915284315185189),(1146,4058752127206357917737),(1147,11073396786),(1148,138552827437142),(1149,4705974643180616152296367273189426),(1150,463904850171019305),(1151,130300517498972),(1152,97318121750662),(1153,55528894382125),(1154,29140413947945),(1155,13423190088),(1156,35667112131297494145056841),(1157,604186980938614244832480403494),(1158,8264871014483444801632),(1159,126457260343401),(1160,9003002018649833939091),(1161,8818611144054810575008),(1162,9076798002144061595846),(1163,117661167190105),(1164,6715371477258046119973),(1165,35667370430758769427669033),(1166,75566055071195379099230367),(1167,9076798002144061595798),(1168,9076870067985375895718),(1169,60755311598652198971572358),(1170,9076770979996407218326),(1171,1139534415213011092),(1172,2150158270771006118235229424582662),(1173,130857454665897),(1174,12214247475),(1175,1049449226176331828),(1176,130857723297961),(1177,9408970009756571443397),(1178,50583374045204),(1179,70730204146705234585125013),(1180,954858789118541908),(1181,9003033546046450606276),(1182,1013420430365892761),(1183,4320650957624447180485462869581960),(1184,9408839395470833500310),(1185,1062977070509400240),(1186,1044935730609332360),(1187,47834460618772),(1188,9003002020299303198868),(1189,4706083584322330994628697533776004),(1190,9408888917472400777350),(1191,69822948237334),(1192,4353827965996116385811),(1193,7010591510957722460310),(1194,9297996750853582987305),(1195,100617059377302),(1196,1071986469257224337),(1197,30240126828564),(1198,574469467638996418572978274436),(1199,140204511707319),(1200,56631627382820),(1201,9076626847213192241302),(1202,8560320698775009566884),(1203,67103352950441143751065734),(1204,69822255308815611099938950),(1205,1148557009576886492),(1206,8560118005452542083217),(1207,8634107672321068671133),(1208,9297996775047603593261),(1209,9408668240540568117401),(1210,1026937276964839561),(1211,9003074085041173471428),(1212,77075773310501089621287046),(1213,1107988325019869334),(1214,8560118009301034098824),(1215,8560320691625230835845),(1216,3246955742287815188500),(1217,31435797948646748888268820),(1218,1053967671761666148),(1219,4381532844222661455497714086346886),(1220,1148520721666203798),(1221,1148519072331612310),(1222,7416419876731041923208),(1223,1062977070777671843),(1224,138550545735732),(1225,16979787800),(1226,7969822190145161576581),(1227,70124745022643749386526856),(1228,1013414382112473245),(1229,12147949592),(1230,109961364119641),(1231,1148545462288375977),(1232,4353854988144777797654),(1233,59380540940324),(1234,8560248627436069265541),(1235,1076457628526428294),(1236,4381495706021261492624337459609732),(1237,8523156962210663760006),(1238,8449622213886928822429),(1239,140203706245335),(1240,1148545463832068286),(1241,77078097843478997297979561),(1242,1148553160010981566),(1243,8449581680390569533588),(1244,8707921674611717644457),(1245,1099007517265797316),(1246,563006585048506409),(1247,9408965512754617917659),(1248,60755311621173496046141574),(1249,1144045712898310318),(1250,139105000005852),(1251,9408947490659057287334),(1252,972888033719558289),(1253,7785057475544413298758),(1254,46733204037657),(1255,8560320698775009304709),(1256,1144045712361414830),(1257,73752924596188818204934349),(1258,104464947290257),(1259,842273746102460541),(1260,100063477383175),(1261,3246910701343672049672),(1262,1040457422434017446),(1263,7932928714643804045465),(1264,1053962173935091798),(1265,32439150157865),(1266,4612172464368527310884),(1267,9335025395928627650713),(1268,1062960024790573201),(1269,455615133428830169469295992983),(1270,14462598659850004201478),(1271,1148544912532775088),(1272,382835108740366361),(1273,1139532215987470420),(1274,69218973125754597615673497),(1275,5704687635),(1276,3247009808025748152345),(1277,7969961829224420925593),(1278,140204511772847),(1279,414379550068875332),(1280,17047142519),(1281,1099008066954502308),(1282,1099004218328064201),(1283,255045572327589054522597621764),(1284,8523251547150365376681),(1285,95668317397126),(1286,76775201828336747751743524),(1287,55529297059885),(1288,9999654962),(1289,73752592523266994364391474),(1290,73752592523266994364440629),(1291,486444289992597549),(1292,391847256133091353),(1293,139649520476204),(1294,454893802491289620),(1295,1582191373794443236556237485244420),(1296,3691421732),(1297,70125851980432551737630896),(1298,68726725247027),(1299,9261121310098747441318),(1300,104465954168967),(1301,604183655912936430039031128212),(1302,9113790571682373214404),(1303,531454996156563478),(1304,9408879909722987372678),(1305,1148545463832297670),(1306,887259710033141842),(1307,70125113957525223174881433),(1308,9076798002144061104275),(1309,70125113957525223174881425),(1310,905324691513983121),(1311,77077802713584917718737030),(1312,10256772556582583205911),(1313,544758907139085341769740632196),(1314,9261373514976482222230),(1315,104465954054304),(1316,104465886945440),(1317,8523220018103743357062),(1318,119988322805687946043342854),(1319,62870636635070971071570060),(1320,4353827965997123420182),(1321,31435797948646749693878342),(1322,1144024266716463193),(1323,74357424408491479600349384),(1324,70126146975193350909526149),(1325,9408965501206054174854),(1326,34088551882790),(1327,14362787959),(1328,77077802618990081472725126),(1329,17047183486),(1330,100059115266089),(1331,17046683706),(1332,1148544912062808209),(1333,819747494782476333),(1334,8449514110450958409861),(1335,50583374045252),(1336,1026913077574344741),(1337,55529028624429),(1338,4949472510447811757483962417119432),(1339,1130524467246309524),(1340,55529028624425),(1341,1053962173263970376),(1342,1148547111555825837),(1343,463904850171043881),(1344,567041827846181647724343140486),(1345,123155503587413),(1346,3837386668332527419400),(1347,46732935602201),(1348,8781587024573652484188),(1349,855784546460819582),(1350,1112518865702125732),(1351,4353823444802960932889),(1352,1026943871617933408),(1353,7416383844085530919048),(1354,9408852908468806017184),(1355,292185285143085369019565654038),(1356,2576123542325278635753786657202198),(1357,1148519072331595936),(1358,1148547113166889158),(1359,604184865318429938479321612420),(1360,3837170490052855488520),(1361,19607695129203419520865495694713159684),(1362,1139536614907216041),(1363,1053962173263740972),(1364,1053962173263806516),(1365,1139541013557887076),(1366,65288783422205408773832849),(1367,75566940623001154357485715),(1368,574464631308560197744541761685),(1369,486445391383273513),(1370,4949492321115697447304357880594608),(1371,40878588658345829868817308748528033828),(1372,1053962173263708200),(1373,67078128689202),(1374,3837251552646923583513),(1375,100067638698036),(1376,139104126992484),(1377,1148547662855405769),(1378,1013431976714641568),(1379,60755311661705892692476038),(1380,16980017204),(1381,1139541009933041716),(1382,1135035763589218428),(1383,140200014946470),(1385,16912449588),(1386,3837251556495415623705),(1387,130857454665837),(1388,130307497607292),(1389,31435318297265438485454873),(1390,1482796),(1391,562999987106652228),(1392,14228562004),(1393,1071983718397567139),(1394,140204243247326),(1395,1107986675685277831),(1396,1482831),(1397,32644834507276465109377092),(1398,481942341511651369),(1399,604183655912936430039030988932),(1400,130857454641328),(1401,130306759041148),(1402,761192459732680849),(1403,32644723786277426981052457),(1404,33249297426088779860983830),(1405,9002970490153102155909),(1406,4612154448320548675625),(1407,71335183677956398759051412),(1408,77078097811945552831226054),(1409,70126147119328882098208916),(1410,391847256132993049),(1411,30240126844950),(1412,76473819455154515420578005),(1413,963870387829194903),(1414,887299847174111366),(1415,8560302678878136598664),(1416,8707854107422362206348),(1417,212947450041573385342862540804),(1418,11990680904179520684036),(1419,73752334255334215747051668),(1420,9076838541686392299686),(1421,35667370430758769427931209),(1422,604186074354943536047022768328),(1423,1099007517265797284),(1424,75566940623006105717063858),(1425,572013781484757033),(1426,8781695137358022049953),(1427,9003002018649968648388),(1428,7895737939986670592079),(1429,604181238061297200778131513478),(1430,604181238061297200779406622854),(1431,1040435979809480854),(1432,3800421139085892444185),(1433,887268507200036962),(1434,9003002018649834405909),(1435,3247018808627530489881),(1436,9003002017000365129797),(1437,9003056068993060806852),(1438,3984965149812410720297),(1439,486445941139087396),(1440,8560190070743765426328),(1441,12961311729172318836749695477174288388),(1442,9113790569483148492948),(1443,7268485587786690797638),(1444,35667112104275346490728470),(1445,19608202219155280939571775580621897732),(1446,3837377684775188856877),(1447,3800421132487614603289),(1448,1107988325019869350),(1449,1040457421293019305),(1450,1112518865903722660),(1451,9371720677856370925605),(1452,139103590686939),(1453,529870376669163829950157144080),(1454,941344691298836612),(1455,1139540462795399294),(1456,423386749323616326),(1457,9076653868811560362134),(1458,963835197349601359),(1459,119988322805682997972582406),(1460,391847256133115929),(1461,1135028615890567264),(1462,9297978736457221054489),(1463,1071982619355881673),(1464,9408970000958800429108),(1465,1148553160145223870),(1466,9408965512753342562463),(1467,140203504943294),(1468,140204242854063),(1469,140204242788527),(1470,4381495701185263034733794614706308),(1471,54429986775078),(1472,1148541615004516551),(1473,486445391383273517),(1474,1148555359436939479),(1475,17047724158),(1476,70125372288515545213771921),(1477,4353679326865300561939),(1478,139104127500388),(1479,102266795630643),(1480,1148557008570065101),(1481,1053968771273293926),(1482,9297996750855730536473),(1484,140204511649975),(1485,126454374121516),(1486,8634058123378244501636),(1488,579421832369809290518511001762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2435198,get4 s2435198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2435198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149252bc4b714ad 0x13242924ad1898e 0x157628e855c972f 0x1062580c49d1601) (w 0x89220cc66d0cb2 0x154c1ad4b9f837e 0x7d436f4ba38cc2 0x2cee1bc8b3a8dbf)) (q (w 0x2a5259cc0bd1671 0x25bc22c4a95893a 0x17d4319496f88b6 0x10844d581b6974b) (w 0xcfc29d815b072a 0x2c045728169152a 0x10c44a08689008a 0x276a022c49d0a2a))) (q (q (w 0xb5c166415382a6 0x16842c0415b8512 0xce20b4c67b0716 0x6143f08a5b0cba) (w 0x5120dbc2731536 0x2c823f0c4350866 0x7441ab49ab8d4e 0x19924edc8bf0386)) (q (w 0x189622e86251266 0x26ca499c5b71465 0xb524d9c68b0b6e 0x1a2c366865d07aa) (w 0xf5624e8b2685ab 0x271a519ca9908d1 0x1aa44df49c78d0e 0x1de44f1877a937f)))) (q (q (q (w 0x296e3bb83070606 0x18c254ac5a7167d 0x2c7c4b74a99883e 0x238451080bd032e) (w 0x2be43ac846892df 0x2b523acc0f1166e 0x27c1dc4ad58b4a 0x11be23783929643)) (q (w 0x201a59bc6990c89 0xd5a5d3c0650cf6 0x16fc4fa89cf037e 0x1a9c30b4ba99502) (w 0xdd41b68b9c8c2f 0x2e765c7829886eb 0x3da516c6471459 0x3de15e82b902ae))) (q (q (w 0xe8a4d4c9951351 0x27b420786dd0096 0x2822028c0511252 0x16a207c5b70c96) (w 0xfcc1c3405b839a 0x24fc098402f805e 0x1a4408088c512c6 0x4c603484a105ba)) (q (w 0xe1e03485b90451 0x2d821f9c5e3167d 0x2fc140464b8902 0x66c13f82988503) (w 0x24a634389aa84ff 0xaf412380f300a1 0x19042a7854d16fe 0x5a428285830a16))))) (q (q (q (q (w 0x19ec0f0838b0466 0x16ec0d140518b5a 0x31606289828467 0x19e42d0838b0eb1) (w 0x142e270859c8a0b 0x16762f585f50011 0x1d6635486a71725 0x1eca49fc2f50f65)) (q (w 0xc043d9498389de 0x27b617a883c9357 0x2eae2f186990d69 0x1eca5d6c6890d99) (w 0x224419f4baf82fa 0x194c5b9433f8f0e 0x106c254815c9123 0x1f4c49e887296e7))) (q (q (w 0x232249ec5a90b4e 0x9f417648c9884e 0x20f44f18b9a9763 0x1f4c4d5880d05ea) (w 0x10c425084589767 0x27a40688b1c976b 0x274428083d315ea 0x282c54d834b0bae)) (q (w 0x18b433380f912ae 0x2c7613985f30b7a 0x29625cfc1ed173d 0x2dec2a44a5980ba) (w 0x2a6c34589d51416 0x27a25dbc2d904e6 0x2142e086311386 0x2e6c3d949c3883e)))) (q (q (q (w 0x1a2446c86b293d3 0x235625388d48d67 0x2e6e03482e30459 0x255a4fac4ad13e9) (w 0x4d25dcca0b0246 0x5dc1718069094e 0x1a7c19686ce894f 0x255c5054bbb8d16)) (q (w 0x2356034810111aa 0x9f44f6c9ed0f65 0x26ac40680c70536 0x250c55a4bbd8f22) (w 0x221e33385f3110e 0x286255acbbd1131 0xd2c41288a30626 0x22e413981b7008a))) (q (q (w 0x1dac1d688b70daa 0x2ad43c887c91156 0x203449f883d04fa 0x1f244558baf1356) (w 0x278c17e883c836f 0x1f4c0ce89ab101a 0x1ecc0db8bb2833b 0x2342ae87b2836f)) (q (w 0x144436888ed0c26 0x22ac3b584330d52 0xbf65de88990f92 0x2ddc29f84171725) (w 0x1c22aec7c91156 0xfec054837b0442 0x1c403987b280e3 0x18cc3178613011a)))))) (q (q (q (q (q (w 0x239c0db876b082e 0x1f244558bbd1132 0x14bc59a88e080e3 0x18bc41286470caa) (w 0x2e4c305895f0d9a 0x157428c80710eb2 0x22644d5880d05fa 0x1f244558345177a)) (q (w 0x244c3684071836e 0x22c450b87f08443 0x20342fa85fd05fb 0xbf21bdc5db1356) (w 0xdec5c985eb0bde 0x1c42ed82210a22 0x26ac40688e710e6 0x1f244558bbd1132))) (q (q (w 0x1fc42cc854a80e3 0x17ac2f786311162 0x28fc17289010bb6 0x2ddc4af852b0a32) (w 0x13843ac8b930c16 0x26ac406876b09d6 0x22ac5de8899036e 0x2ebc03842218f92)) (q (w 0x1c63e488ab0442 0xb940228a191145 0xc9c1968b8f104a 0x20343c880710626) (w 0x2ef444c81b71356 0x1c82022c7c91156 0x22ac47080bd124e 0x22644d5880d0f92)))) (q (q (q (w 0x220c1d24071977a 0x11dc02980e7022e 0xb6434887d3121e 0x150c2068071104a) (w 0x22e40db849d0862 0x21cc24d8395008a 0x22ac5de889911ce 0x1c82038c7910f92)) (q (w 0x67602288b9033a 0x2094078894f13d9 0x1c4451819d05b2 0x11445c81b70f22) (w 0x1f244c188aa808b 0x112038cbbd1132 0x1f244558071175e 0x178c5128904808b))) (q (q (w 0x21cc3c3839680e3 0x1f2445585a7127a 0x24143e9419d808a 0x26ac4068273036f) (w 0x22e40ce8b3e8443 0x60c4d5880d0daa 0x178c3e488ab008a 0x22c40d983ad116e)) (q (w 0x6da0cec9ab101a 0x1ecc17a883d04fa 0x26620dbc9ab101a 0x6dc17185bd06e2) (w 0xbd441e827d0442 0x1143b586d51172 0x6743d987c91156 0x26ac40683ad116e))))) (q (q (q (q (w 0x1b543b9404593d2 0x22417a86f4833b 0x2c39c80870102 0x6720dbc00d0006) (w 0x67616d82cb065a 0xc3d182d715cd 0x1c143c042218e92 0x1040ce42fd801a)) (q (w 0x180439140418086 0x65c0d681a50ed2 0x1cf430583dd0532 0xb6416086610c9e) (w 0xcb45148a8b136a 0x1b6436a87650e5e 0x9f402082fd1272 0x2c3b782210e8a))) (q (q (w 0x21c040800d0006 0x1060db87490112 0xc00583090e71 0x1060208089801a) (w 0x1a2c3b98089119d 0x1d12020c7490082 0x2f4470408991c2 0x6de184876e833b)) (q (w 0x2a12110c3010e89 0x24c10642c180a6 0x16f431940938416 0x8dc39e82fd84e6) (w 0x29cc3b4437b8082 0xc041fc874506f6 0xf4420b814502a2 0x5160058041010e)))) (q (q (q (w 0xdee343860f137d 0xfc13982e30445 0x8dc39e403f8086 0x65c2828735007e) (w 0x1d141bd80451442 0x2b14180847d0ea6 0xf7428888e30a7a 0x10436a872f028a)) (q (w 0xc00582f50e82 0xfe18281b7001a 0x2c18280750b09 0xf4c04380810006) (w 0x22201fc03f07b6 0xfc05e80410602 0x2c4110403f82fa 0x3400584ef0eba))) (q (q (w 0xfc00184f50ede 0x5436c81b6807f 0x34001800b007e 0xc005800d0e72) (w 0x2e2d780448007 0xe52006c8cd0089 0x15e4101403f8af2 0x10e2bc85d68083)) (q (w 0x112040c579072d 0x155c02240878aa2 0x5162c580448113 0x1120dbc60f0089) (w 0x163c02242038b1a 0xdee2c880448443 0x8121cac5970089 0x15e410042058af2))))))) (q (q (q (q (q (q (w 0xe5e2da80448403 0x1121d6c5b10089 0x15e42e143db8d1e 0xfe62dc804487bb) (w 0x112297c5b30089 0x15e41b8454b8b6e 0x1546346804486e3 0x1122abc6870089)) (q (w 0x162402241f583ea 0x161630480448abb 0x1122c4c6150089 0x1844022458b8c32) (w 0xe461c880448b1b 0x1120f7c1ef0089 0x7f402241f383e6 0x7e60fc804483fb))) (q (q (w 0x1122c7c9dd0089 0x27bc0224591917e 0x16be2bc890e8b2f 0x1122d8ca9d0089) (w 0x2b8c02245b3956e 0x16de39880448b6b 0x1122dcc82d0089 0x77c02241dd83ba)) (q (w 0x170e2ee804483bf 0x1122ebc6230089 0xf7c02245dd9406 0x1806597804487bf) (w 0x112304c9b10089 0x8d4022460f9632 0x18464348044846b 0x11230ac87f0089)))) (q (q (q (w 0x2e64022406180c2 0x188e5c280448c33 0x112330c74b0089 0xe9c02246879462) (w 0x15fe2bf8044874f 0x112346cac30089 0x11e4022468f92ee 0x41e083804488f3)) (q (w 0x11237ac9690089 0x29a402241c7838e 0x29e05380448e43 0x112209c4130089) (w 0x292c02247239242 0x164e2c980448e63 0x1121ebc3d70089 0x2824022473596a6))) (q (q (w 0x2d605a80448e7b 0x1122f0c5790bc1 0x15e452b46df8dbe 0x1d164e380448e83) (w 0x1123a4c9b30089 0x103c022474b93b6 0xe1e1c38044881f 0x1123a9c9290089)) (q (w 0x15e458e40459266 0x15e62bc89c28eb3 0x1d96309832f0da1 0x2e2216ac75705a9) (w 0xfb23abc5c1083e 0x1a444fd8101094a 0x1da624f847087db 0xf52379c38d0de5))))) (q (q (q (q (w 0x26521eac66909da 0x2e605c810105b6 0x2323b5c1a90495 0xc1b8408d8006) (w 0x1dbe00188ea86e3 0x2222191c0030645 0xc4d347738006 0x98e00182628f03)) (q (w 0x23623c3c0031119 0xc46e47918006 0x28e00180a28f47 0x259a280c0030a01) (w 0xc1e747b38006 0xd660018358879f 0xf623e4c00312b9 0xc1aa43d98006))) (q (q (w 0xa36001828c86ab 0x16e23e9c0031201 0xc07745b98006 0x77e00181de81df) (w 0x2532152c0030549 0xc4bc47f18006 0x20960018a42901b 0x101a169c00305a5)) (q (w 0xc34344078006 0x20b60018a608d0f 0x1bd2083c003020d 0xc4c346f58006) (w 0x21a60018a0a907b 0xf5a398c0030e61 0xc56343d78006 0x21fe0018b2c90e7)))) (q (q (q (w 0x270205ac0030169 0xc49148838006 0x22360018a809113 0x2ea244cc0031655) (w 0xc58648a38006 0xdd600183749157 0x1d6219fc003067d 0xc5db47598006)) (q (w 0x1ace00186b29163 0x235245bc0031771 0x9c452740038006 0x22fe078894e9173) (w 0x232466c3090f5d 0x3f416548cf81fa 0x236616d8a9a91ab 0x22c2456c8cd1159))) (q (q (w 0x14041a548b1865a 0x103c0318500919b 0x6dc05383a691bb 0x4c401f88c4814f) (w 0xe9e43481328263 0x1e1a451c4ad1145 0x198c434817f0652 0x18c09947878caa)) (q (w 0x17b42c2862c91c7 0x183404648e784e6 0x239e2a588e691d7 0x82c434825b0695) (w 0x23b616d81d703ee 0x24063c88b750119 0x1772487c1b70d95 0x1a7c05349138be6)))))) (q (q (q (q (q (w 0x1d2c06a83d6814f 0x248617a87ae8e97 0x248e2ab81b70d99 0xdcc581844d08b9) (w 0x13e438f444d8cda 0x1c7e38e83790bea 0x249e00580870e89 0x24a63f682370f9d)) (q (w 0x249c499c9031151 0x1b54457493984f6 0x75c4568939127b 0x24fe1718a369273) (w 0x184c38ecaf10e39 0x185e30989af0c2e 0x106428f83af0e81 0x1acc046865b0d4e))) (q (q (w 0x1a243c886170d12 0x2d2c44f808f127a 0x89c171878d16d2 0x215413985bd044a) (w 0x22a40eb80e71102 0xaec52e893914e6 0x6c4456806504f6 0x1fb44948a21032e)) (q (w 0x147e11b87ec875f 0x185e3f6827b1265 0x11e435482730e39 0x24f42de81b71246) (w 0xebc1898617115a 0x116a359c51f0f9e 0x2043e4843101a2 0x22344fa81bf039a)))) (q (q (q (w 0x1c761b9866d00d2 0x2304218819d08b5 0x1f3c2de83730e3a 0x19b423e86b30a3e) (w 0x28445da47418c2e 0x25bc3d748818cda 0x1d0446184310cda 0x147c3e786170b7a)) (q (w 0x25f4486474188fa 0x1a413982e3094e 0x186c54187070f5e 0x185c2de8741112a) (w 0xd2a253c51f0f9e 0x1e3230dc2e302ee 0x9cc3d7861b0e0a 0x13041bc470784f6))) (q (q (w 0x22bc05e868908b6 0x65c58f86d50536 0x1c7401f8a211102 0x9ec45684310942) (w 0xe3a260c66d0b7a 0x2544066438f848e 0x6c40cf829b0e3b 0x27d4437838b1442)) (q (w 0x43c260889f0102 0x9ec03288550ec6 0xc4c3e78707112a 0x1ebc274871e8983) (w 0x65c05e8b1f089a 0x14144378a210536 0x22bc3c6866d04f6 0x1f3c38388950b7a))))) (q (q (q (q (w 0x1acc25384c10626 0x1fb41d7851f0c2e 0x1d8e49088388e83 0x1c7a3c6c3af0632) (w 0x10643d786cf0a36 0xa6c0cb80bd163e 0x1a24336827b1442 0x1e344578741113e)) (q (w 0x129c38388950982 0x1f3c30b85bd0d66 0x1fb41d783130a3e 0xa4c40687ae875f) (w 0x16f45cf8a6d002a 0x262220cc2d904e6 0xc4445e80150166 0x234152825100b6))) (q (q (w 0xcec20c8b41164a 0xb641398a9b173e 0x208445682970d62 0x22b449e85bd075e) (w 0x28f4280840e8167 0x166c0fa82d904e6 0x6cc54a8b3f10de 0x1fb405988a90bc6)) (q (w 0x2ce1d78821115a 0x2cc3e789e30ec5 0x23b410040b38fda 0x9e441c82cd16f2) (w 0x6942d1890513c6 0x1a2c3f688b10f9e 0x208419680b305b6 0x178c5c14251875e)))) (q (q (q (w 0xcb4083882c8677 0x41e08082db036e 0xb6c1968a450c31 0xebc41080b30d16) (w 0x1a41c9440f84a2 0x41c16e86df0dea 0x48c3438a9a8833 0x7f4046841f077e)) (q (w 0xe5c49383770586 0x6dc2da801500be 0xfca00ac0f901fa 0x69400a88a91522) (w 0x22b407e84190f9e 0x7741f988a8802b 0x5443783930b5a 0x3f420c87cf034a))) (q (q (w 0x1fb41288107081e 0x2cc1d78821115a 0x1eba00ac8ad127a 0x5600a88090602) (w 0x16dc2b7824903fd 0xe4a059c927010e 0x5fc5564107935e 0x9261418b368247)) (q (w 0x6da128c1ef070d 0xb0e23886d1007e 0xa2c0de82df0559 0xe1e2dd896486ef) (w 0xab614482d70559 0x844107804d0dcd 0x8460438232809b 0x240200ac3050029)))))))) (q (q (q (q (q (q (q (w 0x543d743af8d52 0x3646e800c802b 0x21a40f889eb12ad 0x106613788d8881f) (w 0x38a20fc6471689 0x1dba071c00f000e 0x94253c373095a 0x8cc1dd802715fe)) (q (w 0x15f2012c5bb06e6 0x2422260c3ff0806 0x126c56d451f8912 0x16ec25381a28b6b) (w 0x1942d184c08c2f 0x200c4d6850a8c33 0x12a44dd80810862 0x142e336837316e6))) (q (q (w 0x12a42758b270101 0x19b4285837316e6 0x1a1e18487a68a17 0x9cc4a1856b1735) (w 0x16f42578069161e 0x1bd6139893e8d67 0x222a383ca211031 0x5438fc6d90d0e)) (q (w 0x125419f8b648e83 0x1acc3c2850b10f2 0x19414b888f0e82 0x1b54445450b8b7a) (w 0x142c3b1c6870e83 0x19426085a110ce 0x1302285c6190f8e 0x19428588850b36)))) (q (q (q (w 0x151447b82a88a17 0x142c2a388850c82 0x278c18387e48c33 0x18643e382f71062) (w 0x1bbc02a476f8e82 0xe8c00f86dd0412 0x160c14d870513ee 0x2c0443c84910532)) (q (w 0x168428f887d0d12 0xff4032803f10ce 0x1d54200840307fe 0x18fc320884700f2) (w 0x142c3b7888f0a9e 0x1e3648287c68ddf 0x190438287850d66 0x221437786070fca))) (q (q (w 0x202303c50b0a8e 0x181c43c8b73067e 0x142c2a388850dde 0x222a19fc76f111e) (w 0x1e343f246078db2 0x1b6444583070c32 0x142c320833f002a 0x142e31f84c0867f)) (q (w 0x3c4234461988c6 0x1bbe58a836a8d67 0x1e9a2dac5ad0b69 0x1e363a0876f93ce) (w 0x165418985150585 0x1ecc07381011032 0x21f421885510a2a 0x1e3444742c3867e))))) (q (q (q (q (w 0x21f443c84310586 0x125c2448491002a 0x16d43c2839908fa 0x11523c6c3fd07fe) (w 0xf54276887d1396 0x19a420083ff0956 0x1e9c36b80148f4f 0x1bba3d3c0650e82)) (q (w 0x10bc14c81ad0336 0x12ac16184630c86 0x1e9c447871f002a 0x1d5420083ff087a) (w 0x1941ae88470782 0x1d5632d86228587 0x39c0808a2f1031 0x19410487550f66))) (q (q (w 0x82628a84a5067e 0x239441886ab0c45 0xcfc3a0888f0412 0x181a104c33f0b86) (w 0x82400a85c38b86 0x21e41b08b65110a 0xe74025835d0586 0x16d43c2878d0746)) (q (w 0xffc1fe80650b5a 0x170a025c399067e 0x169c5294209867e 0xff410488850587) (w 0x1f92104c49707fe 0x16dc41885fb141e 0x222c2eb8273064e 0x1f1c19f854b0db2)))) (q (q (q (w 0x1c1a2e1c88f0096 0x19b42b981970e92 0x170c442852f010e 0x1f1c19f820910f2) (w 0x181a104c88f0096 0xff41ce40a7814e 0x8241ae849707fe 0x169c05388848413)) (q (w 0x223c293833f0412 0x2d641bc40a78dae 0x8261398887154a 0x6cc32181110539) (w 0x21f43f2846308d2 0x1e9c1ea83070f0a 0xe741ae836110f2 0x82444285a70746))) (q (q (w 0x10041ff83fd11ce 0x29c00a87410a96 0x19419f804b0f8e 0x1d04218876e8223) (w 0x12443c2887d10f2 0x44423e849b0912 0x18245c086d08223 0x6dc4698791036e)) (q (w 0xcfc2a58111111e 0x5402587c70732 0x2438a404b814e 0x52053c0130022) (w 0x5f400a41118952 0x826276801482fb 0x5214ec4ab0029 0x13d400a43d58a52)))))) (q (q (q (q (q (w 0x5e60bc80148953 0x52255c4ef0029 0x13cc00a44ed89e2 0x13ae275801489df) (w 0x5220bc4170029 0x144400a44f18a2a 0x13d6289801489e7 0x52288c5190029)) (q (w 0x14ac00a45138a2e 0x145e29680148a2b 0x5220dc41b0029 0x14cc00a441d883a) (w 0x108621080148a33 0x52294c5390029 0x12bc00a452b8a6a 0x128e2518014895f))) (q (q (w 0x52252c4a50029 0x14c400a449d893a 0x60e0c180148a5b 0x52270c4e10029) (w 0x139400a44e389c6 0x143e287801489cb 0x520bac1750029 0x61400a417382e6)) (q (w 0x6060c08014830b 0x52298c5430029 0x14f400a45338a76 0x14e629f80148a6b) (w 0x148200ac5410029 0x149c29145218a4e 0x108e29384228a47 0x12da25ac5270969)))) (q (q (q (w 0x149c25844b78a4e 0x149e10489f28963 0xa29dc41516dd 0x5fc45c400385b6) (w 0x48e171812282ff 0x242229ec5c10de9 0xb8c006453f8d02 0x103e171840e801b)) (q (w 0xb022a0c3d11675 0x1a0428f42c18b4a 0x150e17187588a3f 0x2ca245c48b0a09) (w 0x1a0c5a540b38016 0x170e0c185308a0b 0x2d8443e4607895e 0x18c2341c4a30c47))) (q (q (w 0x1bd604687730b1a 0x14cc298815f030a 0x1d2627886ca8e0f 0x192e20083ff0c95) (w 0x1d561ff83fd0585 0x13c45ad47598922 0x1004285853e8edf 0x21f4244850b8d02)) (q (w 0x106c319478d8b42 0x10041ff86188f4f 0x192c43c46198d02 0x142e2d0850a8c97) (w 0x1a243d7c4f115c9 0x14d405285328f9f 0x29c1458752814b 0x35427584e10e2a))))) (q (q (q (q (w 0x116e22d845501c2 0x72c0e880dd16b9 0x16441eb83bb076a 0xeb4088874b06e6) (w 0x116e1ae845a87af 0x7743a5c6d5111d 0x142e28586871116 0x1f1a3a9c5a70c31)) (q (w 0x223c02988190dbe 0x11a43a083a301e2 0x142c44285a70ea6 0x1e1443383930cf6) (w 0x127414e811110fa 0x10041ff83fd08fa 0x116c44747ed8d0e 0x118c3a0839d084a))) (q (q (w 0x1a1c20083ff07fa 0x122402588010ce2 0x1b44210879088b7 0x1fb42d3845a88c7) (w 0x105c27585329013 0x20b62188a749043 0x2b94418c741111d 0x154441684e1014e)) (q (w 0x1ec03c880916b6 0xf141e183c100fa 0x200433886871042 0x219c44287ed0096) (w 0x6dc4d780a69013 0x19ec4478b5b15ca 0x1e440486750cee 0xf0c1e0807d00f6)))) (q (q (q (w 0x20263f68821078a 0x161405186d10e95 0x5427080a71446 0x20241cb841b0a66) (w 0x1a1c44587ed1042 0x151c33c84c08147 0x221405188098b36 0x16b41eb88668147)) (q (w 0x138405348398b46 0xdcc2dd85331376 0x19b43f688210836 0xa9c22c48478146) (w 0x1e3242ac43309c2 0x1e3657285570d12 0x1d8c4478855014e 0x1fb4051866d1042))) (q (q (w 0x1c5242ac84710ce 0x101c07d886f8386 0x1e1421887b30282 0x1e4244849b16b6) (w 0xf0c1e0807d00f6 0x219c0258801078a 0x1a1c3c68830880f 0x8a23c6c84710ce)) (q (w 0x20e42d087c703de 0x12c40081c30b32 0x11641ae8125073a 0x138429a887f08aa) (w 0x101c3c680a70866 0x219c025880110aa 0x2084051866d108e 0x28e1ff83fd0fda))))))) (q (q (q (q (q (q (w 0x7bc33c85a10b05 0x354558871503ae 0xffc14680e101ba 0x20040e583990806) (w 0xb7c40040d58096 0x142c43e40e18096 0xe6423e849d08de 0x16f407080d4824b)) (q (w 0x223a06ac0a3024a 0x1e433b867b0ede 0xf0c1e0807d00f6 0xff42da40e1878a) (w 0x18640ee412587fe 0x13c443e83930912 0x16b41cc8763111e 0x35605180d50f8e))) (q (q (w 0x70e25f84c708a9 0x29c275893b1409 0xdcc2dd89bb0386 0x219a114c66d0222) (w 0x356051822901aa 0x1302114c7731445 0x6a42d9428d8a8e 0x98c2ed87c70fca)) (q (w 0x155c0db825b0fa6 0xa341cb85970d1a 0x106c3b1888f0a22 0x28c07080d5110a) (w 0x219c404845a851b 0x38406a8885051a 0x2062146c87d0146 0x1d04078888f0dbe)))) (q (q (q (w 0x1d4c09287c708d2 0x444237878510ce 0x21f4146847d053a 0x2214343840107fe) (w 0x38605180e101aa 0x13c4146c763111d 0xed2070c0a301c2 0x143c1c883df06ea)) (q (w 0xdea201c41b0222 0x29a203c6310432 0x16342c2808d09ea 0xed41de836d080e) (w 0x106c08880a31392 0x29c275853086db 0xeac04681c302be 0x19e08880a300ce))) (q (q (w 0x199443f82a31111 0x12fc26384f51292 0x19c1df83750992 0x28c0a2858d0aba) (w 0xdb420d81110ce2 0x19c1ba83be828b 0x18c43e9826709ea 0x44433880a3028a)) (q (w 0x20c2033c36d0836 0x161431887d30a22 0x1f1c433841b00ce 0x16642d485a70b36) (w 0x354442868701c2 0x1dcc2cb40678146 0xcfc3b1888f0a22 0x200402588670836))))) (q (q (q (q (w 0x222c36c80a300ce 0x14443b940678d0e 0x192a06ac0150147 0x81c33040e180ce) (w 0xf041e180e116b6 0xf1403c807d00f6 0x29a0a2c6871062 0x10dc21c835900c2)) (q (w 0x223c2d884f108e2 0x7bc38f84a30ec6 0x2d6c2a883910b1e 0x1f403d807901c2) (w 0xeb41e283c30782 0x1672030c1450f8e 0x223c0db81dd020e 0x72c54f856f0ec6))) (q (q (w 0x19bc03380870a5e 0x184433804b1002 0x41e0e8886e81c3 0x28e4083800b0ae5) (w 0xe7425284f106ba 0x223c3c2855716ca 0x19f43b181250e3e 0x124404383ff07fa)) (q (w 0x2004337806710f2 0x3843e385ad0096 0xab2092c06110ce 0x19c2b98a9f0066) (w 0x219c02588010cde 0xffc1fe8b468067 0x16b403388790922 0x18443380e10f8e)))) (q (q (q (w 0x1994354828c81c3 0x15b42fa80a70876 0xcc08380e11376 0x20641ed82890016) (w 0x12c400866f024a 0xce043806110ce 0x12e033875910f1 0xe44251841b0769)) (q (w 0xe4425183b480c3 0x41e28886d081c3 0x21e420080e11651 0x1c7c20d839700ce) (w 0x123c0308b5a824b 0x1f403d80790902 0x21e41e283c30782 0x2bc2030c39700ce))) (q (q (w 0x29c3d184151642 0xe441ef89af0c12 0x223c5ad8819036e 0x1e433b867b0cfa) (w 0xf0c1e0807d00f6 0x1d2a053c397078a 0x222c1f8862b036e 0xe4431141458d0e)) (q (w 0x21e420083ff077a 0xe044ba868300ce 0x21e420083ff028a 0x219a0a2c03300ce) (w 0x1c7c0a283970096 0x219a025c033110a 0xff42cc839714a6 0x2214033887907fe)))))) (q (q (q (q (q (w 0x2b5c2b041458066 0x219c0db85a706c2 0x18d433b80a7111e 0xcc442806710f2) (w 0x21e2053c1450096 0xcc44280670eaa 0x5140928866828b 0x106a025c04b014e)) (q (w 0x12c343888b0db2 0x12c16188668097 0x19c43c83ff07fa 0x1e02025c033110a) (w 0x14c431586330a26 0x25d41f783f10a66 0xe5c20d8061077a 0x12445ad88670722))) (q (q (w 0x12c23e8481091e 0xf0403e807b00f2 0x19c43c83c50786 0x106c00a40338066) (w 0xcfc57488008097 0x61400a40338066 0x184c0464061883a 0x1e60ba808c80cf)) (q (w 0x203418186d90f69 0x1e7203dc28904e6 0x1ee03d807d8602 0x16ac33286c504e9) (w 0x15cc54f83f1089e 0xa2c1bb8555131e 0xb7c02d896d040a 0x19bc3c8832f065a)))) (q (q (q (w 0x15ec15e405b8396 0x109c078864508ce 0x1992053c67d092a 0x20ca092c4cd099e) (w 0xacc2c04145898e 0x1a84205415f8c82 0x99e0098ba083a3 0x9d63528a5b0efd)) (q (w 0x74c0c682d11739 0x1174094811f0062 0x199c18386b71612 0x1a94328865b0cba) (w 0x65c35086a306f2 0x19642f9884f04ea 0x47e35086a306f2 0xc1c01880e303a5))) (q (q (w 0x17cc42781d108ba 0x196c32c8667052e 0x1a843518379087a 0xc418381d28253) (w 0x24dc07185ff109e 0x1964333820908ba 0x1a8435183790cb6 0x38c14e8b0881c7)) (q (w 0x47a071c6670412 0xc24094411f852e 0x15b42de811f021e 0xde432c855b1556) (w 0x47e33386a10d46 0x19642de85f30925 0x4a635086a306f2 0x1a8c08f83031551))))) (q (q (q (q (w 0x1b5c071411f8d42 0xaac094830d0612 0x196c08f84f708ba 0x199c35086a306f2) (w 0x47e555857481c7 0x199c2ad837901c6 0x38e35186a10cb2 0x4a63d587050ee9)) (q (w 0x8bc0ca80bb079d 0xbac17481d7026e 0x253c18c867f01ce 0x2e5c2588538826f) (w 0x4bc195858707da 0x196c32e82cf05a2 0xd2a0e8c2db0ca2 0x8e2117c2c70ee6))) (q (q (w 0x8bc0378195010a 0xd5429c84b1026a 0x3f408080f9172e 0x197432c82db03a2) (w 0x65409b879c832b 0x1a4c32d865d0cb2 0x1e7c05e83ef07d2 0xb3412a862e832b)) (q (w 0xd2443481370f3a 0x19640ca8343068e 0x1a4c328865b0cba 0x4a43cf80bd07d2) (w 0x1a8c35086a50612 0x15bc071830d0d3e 0x17fc2ba837d06de 0xaa418386670cb2)))) (q (q (q (w 0xc243cf41378cb2 0x1a9409b827d032b 0x20d431d882e826f 0x4dc14d864304fa) (w 0xdbc1ae80e30d4a 0x196433385ff0aea 0x241aa811e81c7 0x156c07180110026)) (q (w 0x1a8c35086590cce 0xe4a071c3031592 0x47e39a81f5020a 0x4de002800f03a5) (w 0x74614c827d0f3d 0x7420e9c4170a61 0xc2435280e3032e 0x38e18183090f36))) (q (q (w 0x287a01bc033006d 0xcc50341d18066 0x8e601986e6845f 0x1fa13ac0330e35) (w 0xcc375407f8066 0xa3601986f68517 0x2a8a151c03309bd 0xcc0b642a98066)) (q (w 0xab6019831482db 0x1352159c0331685 0xcc1b142c38066 0xc36019835285a3) (w 0x236a18ac0330a09 0xcc1e5433f8066 0x1460198050868f 0x5b2019c0330099))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc52f404d8122 0x243a0b6c6751402 0xe5c20143498aae 0x10c42a883910ed2) (w 0x10cc270886086a7 0x19b458f814686c7 0x6140ba86f4828f 0xdbe18087b686db)) (q (w 0x14c41de884d12e9 0x128c1c8836d01c2 0x18b2070c41b072e 0x4ba1bac08d0c1a) (w 0x22aa1bbc0dd05c2 0x176411a8137031e 0x2c7c4dd85eb0d5a 0x224a09bc0870b0a))) (q (q (w 0x1f4c318418f891a 0x1a2427886ce846b 0xe062e087a686fb 0xe462fe85ef0ff9) (w 0xe760be84e50a71 0xeae21085291199 0x69c12e825f03a1 0x14c1608ad51542)) (q (w 0x108400a43ad83c2 0xf0607189c4877f 0xf0e0ba81850119 0x18ba131c2630c5d) (w 0x1e4447e8421036e 0x13c423843c58626 0xf3e1f784fe8797 0x288a1efc08f0629)))) (q (q (q (w 0x267a1f6c5c104e6 0xa244b943ef8b82 0x1d9403c801487fb 0xffe20d84f100c2) (w 0x41e3b98341020d 0x180c210879108f1 0x16dc0db8af10c62 0x100e36a889a8803)) (q (w 0x15bc316825513a1 0x16c198888284ab 0x16f4139834b065e 0x2244485405b8396) (w 0x128c1ff41cb8da2 0x15b41f4862a87ff 0x102e2d08b1a880f 0x2b844028a791039))) (q (q (w 0x35c067872e882b 0x8c01082a0886f 0x177c0d0833e8543 0xe2c38e44398bca) (w 0x17242e3840a8877 0x116e2df8964889f 0x14c2249c8e51081 0x5e620d8179095e)) (q (w 0x8e40e886f90de5 0x1fda260c0f101da 0x13408b407d80fa 0x60c1a5404d822a) (w 0x1e6c11b8798898f 0x1192264c2f105e6 0x15ba158c6430562 0xc143f744cd810e))))) (q (q (q (q (w 0x99443444cf8f62 0x1fe417a879a84cb 0x20fc17a87b489ab 0x10bc079846489bf) (w 0x1e644f1879e89ff 0x18aa282c30705ee 0x14143da450b8836 0x16f43d845058daa)) (q (w 0x1e640cb8a0f044a 0x19fc18381d70532 0xbdc1718273032a 0x656282879704f6) (w 0xea2294c2f30f31 0x12bc3694195832a 0x1e6c18183a88abb 0x3c417d4195832a))) (q (q (w 0x9a17dc1950eea 0xbec1d440278b76 0xe6c048803685f7 0x45c08a802311ae) (w 0x27e40638a5112b6 0x1234078867d084e 0x149c3da402384f6 0x1bf408884570daa)) (q (w 0xda201bc35d0f56 0x18fc57c840b0b36 0xdc23484670d7e 0x166c58187b0806f) (w 0x1e9457c81110b32 0x246234839f0d7e 0x14a208ac5bf1605 0x44408a87b11206)))) (q (q (q (w 0x44c04b80910dfa 0x1eac13d894f0f3e 0xdc3cb82b3032e 0x2fc36e870b03d2) (w 0x1e840c484090e22 0x1cdc02680bd0186 0x2c1c18e831b0046 0x123417d879b0b2a)) (q (w 0x1b5c0ca877501e2 0x9ac54940378cfa 0x4543d889030f32 0x11c02787a50222) (w 0x9ec3cb80370232 0x2f401187ab03ae 0x13406182b3032e 0x1e8418d86d7091a))) (q (q (w 0x62439b8595063a 0x3c417d879b160e 0x1e6c28281950eea 0x1e6c13d829905f6) (w 0x105c29c402385f6 0x13618c8a18806f 0x105c29c81670a49 0x106c298409187a2)) (q (w 0x12ca05fc111012f 0x44e29c85350836 0xd6208ac41d0119 0x5cc0464117886a) (w 0x16fc22641198302 0x10c434483ca82e7 0x18c46641e9893a 0xb74111840f04d7)))))) (q (q (q (q (q (w 0x36398800c8567 0x140416e840f0695 0x86416942fb80c6 0x1f0a169c65705f6) (w 0xd2a17dc89b01b6 0x9cc111840f058a 0x1482111c2dd05a6 0x1b5c39742c5897e)) (q (w 0x4ba18cc0d105a7 0x21a416e8123119e 0x7ee0fd87ac8247 0x168418dc679152d) (w 0x275218ec4890716 0x88e1118549065a 0xc3a132c265081d 0x36c18c430f8612))) (q (q (w 0x9cc57a88cc81b7 0x88c16e82d301f2 0x275404642d384ca 0x4ac1acc0fd058e) (w 0x7b406d82d300ba 0x99411182dd03e2 0x1f4c1a088d480bb 0xace16e82b301b7)) (q (w 0xb4e15981f106b1 0x18f202ec05d0565 0xd2c22f82190962 0xacc13282dd13aa) (w 0x12c4099435985a6 0x1741ac850100c6 0x1184169826505ba 0x14041a0857880bb)))) (q (q (q (w 0x88c16e805d148e 0x4ca02ec00d04ca 0x23321acc069095e 0x99416e80630432) (w 0xfdc04842198566 0x5fa1b4c0770123 0xd0428081490756 0x4ac099805d148e)) (q (w 0x99416e82d30432 0x8b42de87b1073f 0xb741328a470682 0x9b43d243cb8432) (w 0x1741ac81d70796 0x99400682b305a6 0x7ea02ec39f05ba 0x4cc095805d094a))) (q (q (w 0xacc0f682d30432 0x7ee36b82dd04ca 0x22ec14f830716ad 0x22d4252827d0db2) (w 0x229c1b788111082 0x8b419085bd03f6 0x4cc11182730696 0xb7410c812b017a)) (q (w 0x17602e826505a6 0x85403185010595 0xda20fdc05d05ba 0xeac527823f0292) (w 0xb740fd812b0062 0x9c402e895710d2 0x21a409542158a02 0xe9a10cc2dd12ae))))) (q (q (q (q (w 0xc243d2422392ae 0x21dc36a822d90ea 0x34410c42659162 0xa7409a427181f2) (w 0x10b4233429f8306 0xb4e1af8b4c8567 0x9d437880550745 0x8c417440558716)) (q (w 0xacc16980550d3a 0x214c420840d04fa 0xc4c2808321011e 0xb7408782070696) (w 0x5c10f85990cf2 0x7143fa8863005a 0x73445a85470716 0x15600688b100ba))) (q (q (w 0x28ac20f864f0599 0x1543c388b70686 0x85c16e86d7114e 0x22c40188035118a) (w 0x125c073805d039a 0x204201ac00d007e 0x22c414f80350dae 0xb740e480310432)) (q (w 0x14c201ac26500ba 0x1404210802b8056 0x87c16e81bb098e 0x140202ac18300ba) (w 0x7160c184c7077e 0x36402a83d90a4a 0x60c14e829f0c7a 0x17410f82dd0dae)))) (q (q (q (w 0x9c4006803f118a 0x2bba02ac0350d7a 0x191c32a88b7023a 0xc845a889530696) (w 0x6fc10b821f05ba 0x22c4408849300ba 0x47602e8197037a 0x474132c8b10e5d)) (q (w 0xd6138803500aa 0x227409986d70429 0x255c165898b10d2 0xb7414980f9020a) (w 0x10841b4817e80ab 0x131c44d85010612 0x227436b86d50306 0x6440dd89df1162))) (q (q (w 0x85c10f82dd0eba 0xeac527411d80ba 0x60c26381350a02 0xb4458889d0dae) (w 0xd402a811d0062 0x17410b821f05ba 0x15616e8222806b 0x25f201ac5c10069)) (q (w 0x269431e87c90fa6 0x251443482dd095a 0x34098808104e2 0x1d6c0eb831c823b) (w 0x1f4c4be822b0e32 0xb7402a863d01ce 0x34098894510d2 0xc620bfc11d04e2))))))) (q (q (q (q (q (q (w 0xc7407382191162 0x34098875b0e32 0xb7411581d704e2 0x9cc08e817f053a) (w 0x4c619588d4823b 0xb740c680db12f9 0xb1c4ea40db80ba 0x3f43e9808d0456)) (q (w 0x4740bfc0310432 0x36c4a2805d05ba 0x6363ab84b0823b 0x251402e82dd02fd) (w 0x33c3d5417f806a 0x5fc3ae80f90432 0xd601a80db023a 0x21a402e82130695))) (q (q (w 0xc4206dc2dd03e2 0x1b5c1d5411d8a86 0x1b641d5417f9176 0xc1c11f8a4f02fe) (w 0x21a402e821305ba 0x474072417f83e2 0x47602e82ab001a 0x47421b86d5061d)) (q (w 0xd421e817f1296 0x4cc109821703da 0xc416e81f110d2 0x36c190832d0a02) (w 0x36e02e82190556 0x214a08ec18d098d 0xc7438c402d805a 0xeec09180310eb6)))) (q (q (q (w 0x22ac073821703ae 0x40404081ed01f2 0x1740f880db001a 0x22ac0468081023a) (w 0x3e407e8101058e 0x7c40f6821301b6 0x10f402e800d05ba 0x26343ff40db806a)) (q (w 0x39c07e8b490fa6 0x72401888070432 0x3433c805d05ba 0x47623e80db006a) (w 0x65c26c853d0e31 0x1d8410387290e66 0xd4006805d023a 0x1b54132411d81b6))) (q (q (w 0xc1c2de81d48247 0x8ac02e81230f86 0x36c16e81310fa6 0x108208ec11d052e) (w 0xb601683b30962 0x140426385c10961 0x10f402e811d005a 0x4c43e9822b006a)) (q (w 0xb645b80db05ba 0x19cc29c81450a49 0x24403b8309029e 0x85428082c9149e) (w 0x22c425884c70756 0x6fc0de81930a7a 0x17400381910376 0x4c43e98035087a))))) (q (q (q (q (w 0x1e45b80db05ba 0x10f429e84b10429 0x262c06d82cb006a 0xb414982dd01f2) (w 0x10842984007800e 0x131c29284bf0a02 0x1f4c0c188b1038a 0x1c06d82dd0262)) (q (w 0x22cc26c8874805b 0x65c07286d90612 0x1de0de81bf087a 0x2463d286d71419) (w 0x65c03b813502ee 0xb4003805501f2 0x6fc00688b1006a 0x8ac2e082dd00ba))) (q (q (w 0x36c16e81310fa6 0x14f4458809080ef 0x36c006805d032e 0x4d40bb8035005a) (w 0x1ce2048c00705ba 0x4d40bb8091039a 0x15407c82dd00ba 0x992048c077000e)) (q (w 0x244018875b0a12 0x39c07c802d00ee 0xd402e800700aa 0xcb41ec8522800f) (w 0x198c23d8031094a 0x86402a82cb12c6 0x1a444ef8105007e 0x4c400380030202)))) (q (q (q (w 0x17400682dd01b6 0x874090826a8007 0xb7400181fb00ba 0xac0a585308007) (w 0x60403180a9026a 0xe5c1c98394800f 0x28ea006c745036e 0xb6419585010fa6)) (q (w 0xb628180148057 0xc61a5817d0621 0xd2a01ac49d1249 0xf9435a40558786) (w 0x1e4436483be80bb 0x1de30983c300aa 0x572016c02d08fd 0x106c08883d70102))) (q (q (w 0x2a62aa845a8123 0x21ca06dc41b0a65 0x2d7c55340e5832e 0x3e63fa85f31722) (w 0x79a080c6d50fe5 0x4162be8581048a 0x248a08ec4ab0f31 0x12a44b541218d56)) (q (w 0x13dc35d41238cce 0x51633484d1154e 0x2cfc3f182d901c9 0x1fac559840b0f72) (w 0x2d7c28d851d0bb6 0x1fbc2cd8547028a 0x257c302860b01f2 0x19434f8bbb0bae)))))) (q (q (q (q (q (w 0x1fca072c32d0d7a 0x13cc07280f98db2 0x1a2c19686a90d9e 0x102c3f1414b8fd2) (w 0xdf40bfc0bf0fd6 0x19415284f90db2 0x63649185470fe6 0xdf41e184eb02fd)) (q (w 0x6343cc417f9246 0x1fbc302860b154e 0x192433689fd12be 0x636072868b065a) (w 0x1e620c8c6a70e99 0x1cc188419385ea 0x1b3c4fe8511011a 0x151c302817e8377))) (q (q (w 0x19449189fd12be 0x18ba0bfc68b065a 0x6f636085110ee6 0x1d940e2c3c30a71) (w 0x1f741f88a148393 0x72432d86ab037a 0xfea0eac4eb082e 0xde42fa81930376)) (q (w 0x105c0ea817f0fde 0x64455386d909d6 0x3943f9814b031a 0x1a2c19682970fd2) (w 0xccc3e9805481cb 0x52e345832d05b2 0x2fa0bfc3090f31 0x286a0c6c17d0956)))) (q (q (q (w 0x5fc3f940e581ca 0x26ec55340e581ca 0x16ec1b984f709ce 0xaa0ddc6690782) (w 0x402015c1f507f2 0x7563fa810182fe 0x1e620f3c33900a9 0x3943ec81ed8602)) (q (w 0xabc03d81e681cb 0xff43b9407b8512 0x64c3ee41e7898e 0x1540b287728327) (w 0x262c5bc86ab0d9e 0x1b5436c87f50d16 0x7ee14782f70fe6 0x1dcc31385110a71))) (q (q (w 0x1fd40be8031020e 0x1fcc05886d50db2 0x7ec3ec80e50612 0x1f720fdcadd0f32) (w 0xcb40ea421391de 0x16b455e41d583f6 0x79e19681e683f7 0xb6c3bc89cd0325)) (q (w 0x3940ea82d70fb2 0x19f42d1891a81cb 0x1bb4033862c8327 0x19e1b8827313aa) (w 0x84a0eac25b041d 0x84e3cc831705ea 0x83210ac2871715 0x9d210bc019003e))))) (q (q (q (q (w 0x111210cc6950d2e 0x3dc22785e907ce 0x1c0435a81571482 0xd443928a7f160e) (w 0x78414c819b16ce 0x5e43f18a790182 0x31c3bc86d90162 0x19f413d82130f32)) (q (w 0x1f6c56e87d90e7e 0x16da10ec7df01ca 0x6dc005810711fe 0xbd43ee8699043a) (w 0x1e6436a87f50db2 0x3943ed8a790fde 0x3da10ecadd0fb2 0x7740eb839308c2))) (q (q (w 0x1b540bc87f5124e 0xa640cd86dd0e02 0x1f7c39f8645045e 0x3943ed827b0cfa) (w 0x86210fc7ef0ef2 0x1f7c39f821f149a 0x31c06080c904f6 0x1f6c53c82130f32)) (q (w 0x135c56e87d901ca 0x134c22084dd09b6 0x2bd2060c213043a 0xc4c3c8859501ce) (w 0x1f6c139861b0193 0x1ee436a87f501ca 0x31c3bc80bd0182 0x84c56e87d90f32)))) (q (q (q (w 0xd634480348183 0x1002109c1690fd5 0x249c47982730a96 0x1f6c3588a5d03ae) (w 0x444237421981ca 0x29dc31288f3008a 0x196432e86490cb6 0x86418989230da2)) (q (w 0x2f43f48557036e 0x1fac2458778808b 0x3943ed849d053a 0x1fac245843a8433) (w 0x1cfc10c8a7706fa 0x3943ed867d0fbe 0x84a10ec0bd0fd2 0x29dc0c4818b06fa))) (q (q (w 0x2f43f48219043a 0x122c3f5418b803e 0x39c0558035019a 0xc4c52e85950312) (w 0x6343f1803f0316 0x1f7c39f84ab008a 0x3943ed80c10fd2 0x13c41c94045803e)) (q (w 0x6dc2a586d10c12 0x62e24880c08313 0x6dc41089af154d 0x84e34484f115ca) (w 0x84a10cc4e1154d 0x13c43448915007e 0x1fac24b847d0732 0x84e0c587e90912)))))))) (q (q (q (q (q (q (q (w 0x286a08ec4970239 0xfa42e142138426 0x19a459383c1105a 0x1de408e82130fe6) (w 0x122424d84970fd6 0x1ee208ec39908fa 0x140c28f421394f2 0x87e0588178843b)) (q (w 0x4ae09580e70b29 0x88e50e8b391679 0x302117c11106c5 0x127422c423f891e) (w 0x86429942458862 0x106c27887cf1042 0x6ec3f74219893e 0x5fc07c42658b36))) (q (q (w 0x3e4022879881f3 0xa64470817f0fe6 0x1f6c13d87e3023a 0x11608087f501ca) (w 0x5742fa80810421 0x26ec10c841b154e 0x1b64088822f0b76 0x19b41b981bb0fe6)) (q (w 0x1b640c6879881f3 0x284a08ec0450fe6 0x134435c84331666 0x3943ed827b0bb6) (w 0x77c2a382650cd2 0x11407c87ef023a 0x18b20ddc1010fea 0x182c10982730b82)))) (q (q (q (w 0x1f6c0dd8b5f028a 0x11407c87ef01ca 0x4043fa811d0d3e 0x14c42888114808b) (w 0xc5a072c3c30a6a 0xac415e4045808a 0x1f8a080cb0501f3 0x1de43cc818b043e)) (q (w 0x1fa411f80c1092a 0x1fcc0f687d9008a 0x10c425a404582fe 0x45650780448183) (w 0x30622e80c108ad 0x2ec417481550271 0x9f41e482310d3a 0x4e602c87ba823b))) (q (q (w 0x108a054c1bf0151 0x1794146414592b2 0x127448a41558bbe 0x1b8407a823882ff) (w 0x22cc18487b081eb 0xc1c08a879a8317 0xc1c02241158606 0x77e02c80448377)) (q (w 0x1120f6c2f30089 0x1c343fc421384de 0x87e18587f88433 0x8fe35583270d99) (w 0x47e08f81f50c21 0x1ffc24c818d0f35 0x7d624a88050936 0x1cf2132c1190029))))) (q (q (q (q (w 0xb8c263426b8826 0x35620d80d484e3 0xa1e56684a90f51 0xa1e14384ed16d5) (w 0x284102c97d0409 0x2bc42118849010a 0x441ab428d8c62 0x112004c0130012)) (q (w 0x13d43b941c18382 0xa961b686330a72 0xa1a155c41b0c0d 0x106c132428789ca) (w 0xac633c885c84cb 0x1af45c88b5f1551 0xb1e2fb80448567 0x101a164c4f10691))) (q (q (w 0xb4e00582cb8bea 0x15216ec6050815 0xb541ee821b03e2 0x156c2a382dd15e2) (w 0x86e1c5832d0732 0xac216ac9930f25 0x13cc5dd42dd8716 0xae015826a861f)) (q (w 0x27f43b285190379 0x854381426b8786 0xc7610a80cc8633 0xc14199c2370089) (w 0xd464cd877b0eea 0x6e56a801b1625 0xdf434484f10799 0x39c07883891142)))) (q (q (q (w 0x2dfc15e85830626 0x19f43208547116a 0x1b640c981e10b46 0x62a1abc3510daa) (w 0x85c0b543598b3e 0x1c4c38b86dd0516 0xd5e1ab835882d7 0x200c4dd84eb1599)) (q (w 0x22942dd8373045e 0xf021acc66d10ea 0xf02104c3590412 0x1254104889b0a4e) (w 0x194c5d142098936 0x13b427186331216 0xf042dd841b0c56 0xd6607186670be6))) (q (q (w 0x111c1afc3030f35 0x134c0c9863f0a4e 0xd5c10483c10952 0xc04172420986a2) (w 0x96c3da817d0696 0x23d42c183130036 0x1db40c9854f01d2 0x19f4157820910be)) (q (w 0x168c0f08351040e 0x1fe03f82608413 0x31c1b583e700b9 0x1b6c38887090372) (w 0x26041d282170dd2 0x1fc02980950132 0x7842d182c1075a 0x17612080ed0072)))))) (q (q (q (q (q (w 0xa2c02482170235 0xe3438987170dba 0x6c12080ed00ba 0x1762d181e10072) (w 0x1b9420d85bb0779 0x1b5452a409588fa 0x2540138917006a 0xa2c00b808f00d6)) (q (w 0xe3438987170dba 0x90402e847d0936 0x18e42a783890036 0x23d401c80e701da) (w 0x1bec1a781930b06 0x168c103867d01d2 0x8241ab855b03c2 0x3c437d401786a2))) (q (q (w 0x172013c1e10b46 0x23d431c83570ab6 0x160c07481930a9e 0xd3c01380170932) (w 0x168c37d83510cfa 0xe403f403583c2 0x229202ec24101da 0x12dc326866708ee)) (q (w 0xd74546884f0aea 0xd42bb805d0822 0x14c16083ad032e 0x9040b5838d0732) (w 0x15142a783890036 0x23d401c80e701da 0x1bec1a781930b06 0x7842d1867d01d2)))) (q (q (q (w 0x9c00b849906ae 0x26dc01f401786a2 0x12842188689124a 0x9e0e18ad88037) (w 0xd618389050089 0xc0c40581930c82 0xc04405405d8b3e 0x1b64459406b8f62)) (q (w 0x1762cf805d012b 0x2eb4402860b0565 0x1441cd8807088a 0x251c402409981c6) (w 0xe341198019003a 0x1bc404c87ff00ae 0x83404982ad0df2 0x204418981e10b46))) (q (q (w 0x14440340199646 0xdcc22987ff0036 0x15d41ae8445100a 0x1aec2698019032e) (w 0x2c8c40880e3021e 0xbdc18187f91596 0x160c2cf834f002e 0x1bec07380390cfa)) (q (w 0x15142d188f503c2 0x2b4c02e81930c7e 0x6636c859f0cd6 0x226c2b882c31469) (w 0xc1c43a82330b76 0x3dc02886d90aee 0x65c36e86e90e02 0xa6410a8217008a))))) (q (q (q (q (w 0x43c00c88e1120a 0xe433e834f002e 0x15140f085a30df6 0x15342a7863f0c82) (w 0x1fa00cc05d0326 0x6e10580930482 0x23d200ec04703a9 0x167c45a40518b46)) (q (w 0x10c41c484770d12 0x7842d1867d0b06 0x15e36b801908fa 0x39c0f085a30df5) (w 0x167c44b405780ae 0x15e00c848f00ae 0x8ca02ec0351135 0xdcc2538941004e))) (q (q (w 0x50433688751176 0x39c02e80350862 0x78433e827b057a 0x125c247847d002e) (w 0x15c36b80190db2 0xd65708804804f 0x37418189b710e9 0x1ffc565861680bb)) (q (w 0x10c40a0805d101e 0x15c2ad8027006a 0x125c247847d002e 0x92013c6d90032) (w 0x201c53c88a10be6 0x224c43688a50606 0x121c36c80270102 0x6423e848f092e)))) (q (q (q (w 0x77c4504019840e 0x962ed85f30bf6 0x167c45081230f59 0x1ec2012c019004a) (w 0x5e43d840278952 0x160c1c58871004e 0x5c0f085a30cfa 0x1bf42c140278032)) (q (w 0x7842d1867d06b2 0xe2c2c140578032 0x9c091805680bb 0x36a013c0190b3e) (w 0x2e3425784e309e6 0x19f402e805910e2 0x6400b81e10b46 0x17ec02285f30bb6))) (q (q (w 0x22d2012c025004e 0x17443b859f06b2 0x640f085a30cfa 0x1ffa012c025114e) (w 0x652013c80700ba 0x6400b82ab0952 0x17417b882e80af 0xbdc41b407f8b46)) (q (w 0x9402b867f00fe 0x932012c1e10cfa 0x106c15585bb09a6 0x109c02e8875095e) (w 0x22cc0ae889b0902 0x21d4257841b0b3e 0x19f401288a500ba 0x6400b81e10b46))))))) (q (q (q (w 0xaac48340258102 0x17400c80170162 0x11433e85a303c2 0x743194057846e) (w 0x12bc20d85bb077a 0x1142fb805710d6 0x17400c8017046e 0x7633e85a303c2)) (q (w 0x7600e8057112d 0x19b432f8afb094d 0x64c2a3801c80af 0x13ac53e8984803b) (w 0x106c155826f09c2 0x22d4591883a80ff 0x6400b807f05e6 0x12bc20d815d0b3e))) (q (q (w 0x2df203fc019002e 0x238415680bd011e 0x2d9c17981cf105e 0x55c07985450036) (w 0x2c1c53f819301ce 0x210c11d829d040e 0x1d442cf88710bee 0x168c0f0805d0306)) (w 0x1fc00b80190cfa 0xdc333003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,12282306713),(3,4381515513062185260665907021226080),(4,128657491853511),(5,15638241382),(6,9408947487359381061734),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(11,684607623412506665),(12,495452590369595433),(13,490262038547621160831930507305),(17,85770430505015),(18,7895764970381534224425),(19,4340930885603187432547520268894246),(21,8449514110451428171878),(22,534852967017326266604579364937),(23,125358554259597),(24,623979210639280910154205593696),(25,1159728594007875671700569129997916985918373894),(26,14227767348),(27,999920077313933408),(30,215511124738119),(31,13423403111),(32,819747502366670951),(33,1144045712696524903),(34,1409068),(37,999917878022242400),(38,4685864840329091760153),(40,495452588020785193),(42,855785096082735200),(43,1031449123533430937),(44,486445391383207977),(45,77077470437980217443352679),(46,35667370430758768689618982),(48,999917878022119520),(50,974901),(51,9408902454658622234727),(53,15301640244),(54,900803498022609028),(55,900812294115631236),(56,4612140932570844340265),(59,9408915956662418145376),(60,95668317323360),(61,77076031591943568415391913),(62,12214255668),(64,14362927207),(67,15369789542),(68,15772442726),(70,11678236816),(72,8449572673190710648928),(73,468396903785332753),(74,138553766740065),(75,990910678767501408),(78,65289927187904619238072468),(81,140202699268192),(82,999920078052008032),(83,36876037919385274512982041),(84,1031441426146468003),(88,121504424173621),(89,77078024074515998504714342),(90,73753182891128349166551142),(92,7969961814379738693785),(95,990909029500059744),(96,604181237950558181843465830497),(98,257522056795314166892698214405),(100,77076068417861226533937205),(102,207993875130454222513822023684),(106,9408812365624181522528),(112,8412683688093162455136),(114,9408830388270638940256),(116,531454995149824019),(117,12483272762),(119,108314177724548),(122,14456693229382109350876470473903882244),(124,292182262275129493440568803350),(128,292182262275129489041381335062),(130,5963320608758734235036160794886178),(131,140203705901152),(132,819742003801809042),(133,963857191877664914),(134,963870386419851410),(136,119311307448416),(137,67103500519891230627397728),(138,139098690723899),(139,117112149655684),(140,95668317397088),(142,2170381253509525802426912248741892),(143,4990076946455864889195126754312294),(144,140200484757606),(146,9076897086833690034331),(148,954848893110493234),(149,455610297135174820400791478325),(152,828762947891486873),(155,604185772123488610947104571494),(156,54407860475112470654386221),(161,619035913110464153747476168850),(162,71939794175223253010284641),(163,8560320698775345209508),(165,9408681751338846240864),(169,396351403905458184),(170,14499631789826468495405),(173,1107989974220185766),(174,8449581680390435315910),(175,35667149065308140458106903),(180,463924643527991334),(182,129204831051872),(185,69219120699707185345888404),(186,10805829728),(190,10805813344),(191,9076798001594171441248),(192,88520954880096),(193,10805780576),(194,10805715040),(196,9408740301982292295776),(197,15301836900),(198,117111478526048),(199,963886874463207449),(200,17114685623),(201,495452590436704297),(206,9999671349),(209,8707908163813708046537),(219,17114718310),(221,2072620),(222,9408970010855680376928),(224,125905155678252),(226,999920077515374688),(227,1099004214770999398),(228,1148539965535813728),(229,5172618632889541606768190102511654),(231,8707894651364685750405),(232,163424709612943488351884935172),(233,990910679035936864),(238,140203102093414),(243,9408668240540769394784),(244,1148536116775272544),(245,70124191579785292424700040),(246,1531948),(247,92919941062758),(249,96218610196582),(250,98962019614745),(252,96218475946086),(253,328785315336847385),(254,100617059360870),(255,819750800968704165),(256,783718705347706983),(257,9076870068534930620518),(258,4705974644994263388395753490677863),(264,1062975420436652134),(265,1450028),(268,56221691903851642233454633),(269,347122079438865969231081563902524386893897),(270,1004359347591594057),(271,56221691971405636644012070),(272,9076870068534930358374),(273,40545916528978666817126298684070731817),(276,70125851980432551737630878),(278,13422788680),(279,1031444725486919776),(281,1062975421309165769),(282,1071984268623028382),(283,30240126902313),(284,1783450743219552262),(287,140204243271867),(289,499956736397221924),(290,9003002018100078084192),(292,4612217497064990793783),(293,486444290798067748),(295,1112518866104737967),(296,60755311598652749063069798),(298,628947293139877835838764408996),(305,1071986467646316702),(306,8191327256759149731936),(307,70730204146705235658997925),(309,1148553160748703840),(310,463926292795432998),(312,855780697566290016),(314,1783483732595408962),(319,3557105699),(320,3556974611),(322,14499438109751106387972),(323,1053963819376672864),(326,4827787950300406179649483396931681),(330,1053962173263577112),(334,119311307055200),(335,7859141721854277910624),(336,4630945797),(337,32040076413534074370097218),(338,71335183637425651043844192),(340,2393487760056462351299445629517828),(341,120959769190496),(342,14610105065593773359110),(344,60480052568134),(347,34088551759894),(351,463904850170945558),(352,3800358072196287201305),(354,1004424227301081185),(355,15906676780),(356,1148555358362189920),(357,9003083092240293970125),(360,262473817026188621641226010630),(361,9003083090590825029734),(362,10201563160),(366,495452590638293065),(375,1135009372893569078),(380,109963310071866),(381,76168304069934186304077908),(382,129757741711529),(383,7342335617775384059989),(389,531458844850053158),(390,30529029805961730265759748),(391,1148557007898730592),(394,255035597656455968619560566788),(395,426028),(396,160627567726412864958653021312499587268612),(397,31435871735624143372337174),(398,19607816823658925183442348330885103620),(401,12819325072),(412,9408668240540568248489),(413,563006585048571949),(415,262470491963644302907209203716),(419,15053106174029839482925),(420,140204511576166),(423,531485236149411907),(425,968391031362732128),(426,108312768168068),(429,75566940623005555088785586),(431,16979820596),(439,17047134334),(442,8707921676258501705872),(443,7969952806079697199254),(444,1053968221517553861),(445,1071984267951915110),(446,1148555358362910816),(448,1062960024790573152),(449,8634058127776761315525),(450,1026932878649893001),(451,1031448573777617060),(454,179226167279687),(455,1648386740300103743),(456,1067472972682731604),(457,14362935495),(458,9076870065234516426854),(459,15638012006),(462,999919527759421536),(468,16912711807),(470,2109625636493197938334576721207319),(471,1148553159607959696),(475,534852968530387177594783252633),(479,999917875270656096),(480,16980418780),(481,11678261344),(482,631420753706350125791576473641),(487,9298154428528259014812),(490,122610379333728),(493,16577388646),(494,1049464070926041191),(495,359033743667864827568477904900),(502,8154442784059604672681),(503,1148532267679080617),(505,4612154448317528776740),(511,140202162593888),(513,138552693219412),(514,887268507200036900),(516,123615100264523036400721926),(520,31435650374687562141933576),(522,954863183339356201),(523,14027432032),(524,1148518521904562329),(525,14027399264),(528,14026940512),(540,2211032737889233837254991509766148),(545,3837377677628765667349),(548,32644834507274265884655636),(555,990910679573102740),(561,1148548761763061856),(565,128657693253756),(566,9371783728247932821545),(569,8191327264457341788313),(572,140203504681062),(575,463922444504834121),(577,423386199433338905),(578,119988322805685195720671236),(581,9408303396187145691161),(590,119311441764448),(593,119311441666144),(594,119311441272928),(597,121510330343520),(599,119310501748832),(604,4353850486194484994118),(608,10779734354274032176319467837779868041422905065476),(609,1148553159742546110),(610,46732801245209),(611,855785096082563168),(612,102814806630441),(614,9003074085041038721126),(615,15301640236),(618,12080070708),(620,463926292661215268),(623,16912449594),(624,121510733455456),(626,121510732996704),(629,121510330736736),(631,121509793472608),(632,140202699579488),(633,140202699612256),(634,122610244640864),(637,1135035763789889620),(638,31435502800738821360656454),(639,4353854988144777551891),(640,12819292304),(643,8449599696438547783828),(644,572010484829167638),(645,1071986469257158752),(646,1053962173263855674),(647,122610245099616),(648,140202699120736),(649,122609976205408),(650,122610379268192),(651,122610378874976),(655,463922444504809545),(658,1144036915530088606),(661,121510599204960),(662,122610110439520),(663,128108473950310),(664,990910679237263456),(666,999920078052130912),(667,486445941139071012),(668,999920077515260000),(669,130857253314761),(671,3800452665933491224649),(672,73753109117679898526916813),(677,15637749862),(680,16577650790),(683,17114783846),(684,9297983254902872915992),(686,60755311598650549368684640),(703,75566313294082264026914918),(706,16040943718),(708,140203773485158),(709,140203772993638),(710,16040452198),(712,1031441426146426982),(713,609136625364764877852272533606),(718,130307497607301),(719,495452590638030889),(727,109962437927015),(730,360328107062009881),(731,1148547662922252390),(732,824256598612508774),(742,36876296268389996135145517),(750,1099008066819752038),(752,64684246666843662741479449),(755,391847256401567769),(764,1139541013557887132),(768,855784545454309478),(775,9076829517442761146470),(778,609135717120774578350027063398),(781,855780697566322841),(839,9003074085041038983270),(855,74357940935341590908985522),(857,35666780062882018712018969),(872,140203706269886),(878,14499438098204019703812),(880,14647012050793696116740),(881,14794586003383372529668),(882,116561655046169),(884,15089733908562725355524),(887,2028448957263903506897302731145220),(893,4058752127205888016406),(894,900805694293991495),(898,46732801359897),(899,8560280160880468738144),(912,1148528417710415974),(913,9076870066881837711462),(919,1144003375592931454),(932,9408965512754617835616),(935,138549740429352),(944,810737003167514676),(946,17114579119),(949,3984951630217771065385),(953,1450142),(968,17114325136),(980,128657491853468),(985,8191327264458147430550),(993,1134996176338190460),(996,70125667436400930001584260),(999,140203504885856),(1001,11879653534),(1008,959382731590189211),(1011,125357748199527),(1016,1148546010433642673),(1022,1053962173800874068),(1034,1026913084486623269),(1037,12214829110),(1042,66498890031626628634001540),(1054,534855083523274103454310801556),(1058,990909029164671124),(1061,125357748199465),(1067,16912449580),(1069,9003078578194030895252),(1074,7416383839136856023180),(1076,11678261401),(1085,9003002018649834406021),(1096,140202968072382),(1100,73752592536779443454361757),(1105,69219342060636069860417682),(1119,572004985391734809),(1123,563005483657895981),(1124,3726656682439398301769),(1125,17046929533),(1128,138551887667272),(1132,1148518522105888921),(1135,860279345967980594),(1136,3691421716),(1137,65288783422205408773849233),(1138,3959857188),(1140,3984965149814423920681),(1141,131407411396752),(1143,3959857172),(1144,17046683772),(1146,4058752127206357917737),(1148,138552827437142),(1149,4705974643180616152296367273189426),(1150,463904850171019305),(1153,55528894382125),(1154,29140413947945),(1157,604186980938614244832480403494),(1160,9003002018649833939091),(1161,1139544861512597606),(1163,117661167190105),(1164,6715371477258046119973),(1166,75566055071195379099230367),(1167,9076798002144061595798),(1169,140204511314022),(1171,140203101831270),(1173,130857454665897),(1174,12214247475),(1175,1049449226176331828),(1176,130857723297961),(1178,50583374045204),(1192,4353827965996116385811),(1194,9297996750853582987305),(1195,100617059377302),(1200,56631627382820),(1205,1148557009576886492),(1208,9297996775047603593261),(1210,1026937276964839561),(1213,1107988325019869334),(1214,8560118009301034098824),(1215,8560320691625230835845),(1218,1053967671761666148),(1224,138550545735732),(1227,70124745022643749386526856),(1230,109961364119641),(1232,4353854988144777797654),(1233,59380540940324),(1236,534850550051423522048869318800),(1243,8449581680390569533588),(1244,8707921674611717644457),(1245,1099007517265797316),(1246,563006585048506409),(1254,46733204037657),(1255,8560320698775009304709),(1257,73752924596188818204934349),(1259,842273746102460541),(1260,100063477383175),(1264,1053962173935091798),(1265,32439150157865),(1266,4612172464368527310884),(1272,382835108740366361),(1275,5704687635),(1278,140204511772847),(1279,414379550068875332),(1282,1099004218328064201),(1287,55529297059885),(1292,391847256133091353),(1296,3691421732),(1297,70125851980432551737630896),(1299,9261121310098747441318),(1302,1112510068736827588),(1305,2576158204948905229210320479182870),(1315,104465954054304),(1316,104465886945440),(1319,62870636635070971071570060),(1320,4353827965997123420182),(1324,70126146975193350909665413),(1326,34088551882790),(1329,17047183486),(1330,100059115266089),(1331,17046683706),(1333,819747494782476333),(1335,50583374045252),(1336,1026913077574344741),(1337,55529028624429),(1340,55529028624425),(1341,1053962173263970376),(1343,463904850171043881),(1347,46732935602201),(1348,8781587024573652484188),(1351,4353823444802960932889),(1356,1071984268153323665),(1360,3837170490052855488520),(1364,1053962173263806516),(1367,75566940623001154357485715),(1372,1053962173263708200),(1373,67078128689202),(1375,100067638698036),(1376,139104126992484),(1382,1135035763589218428),(1383,140200014946470),(1384,1144036915261628574),(1385,16912449588),(1386,3800358068347996520473),(1388,130307497607292),(1390,1482796),(1391,562999987106652228),(1397,32644834507276465109377092),(1398,481942341511651369),(1400,130857454641328),(1401,130306759041148),(1402,761192459732680849),(1403,32644723786277426981052457),(1404,33249297426088779860983830),(1406,4612154448320548675625),(1411,30240126844950),(1413,963870387829194903),(1416,8707854107422362206348),(1419,73752334255334215747051668),(1421,35667370430758769427931209),(1423,1099007517265797284),(1425,572013781484757033),(1432,3800421139085892444185),(1439,486445941139087396),(1440,8560190070743765426328),(1443,7268485587786690797638),(1447,3800421132487614603289),(1450,1112518865903722660),(1457,9076653868811560362134),(1459,119988322805682997972582406),(1462,9297978736457221054489),(1464,9408970000958800429108),(1468,140204242854063),(1469,140204242788527),(1471,54429986775078),(1473,486445391383273517),(1475,17047724158),(1479,102266795630643),(1482,9297996750855730536473),(1483,1144052309028421790),(1486,102266795630628),(1490,1044961021591658672),(1491,14362771575),(1493,563005484933013549),(1498,9003002018100078125204),(1501,140204712902839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2435198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7620d85bb0c65 0xa6447081ab0631 0x64c2a7807f84f6 0x43c0f0867d0133) (w 0x6c3af8851002e 0x41a00dc0250102 0x20dc59188a71216 0x60c170834b05e2)) (q (w 0xc4c0c985450cde 0x78400b801911ea 0x167c45040c78b46 0x31e00d8807018e) (w 0x106c06a80771511 0x1dc36a88b480ef 0x21c425782ab09a6 0xb840c9859f0c72))) (q (q (w 0x78401280c700ba 0x5c0c1867d0b46 0x167c40540778032 0xf3a03bc01b00ee) (w 0x541da84bf0602 0x106c2dd82ab0122 0x27c26340918306 0x39c18981331352)) (q (w 0x64c32082bd11fa 0x60c0f082070cfa 0x20404880170032 0xb8400c80250d62) (w 0x1e92012c077002e 0x5c01284af0602 0x19f42d181e100ba 0x2012012c019018e)))) (q (q (q (w 0x574269835d14de 0x12bc20d82ab076a 0x156c0128027125e 0x7842d1867d00ee) (w 0x6c0408019002e 0x2bc09a401b818e 0xd3c04c40258266 0x168c33e82af13b2)) (q (w 0x6c230810f03c2 0xa62013c27b002e 0x17613d807f0336 0x1a241be84c316e1) (w 0xc4c193821880ef 0x14d400a83eb00ee 0xbdc3fc407789e2 0x204436a8b23101e))) (q (q (w 0x60c00d84a500ee 0x9e01380170032 0x11c09980e70df5 0xc4c1a5825b041e) (w 0x12940f085a300a2 0xb8400c81830036 0x20fa00bc017004e 0x28c263401981d6)) (q (w 0x3c43d640278da2 0x13c418280478eea 0x13c423a40518da2 0x1de218849d0d12) (w 0x23940d5819b0639 0xa0c15789d911de 0x284014806e80ff 0x14c422b812d0762))))) (q (q (q (q (w 0xa614e84ab01b2 0xa7401483770f35 0x81c03f80350306 0x43c14182bd01ce) (w 0x1fe18280448053 0x1dea048c3011021 0x5c441e409983ea 0x9d2050c2e30116)) (q (w 0x33424284d709ba 0x8c411e80ad0d6a 0xa6c34c82e905d6 0x28e14c819f0362) (w 0x8e2056c4a50a69 0x97c12e86e102a6 0x2b5455081a7057e 0x78402982c1075a))) (q (q (w 0x1afc0ac831e815f 0xa0c2c0838d0906 0x91c38787130c82 0x74412f8032818f) (w 0x91c06382bd01da 0x78407481a70dba 0x3c41c640338332 0xcc5bf82b70b02)) (q (w 0x69c0cc86dd0e26 0x31a019c1e101d2 0x130415f82bd050a 0x83404982430092) (w 0x5c24a80af0066 0x19f40f085a301d2 0x12634487488067 0x112049c5fd0089)))) (q (q (q (w 0x8ec18840af8bde 0x1d611d8074818f 0x11206ac23b0c05 0x2bcc02240db8be2) (w 0x38e0e3804481bb 0x112074c23b04cd 0x73c02240ed8832 0x46e1c8804481ef)) (q (w 0x1a091c2630089 0x8ec01840078476 0x11602880448063 0x1461f883f508a9) (w 0x4b63d285e10ee9 0x2c7a062c3670189 0x11b440841338b7a 0x2c1a0a0c30105ea))) (q (q (w 0x814115415381e2 0x1b0c296834a82af 0x169458d41598392 0x78c0ed87bc82d7) (w 0x14037802482e3 0x5e60c687b680df 0x22ea0c9c07f0f6d 0x283c463884105ee)) (q (w 0x6560bc88770326 0x16f416c8b4100a9 0x23ac498419984e6 0xde429c85eb0842) (w 0x7aa0cdc5bd0a4a 0x10840df808d00da 0x132c09f839d0e5e 0x9cc3f0845d0336)))))) (q (q (q (q (q (w 0x9142de897f02fa 0x51a036c66d0956 0x4ec3978555037e 0x16f44bf806d027a) (w 0x4ee20b8ba480db 0x89c41481d702a5 0x1174021856b0afe 0x18c45688b970bd6)) (q (w 0x108404d85390c66 0x54403a80850106 0x25fc12288a700da 0x2f43db84ab02fa) (w 0x16f409d866d021e 0x21044f187d704e6 0x298c420827d0536 0x5e40ca88b50326))) (q (q (w 0x16340f9872280db 0x1b44e6889c8137 0x1b64478406d94ce 0x1b63db809100da) (w 0x6ea048c00b0b6d 0x4543cf413d941e 0x89209fc2f70f62 0x16f4139806704aa)) (q (w 0x65c3cb82e31582 0x10f4094829913c6 0x6ec13e86670ab6 0x1e6c17b879f027e) (w 0xb9c063413f8606 0x172c0b44153852e 0x29fc393805d071e 0x19e45b3801703c2)))) (q (q (q (w 0x326064827080bb 0xaac3cb805d0f49 0x84c076879d0192 0x60c0a986d50f6e) (w 0x1c144fb86d9017a 0x239413e88ef0252 0x2c421e87a10e6e 0x1e7a02ec13f0f6a)) (q (w 0x24b2064c05d03da 0x60c5bc81290d16 0x52c3cb40ed8786 0x13144968511034a) (w 0xdf43ba81290226 0x10f407683270d56 0x1e5c139827081db 0x3b44eb879d046e))) (q (q (w 0x1b6436a87b7064e 0x2c402e879f0192 0x1ad202ec13f0f6a 0x178c2b08645087e) (w 0x32633c859b0a8e 0x23f43028313004d 0x1ec402d8797002e 0x1ed434c81830192)) (q (w 0x79c3ce8283027e 0x1e6c178879f05c2 0x9cc03d402780ba 0x1ea203dc32d05ae) (w 0x1d942fa80ed89e6 0x4a61a5805504d6 0x4a43b985110395 0x168c4de87b10cde))))) (q (q (q (q (w 0x2b3c0eb807b0f2e 0xb5c0c8868b065a 0x1743cd813f0f6a 0x16c1a1812880f7) (w 0x1eb43d886890f9e 0x1a6414180a70192 0xb7c13982f10f3e 0x1ec3ce80330f2e)) (q (w 0x1e8439b80270eea 0x4fc3da805d0f36 0x1edc36c805d062e 0x1ed436a813f0f6a) (w 0x4f43cf4027827e 0x23940cb891280b7 0x9c02d87b10cce 0x1eb202dc35f0f3e))) (q (q (w 0x155c2a887b70046 0x16e17b805a8047 0x1ed413d89d70f39 0x13143ba829900b6) (w 0x205402ec8e50f3e 0x244465407b840e 0x1ed416380270426 0x1ec02e81a500b6)) (q (w 0x24c20b812280bb 0x1b4435487a90a22 0x1ee0db892308f2 0x2ac26e801f0619) (w 0x112457b824b0ac2 0x12441b085db15be 0xa0c3d2862f0576 0x1dcc39084210cfa)))) (q (q (q (w 0xcb419887910f3a 0x16c3da87370626 0x6dc11f879f0b52 0x2bc200fc0270aae) (w 0x1ea43b987a5072e 0x178c35485110496 0x248c23c86d10352 0x1edc0db801f00f6)) (q (w 0x1ed401386d90daa 0x1aa43d4401f80b6 0xc2a053c92308f2 0xc4c196879d0cfa) (w 0x75c169879f014e 0x1edc49381b705e2 0x21c02d87b50daa 0x7c3d880270cde))) (q (q (w 0xea200fc05d0f36 0x1b64210405d80b6 0x2bc431880a70f22 0x9cc02e87b7036e) (w 0x1e5c2a5805b0f6a 0xd2200fc027003e 0x8c3ce402781da 0x65c099402387b6)) (q (w 0xa8c1f184fc80b7 0x17b42fc405d8972 0x7c3d5866912d6 0x3b62a087a8814f) (w 0x9f43cb805b0531 0x11ac3cd879f13c6 0x6ec1e0830305ee 0x7c3d5866d0d62))))))) (q (q (q (q (q (q (w 0x784014879e80b7 0x18b42de87970992 0x5b430587a1020e 0xe4c0ee848b0eea) (w 0x1eac2a982330f4a 0x1f3c3d685eb003e 0x1edc0c8879d0db2 0x48e02d87b50daa)) (q (w 0x4f60f483ff007d 0x13cc0e4861f08c5 0x1eac2fa87a909c2 0x1b543db86d9003e) (w 0x4fe091805b0f6a 0x1eb40cc848b0f39 0x108409e87750f22 0xbf404880670f4a))) (q (q (w 0x1eac13985bd0702 0x1b543db86d9003e 0x19e09f805b0f6a 0x41c014801d0259) (w 0x132409e86050f3e 0x2cc33e81e1002e 0x1eac33687a10f3a 0x1b543db86d9003e)) (q (w 0x1e5c09f805b0f6a 0xa8437740b380ce 0xa0413f83a107c2 0xe2c3cd80530b6a) (w 0xb5c3ba89170f5a 0x23642d1813d0f4a 0x1cdc048801d0252 0x156c00f87ab0f42)))) (q (q (q (w 0xcb403387970246 0x1b64059868b04d6 0x16c3da86d50f6e 0x22440764053827e) (w 0xd1428883af0fe2 0x14c13b877304d2 0x48c059832d0d16 0x1ed436c86d50f6e)) (q (w 0x7c3d5866d00b6 0x1ed44de81b680a7 0x1e5c2888bbb0da2 0x1ec410982730ee6) (w 0x239202dc32d00a6 0xb5c3cf879b102a 0x1b3c02a86ab05b2 0x1a2c19680530eca))) (q (q (w 0x26f40f6406780b6 0x1ea048c32d0242 0x31c23e87a50436 0x1540e980bf05ae) (w 0xcb402987b10786 0x1ea427586b100b6 0x7c3d5819109e6 0x19c27887ad0cf6)) (q (w 0x1640fe800c80f7 0x19640de85db0126 0x1ec4048807b13fa 0x105c278868b00a6) (w 0x64403384f30f52 0x1545bd833880cf 0x1ee345832d05b2 0x1ed4235830f014d))))) (q (q (q (q (w 0x16c03d879700ce 0x16e00f87ab0322 0x6a41818b9d0f35 0x14c3d881bb05ee) (w 0x237c006406780b6 0x151401189230592 0x1e7433e8afd137a 0x14c3d885a900b6)) (q (w 0x9a006c0670f6a 0xf1447e8093015e 0x3402d879d0626 0xa402282bc8047) (w 0x248c00d81e10c0a 0xa0c006802306fa 0x1e7433e801f0f42 0x13243ce400d80b6))) (q (q (w 0xa9c3cd401b80b6 0x216c028822302b2 0x13ac0e481bd0bb6 0x1aa435387a9082e) (w 0x1e7c00686490cb6 0x1e7400f87ab0036 0x14c3d885a900b6 0x14440db86d0801b)) (q (w 0x9dc3b989bd0f22 0x19c3da800d0426 0x12a006c0530f62 0x4f43d686fd0222) (w 0xf0c30281b70562 0x7c3d587650da2 0x39200dc0530f62 0x44420d83ef07da)))) (q (q (q (w 0x8c37e81888047 0x1eb4023848d08d2 0x6c28184f309e2 0x7c3d582710eea) (w 0x9cc02d879d0cfa 0x238a00dc00d0f2e 0x11a011c29d05c6 0xaec073802300ee)) (q (w 0x1e443cf83c30506 0x6c1898327065e 0x1e7433e800d0f2e 0x3600f87ab00b6) (w 0x6e17b87b50db2 0x1ec400fc1150f69 0x6c3cf86d900a6 0x7c465800d801a))) (q (q (w 0xea200dc0530f62 0x1e7c00687b705ee 0xb843dd400d8036 0xc04006401b85c6) (w 0x8e0368794803f 0x32013c17d0019 0xc2400640298282 0x11e03f800c808b)) (q (w 0xc01140298052 0x12e01487d71052 0x1164029c4ab0019 0x19e031812a80b7) (w 0x11a036c0d90019 0x28c03f407794e6 0xbd430d88410626 0x218c3b8800d04e6)))))) (q (q (q (q (q (w 0x22ec087804b04f6 0x12e1b78811170e 0x228c0688435162d 0x1f5a03dc66d06e6) (w 0x8e011804b0052 0xa600681171131 0x1eea025c2f50019 0x1dcc263407f94e6)) (q (w 0x10c424f89b68123 0x2ce0328abe814f 0x2412063ca21104d 0x10543e540d184f2) (w 0x6e00d84c681b3 0x1fdc5c789190531 0x3b60d484d881cb 0x20f2083ca870f79))) (q (q (w 0x10e208ac119094a 0x4e44054121836a 0x4a627a891c8247 0x2b2095c495031d) (w 0x42c30040ad8a1e 0x634006412d801e 0x43c48b812b0273 0x12641ff812b8932)) (q (w 0x1a9c2c48048827b 0xf0c2c586d08093 0x4fe05285350f22 0x4fc27084eb14f5) (w 0x1b940f4803f0092 0x11f409584f1027a 0x274a024c49b0932 0x32095c66d09d6)))) (q (q (q (w 0x1b5401140df81be 0x12602288750092 0x3209ec9e3008d 0x13a4006413f82ee) (w 0x52e14786ae8283 0x320a9c2870019 0x5b629c815989ca 0x1520bbc0451321)) (q (w 0x164c17286510252 0x40c09280ba8253 0x4a41ed80ef016a 0xa7424e84510726) (w 0x189c04684f50a6a 0x10cc27082a50842 0x16342c283c306f2 0x1a3c1bf84cd010e))) (q (q (w 0x36c07b40b58cda 0xd0421086328177 0x177c2e640db8a02 0x1634129837a81df) (w 0xa7427084588207 0x51431541258866 0x51636a818a8253 0x202a0bcc04b1075)) (q (w 0x2414023417d846e 0x1974513418984f6 0x63627880228317 0x19434c827d1575) (w 0x150432f812a80cb 0x16ec0ae89bb0012 0x8bc08883730836 0x6dc011412b8cda))))) (q (q (q (q (w 0xec583874682bb 0xf4c2a0403b8072 0x13cc011418f8cda 0x34e069800c8323) (w 0x2aba02bc05700f5 0x40203dc10d1616 0x122080c48d01e2 0x6ec42b40498936)) (q (w 0x4c616d81308327 0x2d0205dc5530175 0x45c41241958006 0x69e34284fe8337) (w 0xaa0d5c2730701 0x18dc0af402b85b2 0x6d6257826482bf 0x5aa0dbc08705a5))) (q (q (w 0x1a74077416b8d02 0x3861a980e081df 0x47a09bc00b026d 0xc0cc411f8006) (w 0x3e634280f88333 0x472080c6850201 0x127c48f411d878e 0x6ee35580228373)) (q (w 0x8a0dec68b0045 0x1a9c01141c38d12 0x7263548022838f 0x8a0e5c5570045) (w 0x1b2401141cf866a 0x756305802283a3 0x8a0edc6130045 0x1b1c01141dd8d86)))) (q (q (q (w 0x78e196802283bf 0x8a0f3c3270045 0xcbc01141e98a36 0x7d6198802283d7) (w 0x8a102c3370045 0x144401142098b12 0x83636880228417 0x8a107c6cd0045)) (q (w 0x1b2c01142158d9e 0x85e35e85248047 0xcf2021c6bd0085 0x1cc00642198d7a) (w 0x33e067800c80e7 0x320bdc17b0019 0x524006414d829a 0x35e06b800c8293))) (q (q (w 0x320a7c14f0019 0x13bc006416f82de 0x360a8800c8437 0x572051c27d0145) (w 0xb740ae41519346 0x76c10742238c0a 0x5b60c2816c844b 0x1e629a80a500f1)) (q (w 0x17e02f80d70269 0x296036805308ad 0x2ed206bc1cf041d 0x1b402d413580da) (w 0xe5c285405b853a 0x6340dc87b2839f 0x6e6218849d0386 0xef2113c3971531)))))))) (q (q (q (q (q (q (q (w 0x232115c3b512ea 0x297410f417b82f6 0x80a059c0b301ca 0x19640e481c70012) (w 0x78c10a421f8396 0x10c318422f837a 0x140419483410842 0x2e40a6809c8463)) (q (w 0x108400a84bf042e 0x60c0f185010656 0x2e60de8022813b 0x8e60e481c71309) (w 0x8d211dc1db0419 0x8c107851502ce 0x24aa11ac54b0396 0x23211fc5c10836))) (q (q (w 0x18c120c1f503d6 0x10e12b804302ae 0x90e3ea8017104d 0x5425f8a2314f5) (w 0x91608c847d0922 0x91e37284910f05 0x1ff2125c0591165 0x2aa456680b100a6)) (q (w 0x7c02285eb07ea 0x145c11d83c2849b 0x35e0de80d68477 0x5fe0c681c302fd) (w 0x94e0c681c30045 0x169c248836115d5 0x95643a88b31136 0x6cc08dc1590235)))) (q (q (q (w 0x2bac2b3803504bb 0x46a12fc5db09a6 0x158a08dc6411206 0xd8401a811b04ba) (w 0x83208dc5db04be 0x187c210825d8482 0x60c0c6825f802a 0x122424887891126)) (q (w 0x14c08d847d0092 0x97e0c1825e8237 0x9860e481c714f5 0x188430f81db0489) (w 0x21b4129861d0b9e 0x9844358481048e 0x56453d424587ea 0x46c1fa85cf04c7))) (q (q (w 0x46c1fa826284cb 0x205c12482f884c7 0x1a5c35a40b98172 0x140c23280ab067e) (w 0x210c2af81a10172 0x94c43684270ea2 0x9544f283650042 0x21ac4ff89350bb6)) (q (w 0x94c436867b09a6 0x46c122826104ca 0xfd413180af0b8a 0x1ffa05cc04500a6) (w 0x46c43580b90162 0x134c2ed805304aa 0x8d43e240b9808a 0x169c425815d043e))))) (q (q (q (q (w 0xfd405c85990fce 0x954058806a8173 0x225c02284d30bb6 0x56412680b900a6) (w 0x58c0f1810880d7 0x11c423d84a5041a 0x44004818d0386 0xf5404f825c8173)) (q (w 0x18c41aa83b50772 0x167400480130022 0x106c1fa85eb0b76 0x84c318400980d6) (w 0x2b7455440118836 0x170455c89a3035a 0x3544c28011072e 0x2403583f50bb6))) (q (q (w 0x6f41724011808a 0x2e72009c34b041e 0x4e00981e303ce 0x27e1e181eb0475) (w 0x4e0918a710025 0x21941db8053005d 0x27c20d824103d6 0x53c432402f895e)) (q (w 0x36444b4109811a 0x32c5388b9c81b3 0xe405586e30dfe 0x2cc010834d01f2) (w 0x364240893513fe 0x61c0a1805301ca 0x9640eb8041001e 0x83c16d86570212)))) (q (q (q (w 0x140c105802f0696 0x4c08784af04be 0x176c269801f013e 0x175405785d30012) (w 0x2042e086290022 0x832007c06b072e 0x9dc3b982410416 0x1ac20d800f0c62)) (q (w 0x1c400f8806801f 0x1ac269823f0f9a 0x244508045114a 0xfd400789e1015e) (w 0x71c05c400982b2 0x24129865b0392 0x2c43fe400987ea 0x2b345118aa90222))) (q (q (w 0x1ac20d83f5008a 0x7c31085cf0c3a 0x1b54004c1590012 0x134c0298254801f) (w 0x5640078ad90bb6 0x27c44074011808a 0x16a42ed8537003e 0x4411f87d50352)) (q (w 0x22cc1fa8acd0b9e 0x226c0ac80dd15b2 0x4e007804500a6 0x38411582ff1149) (w 0x22cc20d8059072e 0x382010c0451136 0x8424088a51346 0x1e4c25780150a06)))))) (q (q (q (q (q (w 0x14c013889b0026 0x176c11f87d50352 0x22cc06e80090cee 0x3c56685cf15b2) (w 0x106c02283f502b2 0x4c404840118022 0x484221401385b6 0x111422584290856)) (q (w 0x9542d3849106c2 0x4426981cf10ea 0x226c2ad885f0eda 0x54a010c04500a6) (w 0x137a010c0210b0a 0xe6407802f93c6 0x1143ea8045003e 0x226a020c0110356))) (q (q (w 0x1f5443a80ed00a6 0x8602080450042 0x58c020c14d025d 0x9cc171834b00e3) (w 0x2b4a040c1830042 0x16f40c988b314e6 0x23412b862d008a 0x440c1834b0842)) (q (w 0x1bc086409f8ee6 0x60c210809f1352 0x85c0e8406f855e 0x4400a862f097e) (w 0x1bc04e8826813f 0x1dcc1a58045013e 0x2c459406f8306 0x7b400382430042)))) (q (q (q (w 0x181412b808d0432 0x54319862f031a 0x1dcc0c180450022 0x93c0a940078122) (w 0xfc322842508e2 0xa0c34d854b0a8e 0xc8c12b883f0c5a 0x1454210808d0482)) (q (w 0xd2c00881ab000e 0x19f40c182e304e6 0x1144598003104e 0x1c0408192800f) (w 0x203a003c0451166 0x2b7414180bd0536 0x58c040883f025e 0x6ac003806f064a))) (q (q (w 0xb8c139834b0022 0x22cc00188270306 0x23244524007808a 0x11f414e84a51136) (w 0x6ac43a84d3000e 0x1e02288b30022 0xc8c12b80710431 0x108429589310482)) (q (w 0xd2c00382fd0b7a 0x44139800305c6 0x283c0c940078306 0x1be459804b107e) (w 0x83a038c1e30695 0x3443ea408182ba 0x16e4144880f0006 0x9dc1a5409d8326))))) (q (q (q (q (w 0x80c12983928157 0x32e0c682148173 0x11ca068c20b0fa5 0x20206cc4a50416) (w 0x72c0ae8241043e 0x78c0de820e81bb 0x560c1801481c3 0x1dea072c045101d)) (q (w 0x63414e88071432 0x1fdc29c85310506 0x79c0f184210ff2 0x1dea076c3130482) (w 0x2d1a07cc7f70d66 0xa742988a2d081a 0x72c1c580f90306 0x2e9c281820f01c2))) (q (q (w 0x8340c688070912 0xf7416c80f881c3 0x3e624483990716 0x3e4096854b05c9) (w 0xc406980df0ec2 0x17d4049885b053a 0x2aa420b862f00a2 0x192432d81bb038e)) (q (w 0x644281804501c2 0x1dcc0c68ba7100e 0x2aa2028c20d0416 0x176c09180af0126) (w 0x170420d83970c5e 0x64402887ff0256 0x146106820b0ee6 0x2aa43ff81c701c1)))) (q (q (q (w 0x1443188af10836 0x8340c8820b0ee6 0x4641df808c80a3 0x83c0fa82c481c3) (w 0x37207cc5cf0046 0x5743188af10842 0x44633e8a8e8213 0x8e44c280890cc9)) (q (w 0x5c0ae40898396 0x3c31741198c0a 0x82c048400f8a72 0x74429c411b841a) (w 0x3fc0da89a88243 0x14c207fc4a50a26 0xe4c2c9409f813e 0x4b60c8822e8247))) (q (q (w 0x83a0a1c1e70429 0x1c1444b414f83ce 0x256022809482a7 0x109c05b851f0111) (w 0x2c2c281819100e6 0x14e452788a1021a 0x7ac2108af5022a 0x9cc01881f50482)) (q (w 0xb8c2ae804b10e2 0x1b6405881890fa2 0x11445984cf0ce6 0x225c00f880b1046) (w 0x6744054031827e 0xc64118031003e 0x902044c01f02f9 0x9cc1a5831300ce))))))) (q (q (q (q (q (q (w 0x4fc04487d105c6 0x1b4267801f1016 0x54a018c8230062 0x7c405878f04f6) (w 0x9ec538829880cf 0x422044c01f1016 0x42205bc5990fce 0x2be2086c2730a96)) (q (w 0x3c450c838b071e 0x54c0bf88a082a7 0x4740868727007e 0x6c40cf8281090a) (w 0x12c41d80b71442 0x9cc05f88710092 0x9c03380530112 0x9ec26788590ece))) (q (q (w 0x25400f880b0f1e 0xc60a288230062 0x202c3e889e302f1 0x2922033c4cf003e) (w 0x19c044c02703c6 0xc60a280950062 0x42a033c20b0369 0x62c149822f031a)) (q (w 0xf0c0f88957059a 0xb6400181bd02ea 0x2bc406e409583c6 0x89205bc397044e) (w 0x35a05fc1bb040a 0x1143ea40d78376 0x25e2578096828b 0x94a033c08b00cd)))) (q (q (q (w 0x754129408b8cb6 0x6041df4163838e 0xfa41d8838482eb 0xb6c0528531053e) (w 0x14c013829d00da 0x50e0dd814282f3 0x10840ba818d013d 0x5d60c181f50482)) (q (w 0x72c0e38209041d 0x6060d48a2082fb 0x1dcc04b80110c5d 0x1ffc08c80670836) (w 0x178c0c080350ed6 0x101405240978062 0x178c00f8097053a 0x9c01881a90b52))) (q (q (w 0x61e00f877a812f 0x192404041818302 0x11c04b81808317 0x1dcc0ba40978062) (w 0x7c03f417583ea 0x11c018809700ff 0x7c53c880e812f 0x25e04b87d50062)) (q (w 0x4c4100829116c5 0x2cfc3fb40fd81fa 0x178c04b801f03c6 0xc402381a90b52) (w 0x6a42d483f28263 0x201a0c9c0310303 0x3fc0ae87ff04da 0x46c13481d700ce))))) (q (q (q (q (w 0x7c00980910156 0x64c03e82db0696 0xc40238183012e 0x189c29c40138262) (w 0x1f6048811b0416 0x1eec0bc87cb0162 0x78c16d834b003e 0x25c0c180130f7a)) (q (w 0x61c0c087768027 0x4e02380310026 0xb6c1a5802100f9 0xb54413818303c6) (w 0xc404b80470026 0x11f403080488027 0x7ec5bf881680c3 0x2dc1c9839503ae))) (q (q (w 0x178c02c8afd0a8a 0x77c18981a90b52 0x1dcc0f1818d03a2 0x1dcc007407d83ea) (w 0x1f402c842102ba 0x178c0fa8241030a 0x7ec088886c80fb 0xe4c32c839503ae)) (q (w 0x14dc0e580b7041e 0x16a42f1811900b2 0x7ea04bc07d0352 0x205c32c839503ae) (w 0x57405b820f0726 0x1dcc04b80590396 0x6a42f1820b031a 0x57204bc03100fa)))) (q (q (q (w 0x25c07fc20d00b2 0x25e018807d0bc6 0x35402884b303a5 0xb5c3178b3f0022) (w 0xf0c04680550842 0x19641c9839503fa 0x4240ae8081072e 0x6343b9805902fa)) (q (w 0x16a42f1810f0416 0x6f4018807d0352 0x3fc0098047012e 0x11c2f1801300fa) (w 0x166c08440598062 0x1fc018407d8b32 0x1dcc03e8b3e80ff 0x54410640978416))) (q (q (w 0x7c3dd81b3012e 0x16403f87bd03c6 0x16601880470bc6 0x31407381b91135) (w 0x229415482bb035e 0x23c03082831432 0xc4c0f38241107e 0x18633e85a910be)) (q (w 0x18603081190419 0x15940aa82d10079 0x78431f842d11d2 0x404234846503b2) (w 0x2bb40d480f1034e 0xf62d4867b091a 0x1cc2ed835d1621 0x92c4b08acd10ea)))))) (q (q (q (q (q (w 0x2040ea8223011a 0x6a40dd80d7017e 0x78c0de81910416 0x843b6803d104e) (w 0x217c281818d114a 0xc402380130faa 0x66c44d407f80b2 0x42c29689a1000a)) (q (w 0x1541a581f701ce 0xa2416b815b059e 0x1fc41f89e3101e 0x6f40f180210ee6) (w 0x123433d803d104e 0x140c105818d114a 0xc442f876d021e 0x11c00980590faa))) (q (q (w 0x1f540308826800b 0x76c20b81c4807b 0x7240e38acd0042 0xf40f1822f041a) (w 0x4c02c8047000a 0x174403d40058062 0x1cc0a480d515ea 0x1f4c33984b3149e)) (q (w 0x29cc3be4013808e 0x24009829d01da 0x108411f862f013e 0x6340c281e30062) (w 0x7c0ee81d103be 0x1402381f50fa6 0x12cc04f40098482 0x6143e98421047e)))) (q (q (q (w 0x2e0c0764013821e 0x178c1208185021a 0x11c004801300a6 0x7440fa8031003e) (w 0x261208005031a 0x129408a814d00f1 0x86c5d5850c8027 0x14e40b681d509a6)) (q (w 0xc40238421001e 0x140fa87d303ce 0x260048241030a 0xa8c028860501dd) (w 0x134c1f284bb006a 0xa0c12486b50192 0x1fe43fb85610d32 0x1f44d181b30ff6))) (q (q (w 0x4342a3867904e6 0x11c2f182df0096 0x3e01880050012 0x9cc00780270695) (w 0x140448009000a 0x3e03b880e8013 0x3a010c1c30195 0xc40048827003e)) (q (w 0x1c2002c0050112 0x12004c22f01a2 0x265c0ab4005808a 0x9cc2e0834b001f) (w 0x2ac07e808c806b 0xb6c0f181bd10d2 0x156134834a807b 0x137a02cc6d9101d))))) (q (q (q (q (w 0x11402c833b141e 0xc52030c0050062 0x182038c283055a 0x2dc4684061803e) (w 0x72c04081f50ee6 0x19742dc407382ba 0x20fc0dd814e80ef 0x20203dc15d141e)) (q (w 0x1f641f81bb03ce 0x72c00286d900f5 0xc6022803100c2 0x1f5443a8273016d) (w 0x5bc0bd406182ba 0x14022805880f7 0x16023801f0062 0xc618983df0481))) (q (q (w 0x70c0e481e90429 0x1be022806e80ff 0x25e4f1804509bd 0x1ba04fc4c505a9) (w 0x1b5407280050daa 0x14242ac4005800a 0x7c002406f81ce 0x34c06f87c2800b)) (q (w 0x31607980f4817f 0x12032c0651055 0x1b6408440c98ab6 0x63c36a80dd04ee) (w 0x32e00280870016 0x7fc1c981e9028d 0x8c0428277044e 0x37410f82210406)))) (q (q (q (w 0x2c0c781cb02ba 0x18b2042c005010e 0x2c1638213016a 0x80a05ac0050256) (w 0x2c58f40d182ba 0x32c56940d3800a 0x7240e38aa88197 0x3ec0f9861481ab)) (q (w 0x284097883d0fa6 0x1284171806d027e 0x183a050c0050aa2 0x195408b839303de) (w 0x273c336805b0142 0x1402b80870a5e 0x2861c980d080af 0x47a042c10d0109))) (q (q (w 0x141ed802b05b2 0x19b4219814a8057 0x19b406040d1800a 0x72409640c1800a) (w 0x37e336800481af 0x12072c5bf0009 0x16f400240e786e6 0x3be163800481db)) (q (w 0x12079c5530009 0x15bc00240f58aaa 0x3f62b4800481f7 0x1207fc5f50009) (w 0x73400241018b76 0x42e0df80048213 0x12086c5730009 0x32449741118bd6))))))))) (q (q (q (q (q (q (q (w 0x45650280048193 0x1208dc1a30009 0x2b64002411f96aa 0x4b64dc80048257) (w 0x12097c53b0009 0x2c00241318bba 0x52628380048017 0x120a5c5910009)) (q (w 0xe1c0024087810e 0x53e1198004829b 0x120a8ca590009 0x5cc0024137826e) (w 0x51e0a3800482ab 0x120abc2cb0009 0x2a4002415b8422 0x38e07180048153))) (q (q (w 0x120b7c1c10009 0x3dc0024173836e 0x7600e800481ef 0x120bcc1990009) (w 0x4ec00240a7814e 0x26e04d80048277 0x12099c1330009 0x2ec002417b85fa)) (q (w 0x160c780048177 0x1274287809b00f1 0x12c00c40798aa2 0x1e445288bf0033) (w 0x32c13d89050faa 0x34c21e84fb0f26 0x2c0a380df0dae 0x1b540238827010e)))) (q (q (q (w 0x1e40cb80c680f3 0xdea03cc0cb0daa 0x13d41c9808d03f2 0x37c07180b4811b) (w 0x187c04682fa816b 0x244405685350842 0x51c00881250e0e 0x37c21e800b0262)) (q (w 0x52c0c1829d010e 0x52407e8122811b 0x14c05281350caa 0x21c06f805700b6) (w 0x1b5c036808d053a 0x8a02bc0790daa 0x15c042405b83d2 0x15a036c6b10db2))) (q (q (w 0x7240394057808a 0x1ce1cc815b0256 0x80c09581e90725 0x5cc10f81290046) (w 0x72c043815d0016 0x15c06f80730047 0x11402b808500da 0x4dc074814680af)) (q (w 0x20fc005800501a2 0xa5c05a400593c6 0x12036c0cb0dae 0x1f5414b83db010e) (w 0x1b436a80df0056 0x1602280cb00ae 0x2c0408173043d 0x37c1ed81e302ba))))) (q (q (q (q (w 0x226a002c00500ae 0x16c095402b8db2 0x9cc578862d043e 0x152c0e586d902ba) (w 0x16e103806080af 0x1b6402d83990141 0x15c2a581cb010e 0x84c31640578dae)) (q (w 0x16e0ae800b01de 0x2dc097827701b9 0x1f2030c39702ba 0x1b643ea805b13c6) (w 0x15c36b81cb00b2 0x20fa02bc01f008a 0x1b5445282d5009a 0x6ac00887070946))) (q (q (w 0x13613d854b0836 0x17c3e4810b04a1 0xb8c2578069004a 0x1df202dc0270a96) (w 0x2e3c026881d0e0a 0x15c02d804b1322 0xb52026c061000a 0x264436a889b16da)) (q (w 0x59c009405b800a 0x4e2a8809b0432 0x33c093897d0f85 0x58403a8535001a) (w 0x40c10c808302ce 0x4ec0a880130726 0x152c13980070696 0x1b5402382e3004e)))) (q (q (q (w 0x13402b804b00b6 0x21c0ae80b8801b 0x55c10f40138396 0x4c324808702ba) (w 0x152c026800d0027 0x3bc319400d80ae 0x2aa2026c41b0426 0x1f5202dc1590436)) (q (w 0x264436a88270312 0x184009400d801a 0x3402b800b8016 0x14d2006c045003e) (w 0x1e4a009c19102b2 0x1b64078057972a 0x1efa039c0050805 0x1b5402b4075939a))) (q (q (w 0x15e02580731322 0x1ce02b86d90015 0xf6c030818b0045 0x3402b800b03c6) (w 0x4f441f400b80e6 0x226c3ea806f12f6 0x43c1ed80050db2 0x2c00682db0006)) (q (w 0xc844aa40059322 0x1f5416d8091008e 0x1b5404e80830006 0x2c0068991000a) (w 0x2040558076800b 0x140f182db07b6 0x7c006800b027e 0x42408b4005808a)))))) (q (q (q (q (q (w 0x39c06f815508ba 0x174c07c400b8152 0x2c36b846b025a 0x2a436c80bf014e) (w 0x2c0a0812a801b 0x194c08d86d9017e 0x2e05480e5001a 0x3dc05d809306b5)) (q (w 0x197c32d8433022e 0x195406f845d108a 0x532006c0df08ba 0x53a011c0f502de) (w 0x3423580f3015e 0xbc01180e7017e 0x2c36c880f0faa 0x192408a400b803e))) (q (q (w 0x2c015400d8cb2 0x1dec01987ba8017 0x143fb87fb0e86 0x2c36c806c8047) (w 0xd2005c01f0096 0x1409f82e300d2 0xc02a803c8057 0xbe00281e305b6)) (q (w 0x1f52015c02b0015 0x203c413802b046e 0x1f52015c0470db2 0x203c0158003012e) (w 0x7c00580470db2 0x2aa44c881908017 0x4408880ff0a72 0x1eec01381ab0836)))) (q (q (q (w 0x8c41a5402b8016 0x3940d582730222 0x224019c00505b2 0x1ff436a8190806b) (w 0x4408880ff0a72 0x9c09c81ab0836 0xf409c87ca807b 0x3ac4e68294807b)) (q (w 0x14e436a804b0322 0x6ac20d811101fe 0x1dda02ac0b1004e 0x15601e8055020e) (w 0xd2026c1010099 0x44455c4035804e 0x82c3b9801d0276 0x106c080853901ae))) (q (q (w 0xf405880350daa 0x2c013802b00aa 0x4ec0888aa88057 0x3406a4035803a) (w 0xd43b9820b045e 0x201401186d501ae 0x13410380c90272 0x3aa006c00b0056)) (q (w 0x69414c827d0096 0x2c015804d001a 0x6440198b6c801b 0x226c008812b0a72) (w 0x9c09c841b0356 0x69404f40238f26 0x1f5409c804d1136 0x2c006880f0046))))) (q (q (q (q (w 0x19c114400d803e 0x12bc155841b0202 0x12bc01386d50026 0x25f2009c00b001a) (w 0x17c01287c904e6 0x9c07282e300d2 0x8e005800d095e 0x90c0b282db0081)) (q (w 0x18ac00e86050ee6 0x106c08080150022 0x3425780270556 0x4c01180050016) (w 0x15142ed80fa8017 0x25416c8008801b 0x2e022800a8013 0x5aa008c0df0051))) (q (q (w 0x4e002853f0c7e 0x30200ac92d0e09 0x13ec027841106ba 0x2f4370813300e2) (w 0xa040cb81b1033e 0x12c41f8a2111c2 0x217c005899d0b42 0x1444d80df0f26)) (q (w 0x1f540d282c0803b 0x1b643c98827003a 0x2c02388d10076 0x1e4a00ec00500b2) (w 0x24b400e86d90e0a 0x65403d401d80b2 0xb6407682730696 0x1b6402589710016)))) (q (q (q (w 0x740f1804700b2 0x754021401d8dae 0x3b4139834b051a 0x8e002800b05c6) (w 0x8c02586d912e1 0x1b5c02c8047027e 0x4fc0174023803a 0x11436b801d0046)) (q (w 0x3d40858146803b 0x21ec29a80110a1e 0x37c24e843100a6 0x8c408880da8023) (w 0x54011c179000a 0x4436a87931136 0x9c022800b01da 0x7402281770e9e))) (q (q (w 0x8e00580228023 0x46022801111f1 0x4ac566851306e9 0x11400380ad0a6a) (w 0x3c031813b094a 0xb8c1a580ed0006 0x1b54002818304e6 0x4447c80450e9e)) (q (w 0x1e22003c01d008a 0x2862007c049048e 0x16841c5827b1466 0xb54116882701e2) (w 0x3b401186d5101e 0x2c23089170cf2 0x1d3c002801d008a 0x23ea003c007008a))))))) (q (q (q (q (q (q (w 0x131c413892d0626 0x3b4139800305c6 0x1140bb86d50faa 0x7400380050cf2) (w 0x11c02280388007 0xe00186d5000f 0x904554842102d9 0x3540c6802102c6)) (q (w 0x14c30280508023 0x179c4028af90626 0x201c598838b01e2 0x1ffc2d084d50022) (w 0x35400487f70016 0x9cc09d80050f76 0x1eec04c877b01da 0x47a004c01d0006))) (q (q (w 0x83410a85390c3e 0x4cc53d81910047 0x21ac01880df00a6 0x28844e681970362) (w 0x9cc09d82611086 0x12c417802704f6 0x482012c0050016 0x10840bd863100d6)) (q (w 0x9440b40298482 0x74001800b0f06 0x19241c1810c804b 0x840b1807f0cb2) (w 0x86002803f02fe 0x27840c881c90045 0x224c06f80530266 0x84075878b139a)))) (q (q (q (w 0x11fc28181128047 0x54c066843d0162 0x121439380eb023a 0x19e4011838b12a2) (w 0x12c03280270b42 0x245c0cf81b10536 0x4ec14c81970042 0x1400580ed04e6)) (q (w 0x1ad400681048047 0x207402e870b01be 0xa044e6811d0dba 0x1df440982ef0716) (w 0x8448b8023103e 0x4ec35886790016 0x1942d0827301da 0x6c40cb803b0096))) (q (q (w 0x144968299033e 0x9cc0058028801b 0x245c0bf800e8043 0x32007c005007e) (w 0x3607680270042 0x5fc0b1807f0ff9 0x2400680248047 0x7400180ed008e)) (q (w 0x36001801d0112 0x5fc08e81530f99 0x10243e587bf0e5a 0x2a1c02581b1033e) (w 0x1ef413d8a2111c2 0x1f0439d87c5007e 0xc00785af0502 0x343bb800b003a))))) (q (q (q (q (w 0x960028009008e 0x6343e5814300e9 0x14005803f02fe 0x147c25e82ec8053) (w 0x1ad431f8347047a 0x474385805d020a 0x30c0cf86e90dba 0x1a6447788e5139a)) (q (w 0x1cec02587bf04fa 0xe2c15782810f82 0x16bc0de80290f9a 0x1f143bb800f0cf2) (w 0x3401280050016 0x740018009008e 0x105c07f862e8013 0x201c129825b01aa))) (q (q (w 0x7845a7811915aa 0x143ff877b0fee 0x345328046801b 0x2c00e80030012) (w 0x4402d8036801b 0x46013818d02c6 0x14e430285030025 0x2c3ff805300a2)) (q (w 0x4e0088807004e 0x4c40284b30059 0x201c1c585b5081a 0x3c2d180270022) (w 0x2c3ff801d0006 0x78c00480050ef6 0x62006c003001a 0x24358804713c6)))) (q (q (q (w 0x1cac0a94009801a 0x67c452811d0002 0x2e7414080230362 0x9cc00a80210276) (w 0x1c3ea804701da 0x1db4013800f007e 0x2e3c41f882710be 0x168440780030096)) (q (w 0xb54022800b10ea 0x6002801d0012 0x1c02280890fa9 0x40048003003a) (w 0x9cc010801a8003 0x1e0c1820701da 0xc4c31f821d0419 0xc6c0af82b902d2))) (q (q (w 0x168433c838b0912 0x5d41064009800a 0x24403818d094a 0x1c3dd81e10232) (w 0x143fb800b0ffe 0xb8c0108a46800f 0x382006c18301da 0x23ba007c4a501b2)) (q (w 0x109c21781b1019a 0x2428f8a2102e2 0x834281818d0f9a 0x4600287c10e76) (w 0x2be42c182b50145 0x1433c838b0912 0x1f340c6800e8027 0x4430281db0026)))))) (q (q (q (w 0x1efc3e0873b021e 0x142d7803f0f8a 0x3e00582370096 0x7941c580c514a1) (w 0x2cc3e681b1033e 0x12940478a210f96 0x79c120847d053a 0x1f0400781750626)) (q (w 0x19e411b87c50e76 0x1c00680470016 0x340238a6b000a 0x740008003000e) (w 0x3e02288a4800f 0x70c252808b08e1 0x1814004800f031a 0x206c00281e1002e))) (q (w 0xfc116800d028a 0xc00380050016 0x60c017801d0002 0x7c00e80030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h64 h94 h96 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2435198 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R u37 (R u7 Z1973 7) 37),Z2798⟩,⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1245 57),(R u60 Z2226 60),(R u57 Z3013 57)⟩,⟨Z529,(R u96 (R u94 Z1538 94) 96),Z2381,Z3424⟩,⟨Z802,Z1759,(R Z2618 u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,(R u120 Z2057 120),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z367 71),Z4141,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2253,(R u121 Z3136 121)⟩,⟨Z577,(R u96 Z1580 96),Z2430,Z3746⟩,⟨Z871,(R Z1842 u164 164),(R u60 Z2655 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),Z2124,(R u57 Z2927 57)⟩,⟨Z450,Z1368,(R u101 Z2307 101),Z3251⟩,⟨(R Z646 u69 69),(R u96 (R u94 Z1634 94) 96),(R Z2486 u128 128),Z3902⟩,⟨Z897,(R u37 Z1873 37),(R u120 Z2692 120),Z3985⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,(R (R Z1206 u32 32) u56 56),Z2170,(R u121 Z2943 121)⟩,⟨Z486,(R u96 Z1432 96),Z2356,Z3322⟩,⟨(R u71 Z745 71),Z1726,(R (R Z2562 u58 58) u178 178),Z3924⟩,⟨Z926,(R u37 Z1906 37),Z2762,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z973,(R u101 (R u71 Z1999 71) 101),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1265 121),(R u60 Z2231 60),(R u121 Z3037 121)⟩,⟨Z540,(R u96 (R u94 Z1542 94) 96),Z2388,Z3488⟩,⟨(R u1 Z814 1),Z1765,Z2632,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R u57 Z2070 57),(R u120 Z2898 120)⟩,⟨⟨Z386,Z4147,Z386,Z386⟩,(R u94 Z1327 94),Z2260,(R u121 Z3143 121)⟩,⟨Z588,(R u96 Z1584 96),Z2462,Z3823⟩,⟨Z877,Z1846,(R u60 Z2662 60),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u71 Z1161 71),(R (R Z2141 u58 58) u170 170),(R u121 Z2931 121)⟩,⟨Z460,Z1386,(R u101 Z2316 101),Z3257⟩,⟨(R u94 Z695 94),(R u96 (R u94 Z1646 94) 96),(R u57 Z2493 57),Z3906⟩,⟨Z904,(R u37 Z1885 37),(R u37 Z2706 37),Z3989⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u120 (R u96 Z1217 96) 120),(R Z2195 u171 171),(R u121 Z2978 121)⟩,⟨Z496,(R (R Z1469 u30 30) u157 157),Z2362,Z3327⟩,⟨Z758,Z1736,Z2583,Z3928⟩,⟨Z940,(R u101 Z1932 101),(R Z2776 u56 56),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u28 28) u148 148),Z2029,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1276 121),(R u60 Z2237 60),(R u121 Z3041 121)⟩,⟨Z548,(R u94 Z1551 94),Z2411,Z3641⟩,⟨(R u65 Z845 65),Z1799,Z2643,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1032,(R u121 Z2093 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4153,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1353,(R Z2270 u124 124),Z3158⟩,⟨Z596,(R u96 Z1589 96),Z2468,Z3866⟩,⟨Z881,Z1857,Z2676,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R u71 Z1171 71),Z2158,(R u121 Z2935 121)⟩,⟨Z470,Z1391,Z2325,(R Z3261 u128 128)⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3915⟩,⟨Z910,(R u101 Z1891 101),(R u101 Z2732 101),Z3993⟩⟩,⟨⟨⟨Z191,Z4108,Z191,Z191⟩,(R u96 Z1225 96),Z2217,(R u121 Z2982 121)⟩,⟨Z503,(R u96 (R u94 Z1527 94) 96),Z2369,Z3353⟩,⟨(R u96 Z790 96),Z1751,Z2590,Z3937⟩,⟨Z948,(R u101 Z1937 101),Z2786,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,Z2052,Z2850⟩,⟨⟨(R u7 Z344 7),Z4135,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u60 Z2242 60),(R u57 Z3112 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1566,Z2418,Z3663⟩,⟨Z865,Z1818,Z2647,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z430 65),Z4161,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2278 37),(R u94 Z3204 94)⟩,⟨(R (R Z621 u5 5) u14 14),Z1597,Z2479,(R Z3898 u14 14)⟩,⟨Z889,Z1867,Z2683,Z3980⟩⟩,⟨⟨⟨Z164,Z4091,Z164,Z164⟩,Z1177,Z2166,(R u121 Z2939 121)⟩,⟨Z479,(R u96 Z1425 96),Z2340,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3919⟩,⟨Z919,(R u101 Z1898 101),Z2748,Z3999⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4114,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1235,Z2221,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z522,(R u94 Z1532 94),Z2373,Z3388⟩,⟨Z797,Z1755,Z2594,Z3941⟩,⟨Z956,(R u101 Z1941 101),(R u120 Z2793 120),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2227,(R u57 Z3014 57)⟩,⟨Z531,(R u96 (R u94 Z1539 94) 96),Z2382,Z3427⟩,⟨(R u96 Z803 96),Z1760,(R Z2619 u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,Z2059,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1317,Z2254,(R u121 Z3137 121)⟩,⟨Z579,(R u96 Z1581 96),Z2432,Z3756⟩,⟨Z873,(R Z1843 u164 164),(R u60 Z2656 60),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),Z2126,(R u57 Z2928 57)⟩,⟨Z454,Z1375,(R u101 Z2310 101),Z3253⟩,⟨(R Z647 u69 69),(R u96 (R u94 Z1635 94) 96),(R Z2487 u128 128),Z3903⟩,⟨Z899,(R u37 Z1879 37),(R Z2697 u124 124),Z3986⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,(R u96 Z1210 96),(R Z2191 u171 171),(R u121 Z2944 121)⟩,⟨Z487,(R u96 Z1437 96),Z2358,Z3323⟩,⟨(R u71 Z748 71),Z1728,(R (R Z2563 u58 58) u178 178),Z3925⟩,⟨Z932,(R u37 Z1907 37),Z2771,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1270 121),Z2232,(R u121 Z3038 121)⟩,⟨Z541,(R u94 Z1543 94),Z2389,Z3500⟩,⟨(R u1 Z821 1),Z1773,Z2637,Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4051,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R u57 Z2074 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4148,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1331 94),Z2262,(R u121 Z3144 121)⟩,⟨Z593,(R u96 Z1585 96),Z2463,Z3824⟩,⟨Z878,Z1848,Z2663,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,(R u71 Z1163 71),(R (R Z2143 u58 58) u170 170),(R u121 Z2932 121)⟩,⟨(R Z461 u14 14),Z1388,(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨Z696,(R (R u96 Z1657 96) u128 128),(R u57 Z2497 57),Z3907⟩,⟨Z905,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37),Z3990⟩⟩,⟨⟨⟨Z188,Z4105,Z188,Z188⟩,(R u96 Z1219 96),(R Z2196 u171 171),(R u121 Z2979 121)⟩,⟨Z497,(R (R Z1470 u30 30) u157 157),Z2366,Z3328⟩,⟨Z776,Z1737,Z2586,Z3930⟩,⟨Z944,(R u101 Z1933 101),(R u120 Z2780 120),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,Z2048,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1277 121),Z2238,Z3105⟩,⟨Z557,Z1553,Z2412,Z3644⟩,⟨(R u65 Z847 65),Z1813,Z2644,Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1053,(R u121 Z2096 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4156,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1355,(R Z2273 u124 124),(R u64 Z3160 64)⟩,⟨Z597,Z1590,Z2470,Z3868⟩,⟨Z882,Z1861,Z2677,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,(R u71 Z1172 71),Z2161,(R u121 Z2936 121)⟩,⟨Z473,Z1392,Z2329,(R Z3262 u128 128)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3916⟩,⟨Z911,(R u101 Z1892 101),(R u101 Z2734 101),Z3994⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R u120 (R u96 Z1226 96) 120),Z2218,(R Z2998 u124 124)⟩,⟨Z509,(R u96 (R u94 Z1528 94) 96),Z2370,Z3382⟩,⟨Z791,Z1752,Z2591,Z3938⟩,⟨Z950,(R u101 Z1938 101),(R u120 Z2790 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1005,(R u120 Z2054 120),Z2858⟩,⟨⟨(R u71 Z361 71),Z4138,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2243 60),(R u57 Z3118 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1571,Z2420,Z3665⟩,⟨Z866,Z1822,(R u60 Z2649 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z436,Z4167,Z436,Z436⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2281 37),(R Z3205 u128 128)⟩,⟨Z626,Z1598,(R Z2482 u128 128),Z3899⟩,⟨Z891,Z1868,(R u120 Z2685 120),Z3981⟩⟩,⟨⟨⟨Z179,Z4092,Z179,Z179⟩,Z1182,Z2167,(R u121 Z2940 121)⟩,⟨Z481,(R u96 Z1426 96),Z2341,Z3317⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),Z2541,Z3920⟩,⟨Z921,(R u101 Z1901 101),Z2753,Z4000⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1239 57),Z2222,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z523,(R u94 Z1533 94),Z2374,Z3390⟩,⟨(R u96 Z798 96),Z1756,Z2610,Z3942⟩,⟨Z958,Z1957,(R u120 Z2794 120),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨(R u71 Z321 71),Z4120,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),Z2228,(R u57 Z3015 57)⟩,⟨Z535,(R u96 (R u94 Z1540 94) 96),Z2383,Z3445⟩,⟨(R u96 Z804 96),Z1761,Z2627,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,Z2064,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z369 71),Z4145,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1325 94),Z2256,(R u121 Z3138 121)⟩,⟨Z583,(R u96 Z1582 96),Z2434,Z3813⟩,⟨Z875,(R Z1844 u164 164),Z2657,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R (R Z2138 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z455,Z1378,(R u101 Z2311 101),Z3255⟩,⟨(R Z651 u69 69),(R u96 (R u94 Z1643 94) 96),Z2488,Z3904⟩,⟨Z902,(R u37 Z1880 37),Z2700,Z3987⟩⟩,⟨⟨⟨Z185,Z4102,Z185,Z185⟩,(R u96 Z1213 96),(R Z2193 u171 171),(R u121 Z2945 121)⟩,⟨Z491,(R Z1444 u124 124),Z2359,Z3324⟩,⟨(R u71 Z749 71),Z1729,(R (R Z2565 u58 58) u178 178),Z3926⟩,⟨Z935,(R u37 Z1910 37),Z2772,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u28 28) u148 148),Z2011,(R u120 Z2836 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4129,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1271 121),(R u60 Z2233 60),(R u121 Z3039 121)⟩,⟨Z545,(R u94 Z1545 94),Z2392,Z3550⟩,⟨(R u65 Z840 65),Z1787,Z2641,Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u57 Z2076 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4151,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1338,Z2264,(R u121 Z3149 121)⟩,⟨Z594,(R u96 Z1586 96),Z2465,Z3825⟩,⟨Z879,Z1849,(R u60 Z2667 60),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u71 Z1165 71),Z2145,(R u121 Z2933 121)⟩,⟨(R Z462 u14 14),Z1389,(R u101 Z2320 101),(R Z3259 u128 128)⟩,⟨(R u94 Z697 94),(R u37 (R u1 Z1666 1) 37),(R u57 Z2499 57),Z3908⟩,⟨Z906,(R u101 Z1889 101),(R Z2722 u181 181),Z3991⟩⟩,⟨⟨⟨Z189,Z4106,Z189,Z189⟩,(R u96 Z1222 96),Z2198,(R u121 Z2980 121)⟩,⟨Z499,(R (R Z1472 u30 30) u157 157),Z2367,Z3351⟩,⟨(R (R Z782 u14 14) u32 32),Z1749,Z2588,Z3935⟩,⟨Z945,(R u101 Z1934 101),(R u120 Z2781 120),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,(R u120 Z2049 120),Z2843⟩,⟨⟨(R u7 Z342 7),Z4133,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1282,(R u60 Z2239 60),(R u57 Z3110 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1564,Z2414,Z3645⟩,⟨Z859,Z1814,Z2645,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z427 65),Z4157,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1358,(R Z2274 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z598,Z1592,Z2472,Z3896⟩,⟨Z883,Z1865,(R u120 Z2679 120),(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z162,Z4089,Z162,Z162⟩,(R u71 Z1174 71),Z2164,(R u121 Z2937 121)⟩,⟨Z476,Z1393,Z2330,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3917⟩,⟨Z915,(R u101 Z1895 101),(R u101 Z2736 101),Z3997⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4112,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1227 120),Z2219,Z2999⟩,⟨Z512,(R u96 (R u94 Z1529 94) 96),Z2371,Z3384⟩,⟨(R u96 Z794 96),Z1753,Z2592,(R Z3939 u14 14)⟩,⟨Z952,(R u101 Z1939 101),(R u120 Z2791 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1008,Z2055,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z365 71),Z4139,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,(R u57 Z3123 57)⟩,⟨Z573,Z1572,Z2424,Z3666⟩,⟨Z868,(R Z1839 u164 164),Z2650,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,Z2117,(R u57 Z2925 57)⟩,⟨Z440,(R (R Z1365 u28 28) u155 155),(R u37 Z2291 37),Z3211⟩,⟨Z629,Z1605,(R Z2484 u128 128),Z3900⟩,⟨Z892,Z1869,(R u120 Z2686 120),Z3982⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,Z1183,Z2168,(R u121 Z2941 121)⟩,⟨Z482,Z1428,Z2346,Z3319⟩,⟨(R u71 Z739 71),Z1712,Z2548,Z3922⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z2758,Z4001⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1242 57),Z2223,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z525,(R u94 Z1536 94),Z2378,Z3412⟩,⟨(R u96 Z800 96),Z1757,(R Z2615 u179 179),Z3943⟩,⟨Z961,(R u37 (R u7 Z1962 7) 37),(R u120 Z2795 120),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u101 (R u71 Z1997 71) 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z327 71),Z4121,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1251 57),(R u60 Z2229 60),(R u121 Z3036 121)⟩,⟨Z538,(R u96 (R u94 Z1541 94) 96),Z2385,Z3469⟩,⟨Z811,Z1763,Z2630,Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R u57 Z2067 57),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z370 71),Z4146,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1326 94),Z2258,(R u121 Z3142 121)⟩,⟨Z587,(R u96 Z1583 96),Z2435,Z3821⟩,⟨Z876,Z1845,(R u60 Z2661 60),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u7 Z1149 7),(R (R Z2140 u58 58) u170 170),(R u121 Z2930 121)⟩,⟨Z456,Z1384,(R u101 Z2313 101),Z3256⟩,⟨(R u94 Z690 94),(R u96 (R u94 Z1644 94) 96),(R u57 Z2490 57),Z3905⟩,⟨Z903,(R u37 Z1883 37),(R u37 Z2703 37),Z3988⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,(R u120 Z1215 120),(R Z2194 u171 171),(R u121 Z2977 121)⟩,⟨Z493,Z1447,Z2361,Z3325⟩,⟨(R u71 Z751 71),Z1732,(R (R Z2567 u58 58) u178 178),Z3927⟩,⟨Z938,(R u37 Z1911 37),Z2773,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z995 u28 28) u148 148),Z2022,(R u120 Z2837 120)⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R u121 Z1274 121),(R u60 Z2235 60),(R u121 Z3040 121)⟩,⟨Z546,(R u94 Z1546 94),Z2409,Z3608⟩,⟨(R u65 Z843 65),Z1788,Z2642,Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4053,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u57 Z2080 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4152,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1341,Z2267,(R u121 Z3150 121)⟩,⟨Z595,(R u96 Z1588 96),Z2466,Z3854⟩,⟨Z880,Z1853,(R u120 Z2674 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u71 Z1169 71),Z2152,(R u121 Z2934 121)⟩,⟨Z467,Z1390,(R u101 Z2322 101),(R Z3260 u128 128)⟩,⟨(R u94 Z698 94),(R u37 (R u1 Z1672 1) 37),(R u57 Z2503 57),Z3914⟩,⟨Z909,(R u101 Z1890 101),(R u101 Z2729 101),Z3992⟩⟩,⟨⟨⟨Z190,Z4107,Z190,Z190⟩,(R u120 (R u96 Z1223 96) 120),Z2201,(R u121 Z2981 121)⟩,⟨Z500,Z1499,Z2368,Z3352⟩,⟨(R u96 Z787 96),Z1750,Z2589,Z3936⟩,⟨Z947,(R u101 Z1936 101),(R u120 Z2783 120),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z1000,(R u120 Z2051 120),Z2847⟩,⟨⟨(R u7 Z343 7),Z4134,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,(R u60 Z2240 60),(R u57 Z3111 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1565,Z2415,Z3651⟩,⟨Z864,Z1817,Z2646,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z428 65),Z4160,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1362 u28 28) u155 155),(R Z2275 u124 124),(R u94 Z3194 94)⟩,⟨Z599,Z1594,Z2476,(R Z3897 u14 14)⟩,⟨Z884,Z1866,(R u120 Z2680 120),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z163,Z4090,Z163,Z163⟩,(R u71 Z1175 71),Z2165,(R u121 Z2938 121)⟩,⟨Z477,(R u96 Z1421 96),Z2335,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3918⟩,⟨Z917,(R u101 Z1896 101),(R u101 Z2742 101),Z3998⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 (R u96 Z1228 96) 120),Z2220,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z515,(R u96 (R u94 Z1530 94) 96),Z2372,Z3385⟩,⟨(R u96 Z796 96),Z1754,Z2593,Z3940⟩,⟨Z954,(R u101 Z1940 101),(R u120 Z2792 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1009,(R u120 Z2056 120),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z366 71),Z4140,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2251,(R u121 Z3132 121)⟩,⟨Z576,(R Z1577 u32 32),Z2427,Z3670⟩,⟨Z869,(R Z1840 u164 164),Z2651,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1119 94),Z2122,(R u57 Z2926 57)⟩,⟨Z443,(R (R Z1366 u28 28) u155 155),(R u101 Z2304 101),Z3231⟩,⟨Z632,(R u96 (R u94 Z1633 94) 96),(R Z2485 u128 128),Z3901⟩,⟨Z894,Z1870,Z2689,Z3983⟩⟩,⟨⟨⟨Z182,Z4099,Z182,Z182⟩,Z1194,Z2169,(R u121 Z2942 121)⟩,⟨Z484,(R u96 Z1431 96),(R Z2351 u14 14),Z3321⟩,⟨(R u71 Z740 71),Z1724,Z2551,Z3923⟩,⟨Z924,Z1905,Z2760,Z4003⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4117,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1244 57),Z2225,(R u57 Z3012 57)⟩,⟨Z526,(R u96 (R u94 Z1537 94) 96),Z2380,Z3417⟩,⟨(R u96 Z801 96),Z1758,(R Z2616 u179 179),Z3944⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),Z2796,Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
