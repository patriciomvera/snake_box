import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2481076 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 2080894) (lf 123705863938193) (lf 123705863938193)) (lf 12550758555) (lf 51133398294557)) (node (node (lf 1302673) (lf 3309873) (lf 1302673) (lf 1302673)) (lf 56628540153895) (lf 46734412128261) (lf 15772442787)) (node (node (lf 117110136348821) (lf 3244381) (lf 117110136348821) (lf 117110136348821)) (lf 59927477755949) (lf 14027432133) (lf 7449976939)) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (lf 3959840787) (lf 52232641470487) (lf 811059))) (node (node (node (lf 11074084997) (lf 3227913) (lf 11074084997) (lf 11074084997)) (lf 11476983971) (lf 106115557187741) (lf 995415378645057692)) (node (node (lf 14027071633) (lf 3440955) (lf 14027071633) (lf 14027071633)) (lf 1035927981531652258) (lf 1026937276964839556) (lf 8707908163813707907236)) (node (node (lf 10256777031044749778962) (lf 3359079) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3288719403) (lf 123709085556937) (lf 59930565189677)) (node (node (lf 85837127663781805736280084) (lf 109963242962996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996995749) (lf 5973401685) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 40134926082057) (lf 40134926082057)) (lf 55528088969221) (lf 17114341559) (lf 140202699612375)) (node (node (lf 1220629) (lf 3375433) (lf 1220629) (lf 1220629)) (lf 128105521160357) (lf 99135754527527676485877828) (lf 135805726941351)) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (lf 35737416622125) (lf 14430150867) (lf 1648386740300103726)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 11437512780695877238806) (lf 5973286937) (lf 7986667575))) (node (node (node (lf 900812294652502148) (lf 3227943) (lf 900812294652502148) (lf 900812294652502148)) (lf 125906229469349) (lf 4362575905) (lf 8302034753247350751392)) (node (node (lf 46732801122309) (lf 3342673) (lf 46732801122309) (lf 46732801122309)) (lf 96218878664867) (lf 8560262138234951729288) (lf 7047258185)) (node (node (lf 101715631349897) (lf 3416479) (lf 101715631349897) (lf 101715631349897)) (lf 106114751766673) (lf 12544200349672429617172) (lf 15906709681)) (node (node (lf 35736342749209) (lf 139651399532616) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 8255168603) (lf 17114816731)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 35738222026797) (lf 51132995575837)) (node (node (lf 1187857) (lf 3424565) (lf 1187857) (lf 1187857)) (lf 10847144907794660253730) (lf 11953940561512800755716) (lf 55531981545509)) (node (node (lf 7822230220957885309074) (lf 3277151) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 90673421238059478307602444) (lf 14832738501) (lf 7449960491)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 12148170899) (lf 103367511432038939215052822) (lf 2056437))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 106115557138605) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (lf 57727112241161) (lf 179227241021511) (lf 1892455)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (lf 7449468967) (lf 15101206729) (lf 15906726061)) (node (node (lf 121506572230797) (lf 1474612) (lf 121506572230797) (lf 121506572230797)) (lf 134702859460773) (lf 5973401673) (lf 16443547829))) (node (node (node (lf 92918464454789) (lf 3244315) (lf 92918464454789) (lf 92918464454789)) (lf 55528894275589) (lf 12550856863) (lf 1843297)) (node (node (lf 29139004465171) (lf 3539273) (lf 29139004465171) (lf 29139004465171)) (lf 8560118009301034123428) (lf 99135754527527676485861384) (lf 9076870068535266394278)) (node (node (lf 48929945346057) (lf 3506547) (lf 48929945346057) (lf 48929945346057)) (lf 35737416605713) (lf 14430134419) (lf 17114718439)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 12282388647) (lf 123709622509769) (lf 16577781975))) (node (node (node (lf 42334217805837) (lf 3424553) (lf 42334217805837) (lf 42334217805837)) (lf 125905692565637) (lf 12953559201) (lf 1013430876934635680)) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (lf 129205167038635) (lf 1794253) (lf 15638257893)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953460905) (lf 121510330785941) (lf 130857723297968)) (node (node (lf 53328528777233) (lf 139652204838996) (lf 53328528777233) (lf 53328528777233)) (lf 833265998702641304) (lf 14967087323) (lf 2089087)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 33539064438813) (lf 121510733455517)) (node (node (lf 3288604689) (lf 3359031) (lf 3288604689) (lf 3288604689)) (lf 127005338443943) (lf 112713432342661) (lf 13134568226422339960868)) (node (node (lf 30238247673875) (lf 3490145) (lf 30238247673875) (lf 30238247673875)) (lf 130303739076749) (lf 14832738445) (lf 16846266603)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 12550824099) (lf 8191327264458147414166) (lf 2056439))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078338083) (lf 864795044787617948) (lf 12913288357932669026334)) (node (node (lf 5570224147) (lf 3522881) (lf 5570224147) (lf 5570224147)) (lf 10920940888539839889416) (lf 15436677319) (lf 108203214782563847118798918)) (node (node (lf 100615985488019) (lf 3244397) (lf 100615985488019) (lf 100615985488019)) (lf 1450159) (lf 1008921229187940496) (lf 15906480301)) (node (node (lf 121508719730829) (lf 109963377180726) (lf 121508719730829) (lf 121508719730829)) (lf 9002839869819446395028) (lf 6510288981) (lf 1040503))) (node (node (node (lf 110512261111941) (lf 3490077) (lf 110512261111941) (lf 110512261111941)) (lf 125905424130211) (lf 17114259631) (lf 123710025212113)) (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (lf 8560118009301034107016) (lf 114912455598217) (lf 9076870067985174806694)) (node (node (lf 10330573015638421454856) (lf 3408249) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 106114751783085) (lf 51132995625029) (lf 140203773485231)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (lf 9076626847213796245654) (lf 123709622493337) (lf 206716105719896))) (node (node (node (lf 112710479126669) (lf 3162411) (lf 112710479126669) (lf 112710479126669)) (lf 8412490009117514285188) (lf 869298094524989600) (lf 6778806307)) (node (node (lf 86321931657349) (lf 3359063) (lf 86321931657349) (lf 86321931657349)) (lf 1053937981860438178) (lf 1679437) (lf 15638257833)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (lf 3691421747) (lf 121510330671253) (lf 129757943038128)) (node (node (lf 123705863954589) (lf 139652339056726) (lf 123705863954589) (lf 123705863954589)) (lf 11584825526706189451290) (lf 14967070931) (lf 17114816735)))) (node (node (node (node (lf 4630683653) (lf 3522821) (lf 4630683653) (lf 4630683653)) (lf 11208532131) (lf 33538661785629) (lf 121510330736797)) (node (node (lf 10805715081) (lf 3506487) (lf 10805715081) (lf 10805715081)) (lf 127005875364007) (lf 125908377247941) (lf 134706081079461)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (lf 8707655931444491223180) (lf 53331750395977) (lf 16040943787)) (node (node (lf 18143888187405) (lf 105564659515436) (lf 18143888187405) (lf 18143888187405)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 2056419))) (node (node (node (lf 40134925950981) (lf 3227927) (lf 40134925950981) (lf 40134925950981)) (lf 24741763391493) (lf 12953542815) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (lf 101716168335525) (lf 48933166964745) (lf 108203214782563297027211302)) (node (node (lf 819742003801809042) (lf 3244399) (lf 819742003801809042) (lf 819742003801809042)) (lf 16040452263) (lf 5704933395) (lf 69826438324327)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 30239992635415) (lf 5973385241) (lf 8523800679))) (node (node (node (lf 110512261243017) (lf 3457315) (lf 110512261243017) (lf 110512261243017)) (lf 99517413531813) (lf 1144019870952112286) (lf 123709890961569)) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (lf 32438613270563) (lf 128107668906121) (lf 57731273498665)) (node (node (lf 101715631349911) (lf 3506553) (lf 101715631349911) (lf 101715631349911)) (lf 12953460911) (lf 12544200349672429731908) (lf 16040960209)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 977398781112287384) (lf 8523833403))) (node (node (node (lf 918828891648401540) (lf 3457325) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239321546787) (lf 55531042054213) (lf 15772459235)) (node (node (lf 117108257235077) (lf 3539287) (lf 117108257235077) (lf 117108257235077)) (lf 26941055131685) (lf 7315497029) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 117657945423896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959873587) (lf 9002984002601856041108) (lf 1007715)) (node (node (lf 88521223381137) (lf 1867876) (lf 88521223381137) (lf 88521223381137)) (lf 94905178115550791936065562) (lf 16846119067) (lf 1040481))))) (node (node (node (node (node (lf 141839281831940) (lf 3227907) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454621) (lf 9224218816401005428890) (lf 53332555767885)) (node (node (lf 1433745) (lf 3326257) (lf 1433745) (lf 1433745)) (lf 56628540137507) (lf 55530505150469) (lf 1053968771944571042)) (node (node (lf 117110136283269) (lf 3277149) (lf 117110136283269) (lf 117110136283269)) (lf 59926403915789) (lf 14832771277) (lf 7315742763)) (node (node (lf 120409073885339) (lf 1277980) (lf 120409073885339) (lf 120409073885339)) (lf 12282405043) (lf 103367511432038939215151174) (lf 679987))) (node (node (node (lf 13221568645) (lf 3244301) (lf 13221568645) (lf 13221568645)) (lf 12013854883) (lf 103916399665325) (lf 1008927826794610844)) (node (node (lf 14027202705) (lf 3473723) (lf 14027202705) (lf 14027202705)) (lf 1384489) (lf 1630279) (lf 9003056068993060733092)) (node (node (lf 10256777044239291965458) (lf 3408231) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3288719399) (lf 14027432137) (lf 59930162339885)) (node (node (lf 85837127663780156267462668) (lf 116560312827956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 103915996995733) (lf 48934106603545) (lf 1728691))) (node (node (node (lf 9740061028098951421956) (lf 3490073) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 29140078338053) (lf 17114341551) (lf 1144037465621479638)) (node (node (lf 15944596496403) (lf 3408201) (lf 15944596496403) (lf 15944596496403)) (lf 128104447385737) (lf 99135754491495030974873608) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 35737416622121) (lf 14698586323) (lf 16040943847)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 1396180759362191382) (lf 123709622509781) (lf 17114783975))) (node (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (lf 125905424130181) (lf 1441187618913386528) (lf 1013431976714764448)) (node (node (lf 83417800140907063963435012) (lf 3195219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 102816082665643) (lf 8560262142083443769480) (lf 7047258153)) (node (node (lf 119309428007049) (lf 3359103) (lf 119309428007049) (lf 119309428007049)) (lf 12953460909) (lf 121510599237843) (lf 15906513073)) (node (node (lf 18143888220177) (lf 117661971955796) (lf 18143888220177) (lf 18143888220177)) (lf 101716973658265) (lf 6376087579) (lf 17114816699)))) (node (node (node (node (lf 10872832132) (lf 3326211) (lf 10872832132) (lf 10872832132)) (lf 123708011454609) (lf 35738222026781) (lf 12839366271999406604316)) (node (node (lf 1140957193) (lf 3473717) (lf 1140957193) (lf 1140957193)) (lf 100616656707747) (lf 11953940565911115702276) (lf 13134568226422340206660)) (node (node (lf 7822230220957683957892) (lf 3293535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 130303739125901) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550856883) (lf 122610110881943) (lf 2007267))) (node (node (node (lf 11074183301) (lf 3260687) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 106115557138589) (lf 52232909938719)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (lf 26940786647049) (lf 179227241136199) (lf 57731273482311)) (node (node (lf 100615985504407) (lf 3441003) (lf 100615985504407) (lf 100615985504407)) (lf 11142328842871013457958) (lf 123709085524113) (lf 130307900350637)) (node (node (lf 103914386137229) (lf 139650057355316) (lf 103914386137229) (lf 103914386137229)) (lf 6936804533563976614036) (lf 48934106505241) (lf 16443416757))) (node (node (node (lf 110510650499205) (lf 3277083) (lf 110510650499205) (lf 110510650499205)) (lf 88255274378863047984037892) (lf 17114292407) (lf 6510288929)) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (lf 8560081976655523119240) (lf 119310502125765) (lf 8781695141208057757862)) (node (node (lf 10330320810210796666888) (lf 3539315) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416572945) (lf 14698569875) (lf 16040911023)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (lf 12282388631) (lf 123709622509721) (lf 16577781943))) (node (node (node (lf 9887797121270329483268) (lf 3457321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 12953526449) (lf 1859683)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (lf 129204361715875) (lf 1925325) (lf 128108608659657)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11879653521) (lf 117112149942421) (lf 1071986469257216176)) (node (node (lf 35736342700049) (lf 125358687682646) (lf 35736342700049) (lf 35736342700049)) (lf 864792845495894168) (lf 14832853203) (lf 8523735135)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 35738221977645) (lf 123709890928845)) (node (node (lf 82209907429036952849055752) (lf 3408183) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 127005875314855) (lf 125908377215173) (lf 130307497681093)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 130304812884109) (lf 15906480269) (lf 15906726059)) (node (node (lf 18143888236565) (lf 126455112319016) (lf 18143888236565) (lf 18143888236565)) (lf 12550824083) (lf 9076798002144061571222) (lf 2023651))) (node (node (node (lf 1122313) (lf 3358995) (lf 1122313) (lf 1122313)) (lf 55528357404707) (lf 851282596235411612) (lf 12913288357382577635358)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10920940892388331929608) (lf 15436792007) (lf 108203214782563847118798886)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 11745452199) (lf 1728595) (lf 130307497500845)) (node (node (lf 6936696433977169445004) (lf 116560447045686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9002857884217955877012) (lf 53332287332377) (lf 974951))) (node (node (node (lf 92919001391241) (lf 3522845) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499043) (lf 17114259615) (lf 123710025212065)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (lf 1400875) (lf 128106595131529) (lf 1908841)) (node (node (lf 10330573015638421438472) (lf 3424633) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11879702701) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 1302683) (lf 1572928) (lf 1302683) (lf 1302683)) (lf 106115288719541) (lf 119311307448473) (lf 2056315))) (node (node (node (lf 95118293049477) (lf 3244331) (lf 95118293049477) (lf 95118293049477)) (lf 8412526037914533249156) (lf 1613893) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (lf 1053944579064430763) (lf 5436448837) (lf 128108608430249)) (node (node (lf 32437673631771) (lf 105563317338136) (lf 32437673631771) (lf 32437673631771)) (lf 3959857203) (lf 9003002018649834406084) (lf 974947)) (node (node (lf 106113677910169) (lf 126458870415456) (lf 106113677910169) (lf 106113677910169)) (lf 11585104750433446281258) (lf 16846151899) (lf 17114783967)))) (node (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 11658630518499585654812) (lf 1008927827197329612)) (node (node (lf 11879456905) (lf 3522871) (lf 11879456905) (lf 11879456905)) (lf 819750800968704162) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (lf 8707709976289488486540) (lf 44535388905489) (lf 16846250155)) (node (node (lf 33537319477269) (lf 1409068) (lf 33537319477269) (lf 33537319477269)) (lf 1387137825643986964) (lf 1777753) (lf 2056403))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 22541666230281) (lf 22541666230281)) (lf 55528357437477) (lf 17114341563) (lf 140202833862871)) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (lf 101716168335497) (lf 57729259986953) (lf 131407277777063)) (node (node (lf 963857191877664914) (lf 3260783) (lf 963857191877664914) (lf 963857191877664914)) (lf 1958063) (lf 6107619411) (lf 61030076833839)) (node (node (lf 8117414155484147122316) (lf 1490998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1396146124410372118) (lf 6510288969) (lf 8523800631))) (node (node (node (lf 756688309946753156) (lf 3522851) (lf 756688309946753156) (lf 756688309946753156)) (lf 95119098552453) (lf 1144019870683611294) (lf 123709890896033)) (node (node (lf 29139004465157) (lf 3178833) (lf 29139004465157) (lf 29139004465157)) (lf 58827831877675) (lf 8560262142083443769540) (lf 7047274569)) (node (node (lf 88520954912905) (lf 3539321) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766697) (lf 12544200349672429731860) (lf 16040960177)) (node (node (lf 1826975) (lf 125357748158536) (lf 1826975) (lf 1826975)) (lf 106115288719513) (lf 1008925627905540248) (lf 8255266875))) (node (node (node (lf 918828892453732493) (lf 3522861) (lf 918828892453732493) (lf 918828892453732493)) (lf 56627600613411) (lf 46734143692805) (lf 15369789603)) (node (node (lf 117110136316053) (lf 3359067) (lf 117110136316053) (lf 117110136316053)) (lf 24741897609229) (lf 5167947789) (lf 15638012073)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 3691405347) (lf 9003002017000365523092) (lf 1007699)) (node (node (lf 106113677893785) (lf 139653278580836) (lf 106113677893785) (lf 106113677893785)) (lf 11585104749883086422042) (lf 9224371956933029675162) (lf 1040449))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 1548349) (lf 53332555767837)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (lf 56628540203047) (lf 55531042021381) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 90671650296583557193433100) (lf 15906513101) (lf 7449960547)) (node (node (lf 120407194820755) (lf 139648446742556) (lf 120407194820755) (lf 120407194820755)) (lf 12550840499) (lf 103367511432038939215151126) (lf 13651140118577370775602))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (lf 15235080355) (lf 103916399665309) (lf 1826911)) (node (node (lf 7674638256168252833928) (lf 3522875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 22542605918217) (lf 56630687899719) (lf 9003074083391570215076)) (node (node (lf 87421443301523) (lf 3424615) (lf 87421443301523) (lf 87421443301523)) (lf 7449485359) (lf 15101206733) (lf 1639370194860736556)) (node (node (lf 85837127663781805736230924) (lf 117659824472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101716973625493) (lf 6510288983) (lf 9224480056518695862450))) (node (node (node (lf 9740205152083120300036) (lf 3522841) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528894341157) (lf 17114341535) (lf 1008928926708973726)) (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (lf 128105521160329) (lf 99135754527523827993837576) (lf 135805189808295)) (node (node (lf 13745439023113) (lf 3359091) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605737) (lf 14295916691) (lf 17114718443)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 11437512780695877238806) (lf 119311441764553) (lf 17114783959))) (node (node (node (lf 24740957921293) (lf 3375401) (lf 24740957921293) (lf 24740957921293)) (lf 99517413499013) (lf 12953559225) (lf 1013431976714698912)) (node (node (lf 86321931657363) (lf 3342675) (lf 86321931657363) (lf 86321931657363)) (lf 129204361732267) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11879686289) (lf 119311307530437) (lf 15638077617)) (node (node (lf 35736342732825) (lf 126458065109076) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 6107586587) (lf 16846250171)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 7084274890716363292816) (lf 33539064504365) (lf 123709890978005)) (node (node (lf 3288473609) (lf 3506485) (lf 3288473609) (lf 3288473609)) (lf 127004935774371) (lf 117111747322053) (lf 13134568226422340206628)) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915460010125) (lf 13758931085) (lf 16040960235)) (node (node (lf 981886983952629915) (lf 109962437656616) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282388643) (lf 122609976533143) (lf 2007251))) (node (node (node (lf 13221666949) (lf 3293455) (lf 13221666949) (lf 13221666949)) (lf 29139809902627) (lf 106115557073053) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (lf 57727112224777) (lf 127008023060679) (lf 61029942616103)) (node (node (lf 118208171548823) (lf 3539307) (lf 118208171548823) (lf 118208171548823)) (lf 11879702699) (lf 14027399313) (lf 15906676941)) (node (node (lf 121506572181645) (lf 102266795671606) (lf 121506572181645) (lf 121506572181645)) (lf 9002857885867424759972) (lf 5973401625) (lf 134705476960436))) (node (node (node (lf 92919001325701) (lf 3326235) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552483) (lf 17114292399) (lf 106389051217826615441096736)) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (lf 8560118005452542083208) (lf 128106595147973) (lf 9076843046387410583718)) (node (node (lf 10330573015638421454868) (lf 3252619) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11215908654132681342992) (lf 981902380739747986) (lf 17114718383)) (node (node (lf 1319071) (lf 117660629778496) (lf 1319071) (lf 1319071)) (lf 12282290327) (lf 119311441666201) (lf 16577650871))) (node (node (node (lf 86321394720901) (lf 3506473) (lf 86321394720901) (lf 86321394720901)) (lf 6641602578041397330052) (lf 12953526433) (lf 6913040483)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 129205167022243) (lf 1925339) (lf 128108608659625)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953460881) (lf 121510599237781) (lf 130857723101360)) (node (node (lf 53328528744465) (lf 126458199326806) (lf 53328528744465) (lf 53328528744465)) (lf 1531963) (lf 16846135515) (lf 14093884496544902529118)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 6644129827) (lf 35738221977629) (lf 123709890928797)) (node (node (lf 10805715085) (lf 3424567) (lf 10805715085) (lf 10805715085)) (lf 127005338427555) (lf 117111478853765) (lf 130307766132901)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 16040943843)) (node (node (lf 51129505521691) (lf 1376296) (lf 51129505521691) (lf 51129505521691)) (lf 1482805) (lf 9076770979996205891734) (lf 2023635))) (node (node (node (lf 22541666164741) (lf 3277077) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275619) (lf 12953542839) (lf 123710025195735)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (lf 10920940892388331913224) (lf 1646665) (lf 108203214755541699262988326)) (node (node (lf 118209782145171) (lf 3162479) (lf 118209782145171) (lf 118209782145171)) (lf 1433771) (lf 5839167571) (lf 1067481769849749676)) (node (node (lf 8117288054694580748428) (lf 117659958689846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9002857885867424645268) (lf 5973385289) (lf 974935))) (node (node (node (lf 110511187435657) (lf 3178785) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565667) (lf 864793395251757214) (lf 123710025179345)) (node (node (lf 29138736029701) (lf 3391821) (lf 29138736029701) (lf 29138736029701)) (lf 32438747504683) (lf 128107668971721) (lf 7047274597)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 48933972254741) (lf 1144045712696983726)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 123709622395033) (lf 8523833451))) (node (node (node (lf 112711552966797) (lf 3309867) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113757855876) (lf 46734412161093) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (lf 1053944579064422562) (lf 7315529805) (lf 15638241481)) (node (node (lf 32437539397651) (lf 109961363914776) (lf 32437539397651) (lf 32437539397651)) (lf 3557187619) (lf 8117540287063797563540) (lf 974931)) (node (node (lf 123705863954585) (lf 1835104) (lf 123705863954585) (lf 123705863954585)) (lf 11585104750433446281242) (lf 14967070875) (lf 17114718431)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3178761) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12013838499) (lf 106115557187765) (lf 1008927827197329564)) (node (node (lf 14026940553) (lf 3359035) (lf 14026940553) (lf 14026940553)) (lf 1035923583082487970) (lf 954875284611965060) (lf 9003074085041039229124)) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (lf 8707709976289488437388) (lf 53331750363153) (lf 9224444023324234498218)) (node (node (lf 51129505521685) (lf 139649520484396) (lf 51129505521685) (lf 51129505521685)) (lf 1387141674136010772) (lf 53332287348821) (lf 2056371))) (node (node (node (lf 40133852274697) (lf 3375385) (lf 40133852274697) (lf 40133852274697)) (lf 29139809902597) (lf 12953510063) (lf 123710025162911)) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (lf 101716705222821) (lf 48933166948361) (lf 135805324288167)) (node (node (lf 963870386419859607) (lf 3285391) (lf 963870386419859607) (lf 963870386419859607)) (lf 1450033) (lf 5839151123) (lf 69826438291503)) (node (node (lf 8117414157133615890572) (lf 139650191573046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1396180759362289702) (lf 53332287234073) (lf 7986798679))) (node (node (node (lf 900803498022609028) (lf 3178789) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692598437) (lf 1144016572148727966) (lf 123709622460577)) (node (node (lf 46731190509573) (lf 3211601) (lf 46731190509573) (lf 46731190509573)) (lf 58827831894059) (lf 7969930299079227113608) (lf 7047274537)) (node (node (lf 119307280490633) (lf 3187075) (lf 119307280490633) (lf 119307280490633)) (lf 97318390276241) (lf 12544182333624451366932) (lf 16040927441)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 1794139) (lf 8255135803))) (node (node (node (lf 918828892453707908) (lf 3522863) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724216359) (lf 55530236715013) (lf 15772475619)) (node (node (lf 99516339626117) (lf 3539291) (lf 99516339626117) (lf 99516339626117)) (lf 59926403964965) (lf 7315628109) (lf 1049465172316979368)) (node (node (lf 102815008792731) (lf 1245208) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 9003002018649834291348) (lf 1007667)) (node (node (lf 123705863938201) (lf 1884262) (lf 123705863938201) (lf 123705863938201)) (lf 12685107379) (lf 1810525) (lf 794689))))) (node (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 35738222026805) (lf 53332555702301)) (node (node (lf 11678236816) (lf 3391797) (lf 11678236816) (lf 11678236816)) (lf 10846928735012546469922) (lf 11953868503918762827780) (lf 57731139264581)) (node (node (lf 7822122132367603810436) (lf 3244383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 90673421238059478307651620) (lf 14027432077) (lf 8255299691)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 12148170915) (lf 103367511405016791359471638) (lf 2023669))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (lf 8338730055520019054755) (lf 103916399599773) (lf 69825498701911)) (node (node (lf 1204243) (lf 3244349) (lf 1204243) (lf 1204243)) (lf 26940786663433) (lf 179226167279687) (lf 9003074085041038983332)) (node (node (lf 100615582834835) (lf 3457383) (lf 100615582834835) (lf 100615582834835)) (lf 3154468903) (lf 14027432081) (lf 15906726117)) (node (node (lf 121506572230805) (lf 125356405981236) (lf 121506572230805) (lf 121506572230805)) (lf 103915996881045) (lf 53332287348761) (lf 16443547861))) (node (node (node (lf 84122371432581) (lf 3195163) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404677) (lf 12550856879) (lf 1144036915530088606)) (node (node (lf 46730922074131) (lf 3490121) (lf 46730922074131) (lf 46730922074131)) (lf 6789194545579406164104) (lf 99135754527527676485877768) (lf 9076870068535266394310)) (node (node (lf 18143619768329) (lf 3391859) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 14698602707) (lf 16040943791)) (node (node (lf 6375596055) (lf 1523770) (lf 6375596055) (lf 6375596055)) (lf 12416639143) (lf 119311441764505) (lf 17114783927))) (node (node (node (lf 24740957888517) (lf 3408169) (lf 24740957888517) (lf 24740957888517)) (lf 125906229502117) (lf 12953559217) (lf 1013431976446263456)) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (lf 102815948431523) (lf 181426532859980) (lf 7047028777)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751733905) (lf 121510330785989) (lf 130857723298000)) (node (node (lf 53328528777241) (lf 1736788) (lf 53328528777241) (lf 53328528777241)) (lf 864792845495992488) (lf 104576584825608357357961242) (lf 16846119099)))) (node (node (node (node (lf 872488965) (lf 3391749) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 33539064504349) (lf 123709890977949)) (node (node (lf 5435957257) (lf 3522869) (lf 5435957257) (lf 5435957257)) (lf 100617059377319) (lf 125907840344261) (lf 13134550210374361710628)) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (lf 130304812884133) (lf 15906611405) (lf 15906726115)) (node (node (lf 981886983952621714) (lf 117659019165736) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388627) (lf 9076798002144061571270) (lf 2007219))) (node (node (node (lf 13221798021) (lf 3326223) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 103915996946589) (lf 12913153249393756520478)) (node (node (lf 3422740499) (lf 3440961) (lf 3422740499) (lf 3422740499)) (lf 10920940892388331929636) (lf 14362935495) (lf 57731273252903)) (node (node (lf 118209782161559) (lf 3178861) (lf 118209782161559) (lf 118209782161559)) (lf 11879702695) (lf 15101206673) (lf 15906676909)) (node (node (lf 121508719730837) (lf 105565330604086) (lf 121508719730837) (lf 121508719730837)) (lf 9002857885867424759956) (lf 53332287332425) (lf 2023543))) (node (node (node (lf 110511187370117) (lf 3391773) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063587) (lf 17114292383) (lf 123710025212121)) (node (node (lf 15944596496389) (lf 3260747) (lf 15944596496389) (lf 15944596496389)) (lf 8560118009301034123400) (lf 110514274869385) (lf 9076870068535266164902)) (node (node (lf 10330573011789929414664) (lf 3375481) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 97318524526761) (lf 1744981) (lf 140203773485287)) (node (node (lf 14966595743) (lf 123158187999296) (lf 14966595743) (lf 14966595743)) (lf 16577388695) (lf 123709622493385) (lf 974937))) (node (node (node (lf 95118293082253) (lf 3522857) (lf 95118293082253) (lf 95118293082253)) (lf 8412526040113757855906) (lf 106115557171377) (lf 7181475939)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 837765199746654370) (lf 15705260236) (lf 15638257865)) (node (node (lf 7969822190145161560200) (lf 98966247473176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1466419) (lf 119311307415701) (lf 130857454665904)) (node (node (lf 87046201075363972919820304) (lf 1753174) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 67624059232299) (lf 14832853147) (lf 17114816751)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 87650737709102135901454371) (lf 35738221912093) (lf 123709890863261)) (node (node (lf 14026940557) (lf 3473719) (lf 14026940557) (lf 14026940557)) (lf 127005875298467) (lf 125907571875973) (lf 128108474179749)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (lf 8707709976289488486564) (lf 1712209) (lf 16846282987)) (node (node (lf 51131384569883) (lf 100067101294636) (lf 51131384569883) (lf 51131384569883)) (lf 1387141674136125476) (lf 9076798002144061472918) (lf 2023603))) (node (node (node (lf 40133852209157) (lf 3211543) (lf 40133852209157) (lf 40133852209157)) (lf 29140078370853) (lf 12953542831) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (lf 97318121824421) (lf 40136939708425) (lf 108203214782563847118569510)) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (lf 1433767) (lf 6107603027) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1499191) (lf 48933972287513) (lf 974903))) (node (node (node (lf 110512261177481) (lf 3359011) (lf 110512261177481) (lf 110512261177481)) (lf 125906229436579) (lf 1144019870952112302) (lf 123709890961617)) (node (node (lf 46730922074117) (lf 3440973) (lf 46730922074117) (lf 46730922074117)) (lf 58827026571307) (lf 119311039013001) (lf 57731273498697)) (node (node (lf 84122774184073) (lf 3473785) (lf 84122774184073) (lf 84122774184073)) (lf 11879702697) (lf 51132995510293) (lf 16040960233)) (node (node (lf 1302679) (lf 116561655005256) (lf 1302679) (lf 1302679)) (lf 101717107974297) (lf 1008925627905638600) (lf 8523833435))) (node (node (node (lf 918820095555379332) (lf 3440941) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 55530505183301) (lf 15504023779)) (node (node (lf 99516071190661) (lf 3490135) (lf 99516071190661) (lf 99516071190661)) (lf 1417261) (lf 6241755205) (lf 15638241449)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 3557187603) (lf 9003002018649834406036) (lf 974899)) (node (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (lf 11585104750433446215706) (lf 14698569883) (lf 1148555360443678942)))) (node (node (node (node (lf 10000343173) (lf 3211529) (lf 10000343173) (lf 10000343173)) (lf 15235063971) (lf 106115557187757) (lf 1008927827197264028)) (node (node (lf 11879587985) (lf 3391803) (lf 11879587985) (lf 11879587985)) (lf 1035927981531660455) (lf 1026932878649892996) (lf 9003074085041039229092)) (node (node (lf 10256632915856673923090) (lf 3539301) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1433647) (lf 1513262256791060496) (lf 1941613)) (node (node (lf 51131384569877) (lf 100067638165556) (lf 51131384569877) (lf 51131384569877)) (lf 101716973740181) (lf 48934106603593) (lf 1859795))) (node (node (node (lf 40134926016521) (lf 3408153) (lf 40134926016521) (lf 40134926016521)) (lf 55528894308389) (lf 12953510047) (lf 140202833862815)) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128104984289445) (lf 57729259970569) (lf 128108608413863)) (node (node (lf 963870386419851410) (lf 3309935) (lf 963870386419851410) (lf 963870386419851410)) (lf 26941189365801) (lf 12470404365078758055954) (lf 1648378493627318318)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (lf 1396180759362289686) (lf 6510288921) (lf 7986798647))) (node (node (node (lf 900812294115631236) (lf 3211559) (lf 900812294115631236) (lf 900812294115631236)) (lf 99517145063557) (lf 1581121) (lf 1013431976714764496)) (node (node (lf 46732801187861) (lf 3244369) (lf 46732801187861) (lf 46732801187861)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (lf 11879686313) (lf 12544200348022960848916) (lf 15906709713)) (node (node (lf 18144022470681) (lf 1638472) (lf 18144022470681) (lf 18144022470681)) (lf 106115288703145) (lf 6376104027) (lf 17114816747))) (node (node (node (lf 148437157003280) (lf 3244337) (lf 148437157003280) (lf 148437157003280)) (lf 56628003282983) (lf 55531042086981) (lf 15504007331)) (node (node (lf 117108525670533) (lf 3178845) (lf 117108525670533) (lf 117108525670533)) (lf 59926672416805) (lf 100344827939109294114897932) (lf 1925227)) (node (node (lf 102814874558611) (lf 100066027552796) (lf 102814874558611) (lf 102814874558611)) (lf 3959840803) (lf 1761367) (lf 811091)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (lf 12550824091) (lf 53332555817045) (lf 3162371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25e2501c4930ae5 0xefa502c5a50b7e 0xef2503c5850f06 0x282614086b30f02) (w 0x2704505c4790ab1 0xb3a4e0c9bf138a 0x1db2506c6f10526 0x7c40434a0f8fea)) (q (w 0x1f842774a118402 0x37c1cc4a138fbe 0x285e4b08886942b 0x25844a84a1992a2) (w 0xc406880a9437 0x14bc1b5876e9017 0x287e34d82d0943b 0x1f42409c8131111))) (q (q (w 0x2534466488992a2 0x288600184e71006 0x288e040808308a9 0xefa512c96111d1) (w 0x206c4584a27821e 0x28a61b883989163 0x222c515c9431235 0x200a517c68d145b)) (q (w 0x208c401c003100a 0x6940d0806b02ea 0x20044af882680d7 0x5cc402c00300fe) (w 0x6940d0806702ea 0x1400482709047 0x28ce4b288909463 0x25944904a359156)))) (q (q (q (w 0x28de2a587a49243 0x199251cca33129d 0x86c17a4a3b8a5e 0x23b251ec31d0636) (w 0x8fc1cb48ed902e 0x2906397869e947f 0x290e39782670d3d 0x256a522c4730ab9)) (q (w 0x291e44787d11036 0x21a524c60f0cc9 0xa82525c1f70416 0x9141cb4a4d8442) (w 0x294611b8396949f 0x203603f880d105d 0x274165482f917e 0x1acc3c083c094a7))) (q (q (w 0x4041d94a558f7e 0x29664a2878494af 0x15da4eec6dd13b9 0x223252dc0e90a8a) (w 0x258441f4a5d91da 0x163a443c88714bf 0x206c4474a618a82 0x29962d689d894c7)) (q (w 0xd9418e80970ee1 0xa043594a678e5e 0x29ae0e985fa94d3 0x164a44ac9551129) (w 0x2e409c4a6d8a82 0x24844a74a6f83a2 0x19dc37686c894e3 0x254e4aa895294e7))))) (q (q (q (q (w 0x226a4b1c96512c5 0x2554492489b9036 0xe2407783ae924b 0x29de2a0859494eb) (w 0x15da488c9131221 0x15943514a798c2a 0x75c09d45658f3e 0x257c4654a7b87a2)) (q (w 0x29f603f84e7104e 0x224644889651079 0x28cc4324a7f829a 0x2a0e3d086a29503) (w 0x279a542c3690edd 0x174c0b54a878f56 0xda43b44a8981f6 0x2a362d885609517))) (q (q (w 0x2a48cc9551231 0x1b543474a8f81d2 0x14d43c24a918cda 0x2a5651289509527) (w 0x18145464a978aba 0xd7c1b48998951b 0x9641ef82c69333 0x2a543e84a9986b6)) (q (w 0x2a7607383ae9537 0x257c4234a9f8712 0x2a863e28592908f 0x1684551c5350ab9) (w 0x19ec5478578954b 0x15da547c7a70f3e 0xe1c1d64aa78a86 0x2aae20889c69553)))) (q (q (q (w 0x2a32556c24f0759 0x245a557c5b11536 0xd540434ab192c2 0x286e50d89169567) (w 0x214a43cc94310f1 0xa3c16748539036 0x7340434ab586aa 0x23aa55cc331156f)) (q (w 0x21a48dc91b1286 0xdc41de4abb8872 0x1a3a55fc7b7157b 0xe6a560c39b145a) (w 0x298c1cd4ac386e2 0xa2c1c683d0958b 0x1e9c24986a2958f 0x2b2e2a285789593))) (q (q (w 0x2b3625687c90b29 0xb32567c81512ad 0xd7c1684ad18526 0x25844274ad384b2) (w 0x2b5612983b2909f 0x21a56bc6770d39 0x9741684ad9866a 0x104c4cd4adb86be)) (q (w 0x2b7e173831695bb 0xb42570ca5d0ab9 0x1a3a571c2cf0432 0xd3c0434ae58cd6) (w 0x2b660e68ad8869f 0x10dc55d4ae78806 0x2ba63f18a009577 0x100a575c7fd13e9)))))) (q (q (q (q (q (w 0x113c0434aed85ce 0x9841d84aef889a 0x205e40b885095e3 0x1a7a428c8cb09cd) (w 0x12b42cc48cb8cf6 0x2bd6249869c95e7 0xb4257bc337059d 0x11240434af986d2)) (q (w 0x1eec1df4447888e 0x1d341ab876e95f7 0x28b6516839695fb 0x157257fc7d907e5) (w 0x3642db83990f06 0x131404784c09603 0x2c1629a85849607 0x1c0638087050d15))) (q (q (w 0x2c1e25986f3095d 0x1a32584c95f1001 0x101c1cb4b0b8cda 0x14b40434b0d86e6) (w 0xdb41ac8086961f 0x13c24a84e09623 0x2c5607c85789627 0x1c9c58bc6790d39)) (q (w 0x2c6e1ab80869633 0x21a58ec6370fed 0x151c2c74b1f8256 0x19f43634b218c6a) (w 0x18ec3fb4b238e86 0x98c24d86a2964b 0x1bac3514b278f4e 0x15ca594c6770926)))) (q (q (q (w 0x98c1664b2b8932 0x10741c283ac965b 0x62a597c7a907c2 0x9d2598c0b70bde) (w 0x23c2137c26f000e 0x3641ce427592ca 0x2cce50c839691e3 0x2cd614086df0561)) (q (w 0x2cde36c8281055d 0xed259cc56b0939 0xb221d5c3ab0f1e 0x16ec3e843b58dda) (w 0xa041de4b3b8f6e 0x1bac3664b3d8f7e 0x2cfe33b87c9095a 0x12725a0c12f07a1))) (q (q (w 0x1a7c351850b0046 0x2d0e5938263059a 0x2d16206837314a1 0x210a5a3c4970d45) (w 0x7440c748439226 0xccc11082f49693 0x2d3613e83bc9697 0x233a5a7c0750639)) (q (w 0xad2404c4e71012 0x1bec3b848cf8472 0x2d4e1b4877096a3 0x16d45aac6db0fa1) (w 0x3642ae4b578f66 0x27fe3d989fe96b3 0x16dc5adc04102a5 0x2d7e0f38b5a96bb))))) (q (q (q (q (w 0x2a8a5b0c4790ac1 0x16bc5b04b6388f2 0x1a3c3bf855c96c3 0x2d9e3028b6096cb) (w 0x2e45a44b6981be 0x2dae09785949693 0x2a4c47389651289 0x19b429a87bd0aba)) (q (w 0x2a4e336868a928b 0x23a25b6cab110cd 0x245c5b24a5f94be 0x1edc3e8491791d2) (w 0x233646684e696df 0xf424dec7b71379 0x246c2ae4b71826a 0x1f443b987750d1e))) (q (q (w 0x204648b881112a2 0x1a9248bc6e90d3d 0x99c1d94b738a1a 0x9841ef83ac96eb) (w 0x21a64aa886896ef 0x14d43e88a950ab5 0x253c3e84a958f6a 0x2dee51c87d096f3)) (q (w 0x21aa5bec129017d 0x2b3c4354815902a 0x7560ea818e90d7 0x1f42567ca470731) (w 0x3ec1d74b339666 0x2e0633686b096ff 0x1fa5c1c88702a5 0x206c4224827904e)))) (q (q (q (w 0x21064aa88409037 0xeb22dec5bd16bd 0x1cdc3b648458852 0xd841a8808692ab) (w 0x2d7e25286b486a3 0x2e1608c87c1077d 0xaca5c3c28b14f5 0x1e0c2ad4b8984ee)) (q (w 0x2a4a5c6c39b1717 0x8fc5614a9388f2 0x4540888804971f 0x2dde3d48b769723) (w 0x2e125c9c77b0ab5 0x28d61bc8463146a 0x2e5633986751441 0x11e42ae891b0d15))) (q (q (w 0x15f25cbc5350b3e 0x54a2bac5750f1a 0x1e8c2bc457d81b2 0xeca5ccc7ab0762) (w 0x2e6e3d585790f46 0x2fa5cec0c102a5 0xcdc55b4b9f8a92 0x14742634ba187a2)) (q (w 0x2e961b883c09747 0x2e9e1b984070731 0x2ea60a988870731 0x1b6459b8b6d0d19) (w 0x108c1d94bab8cda 0x1c343b74bad870a 0xe64443814a975f 0x234e46984e68297))))))) (q (q (q (q (q (q (w 0x156a5d8c3df0755 0x1725d9c39914ba 0x56e04c801f02b6 0x2ed63e187490d8d) (w 0x53a410c94d1041 0x1641674bb78222 0x2eee08c814e9773 0xa5dec77f0b05)) (q (w 0x6f25dfc95d0ffe 0xb3a5e0c06f03f2 0x1b225e1c36b00ae 0x1e1c3c582910e96) (w 0x2f1e1738226978b 0x2ed25e4c7cd0f49 0x1445964bcb8cee 0x188c274861c965b))) (q (q (w 0x188e37a869c8c3b 0x161a5e6c0330561 0x1e2c3504bcf8a6a 0x14c05246a78d4e) (w 0x2f4e13a894e97a3 0x21a5eac12f02d9 0x2aca5ebc45108a6 0x27744c64ab386ce)) (q (w 0x1b9c36d899293bb 0xdc4528499393ba 0x91411b899093bb 0x2f6623984da94a3) (w 0x2f6e21f843d010d 0x2f76284850309b5 0x163a4ffc7b113fd 0x18725efc5eb0bd2)))) (q (q (q (w 0x13ba30ec1fb0412 0x1dc45f0c50f0e1a 0x49c0b24be38ede 0x2f9e01186a297cb) (w 0x1a825f4c5350ab5 0x164a350c25d0cee 0x154c3474beb8252 0x8fc59945538efe)) (q (w 0x2fb61b887b70dc6 0x1db25f7c3e508e1 0x2eca5f8c7450e52 0x6443104bf381be) (w 0x2fde3a4876e97eb 0x1cc43b64bf98dde 0x1ed43db89b497f7 0x2ff61b88b3c936b))) (q (q (w 0x20aa4dec7b11379 0x12b42cb482b927a 0x9dc1de4bff8f92 0x16443ca85969803) (w 0x20c040845c8b23 0x1cbc12e86a68b2f 0x30163e48a729807 0x1fc412895d10a9)) (q (w 0x301e2a9855890ab 0x29f2604c71f0ed9 0x11c2605c62d0c52 0x88c3d24c0d87d2) (w 0x1f42112c2250447 0x1cbc3534c0f8dc2 0x140c287876c9823 0x1e7c3cd871c9827))))) (q (q (q (q (w 0x305e02c816e982b 0x1db260cc12f0b21 0x2e2c1cc4c1b8e9a 0x258444788e91717) (w 0x223e4ad89511166 0x16e44bc48e98fa2 0x9403e4c1d8b42 0x14c5e8816f0a22)) (q (w 0x11640428456983f 0x11662a580be88af 0xd4c0434125824a 0x259452c4c2186ca) (w 0x14a42e4865e94b3 0x1f42612c63b1847 0x257442e4c278dce 0x92e001824b0ffe))) (q (q (w 0x1b223ffc7810d19 0x19ec113485d8f32 0x27e04f8ab89853 0x229244ec9651139) (w 0x28ac34848a59166 0xa041584ab992ae 0x30b623c84c49857 0x20da400c8010005)) (q (w 0x1fa584c0031612 0x4642c2482b9056 0x12b43634c2f8a6a 0x19b43594c318f92) (w 0x2cc60d38b309867 0x29d2526c3331499 0x1e9c5944a758f56 0x2f163788bc49653)))) (q (q (q (w 0x2ad2521c7a91485 0x1bdc56d4ab587b2 0x2bee1bc8afa95b7 0x2c4a585c6d51615) (w 0x1bb43504b138ba6 0x2f0e37d8bc28d43 0x30ba2bec5b90af9 0x168454a4c2f8b46)) (q (w 0x208e2088822952b 0x72001c8070005 0x206400e4807901e 0x203e414807e803b) (w 0x1fa40cc82500fd 0x20c4049407f905a 0x2ce41980b28127 0x85a412c859042d))) (q (q (w 0x216c10b482990ae 0xcae43e832a842f 0x13fa273c8d109cd 0x236427f482d91aa) (w 0x13fe46b84fe9063 0x14fa419c8e30a7d 0x23f42f3453f91ca 0x179e47d85e690af)) (q (w 0x1c2a42cc92d0e15 0x251c3c2470b9256 0x21f64a5878490b7 0x2ca3c2c9490f09) (w 0x259441440b392ca 0x179e4b285e69053 0x249a462c9431189 0x250c41248d19286)))))) (q (q (q (q (q (w 0x20c64a18830904b 0x23da463c913118d 0x244c04948d59226 0x227e4b0889e8127) (w 0x20b2403c961100d 0x258442d482d92c2 0x21ee459887a90b7 0x72437c8b310dd)) (q (w 0x22cc10b401d9166 0xcae459832a842f 0x24d2438c95d10e1 0x257440c48b392ba) (w 0x22de4af88b69033 0x2142400c95f1001 0x257c419485192be 0x22f64a688bc9067))) (q (q (w 0x218241cc94d1071 0x24f449d4861929a 0xe49e800291af 0x1fa46cc90d1215) (w 0x2434273407f921a 0x2136454884c89cf 0x2ce2441c8a91105 0x1f0461748a9805a)) (q (w 0x239639484ee91c7 0x1e4c36748f78636 0xdc41df46cb8d96 0x1e3c3d1857a91f7) (w 0x5942e3813e91fb 0x1e6c2bc490b82de 0xe44201490d8f12 0x249e3d386a49227)))) (q (q (q (w 0x2921b0c3611575 0x142c2bd492b8092 0xddc401492d8a1e 0x3a45be493586ea) (w 0x24f63d38a029277 0x250e02a852d0149 0x251e1c983910015 0x25263d386790f49)) (q (w 0x16442c987c90961 0x16fc2dd89749297 0x16a42e08978929b 0x2574532897492bb) (w 0x257e3f385fa92bb 0xe644b0ca171125 0x5a24b2c37111f6 0x43c15dc1670576))) (q (q (w 0x1dc24bcc2770782 0x14bc3344a038a5e 0x1e243cd857694cb 0x74405c813e9673) (w 0x1f0c3a786c68173 0x30d63dd83bc985f 0x24a61bc23b0569 0x1272049c0650a3a)) (q (w 0x30e6351869f0a16 0xac261dc82f0955 0xaca61ec2790456 0x30fe5c8827d067e) (w 0x2bea620c47b0ac1 0x2e42621c14f1122 0xb544024c4584f2 0x311613e8c44988f))))) (q (q (q (q (w 0x11ec01c8239100d 0xef2624c0dd00ce 0x1eec1bc8afb188a 0x31363cf858e9897) (w 0x6f40dc80eb031d 0x30b63728c2c989f 0x31461c480eb075d 0xeb2629c3870015)) (q (w 0xe6262ac38704a6 0x1f6c1f94c5781b2 0x316e29c855a98b3 0xc261a380650611) (w 0x2ce29c81110165 0x20a262ec0350561 0x54a62fc2d90cea 0xe6a630c03b03da))) (q (q (w 0x76c2fd4c6392c2 0x11e45b24c6583a6 0x19b435a4c678dca 0x31a63df82810db2) (w 0xa72635c26b168d 0x18142ad429d866e 0x1582636c5b301a6 0x9d441e4c6f944a)) (q (w 0x75c05a813a98e3 0x43c0a7413b87a2 0xec41e880c118e7 0xad4159822904ee) (w 0x8ec3464c758706 0x21bc40d8c7498ef 0x31e648f868e98eb 0x238263dcab11185)))) (q (q (q (w 0x319a470c51f1016 0x5d41fc4c7d8b6e 0xe6c3c18b5898ff 0x247c48e8a6311da) (w 0x9dc3644c818d1e 0x320e34682af0cd6 0x156a311c48f0c45 0x2c42642c5370bfe)) (q (w 0x9941d54c87887e 0x157424288009913 0x19c42a98a589917 0x7ba646c37f045e) (w 0x2c2409141ef90aa 0x2e9a42ac5350a72 0x177c2ad4b0981b2 0x32463178c8f8a6e))) (q (q (w 0x5dc3008c8f0bcd 0x13dc30545e78a6e 0x18bc29a8aa50ab6 0x206441588ff1212) (w 0x240c30548ff991e 0x13dc2ae48099012 0xe0c1f544f78ab6 0xeba481c3b30756)) (q (w 0x1ad2647c38307a6 0x1041584c938cea 0xabc00982b2992b 0x325e27b88088027) (w 0x32661c183d30759 0x267a64dc22f0d19 0xdcc62b499f8f6e 0x327e2948664993b)))))))) (q (q (q (q (q (q (q (w 0x54a582c7b51609 0x1992650c03b03c6 0xd1c15a4ca38a4a 0x329e1bc83f4994b) (w 0x32a615a82110565 0x1a92655c7a913f1 0x14a44ef4cad8cf6 0x32c60f5880e995f)) (q (w 0x32ce1de8c45077d 0x27f2467c035119d 0x321c2384cb58e92 0x27ba65cc3d3196f) (w 0xef45c28277167e 0x1e445794cbb86f2 0x151c3d24af38f36 0x29160608a44997b))) (q (q (w 0xfea64dc6711935 0xe240054cbf838a 0x330e07e800a9983 0x275a662c1c507e9) (w 0x22041a64cc78b82 0x33261bc8b3c9103 0x2d921fdc37907f5 0x2ac451284850482)) (q (w 0x1ea413388449997 0x19fc14b86c8908b 0x333e3778ccd8f96 0x334646686711005) (w 0x334e3a287df0fed 0xefa66ac77f0d69 0x2d3266bc379022a 0x19bc3454b4d86f2)))) (q (q (q (w 0x336e0e0814e99b3 0x33761948325055d 0x337e1c0853910b5 0x33861bf867110b5) (w 0x31da671c7470ed9 0x19dc5214ce58cde 0x152c1c487a499cf 0x5cc0ef81a08a97)) (q (w 0x1c163828a5899d3 0x2a8a675c5a317d1 0x15245664aa38b46 0x235444c4ced826a) (w 0x34c0f28b5c99df 0x5e442688d299e3 0x2b41f983f50e06 0x19ec521470387ea))) (q (q (w 0x1a2c3bf8558909b 0x33d619c829a99e7 0x33de1b1842908e1 0x8e467cc3471721) (w 0x2cd461e83c10566 0x10436f87bf0502 0x1e2c3cf857899f7 0x33fe31d8a6099fb)) (q (w 0x1e9c2498cfd0d45 0xd942938bfa9a03 0x16b45bd83c297f7 0xdf44004d038232) (w 0x44c4024d0586f6 0x18ac4074d07822e 0xe3c0054d09919a 0xbb41134d0b871a))))) (q (q (q (q (w 0x1f340978a769a1b 0x14ec29e8a209a1f 0xe0c1eb83d09a23 0x33963908ce49a27) (w 0x3456068840f0731 0x345e01a80cf02a5 0x243648685091671 0x346630985250cd1)) (q (w 0x346e2bb802d093d 0x234444b4d1d8ae6 0x348629484e49a3f 0x129a691c1cb0271) (w 0x1acc358827f105e 0x320611f8c80905f 0x1e043bf8ae10735 0x1372570c23f1902))) (q (q (w 0x28945804c8188e6 0xdac58d4b01942e 0x2e1467788e29637 0x3496124839a99df) (w 0x1ad440088bb094d 0x349e3ba85350a72 0x15e2694c49b0015 0x9845d84d2b8ba6)) (q (w 0x34be3d185769a5b 0x34a2698c6770d99 0xec45cc8389070e 0x954134800a9a53) (w 0x34d645784629a67 0x2e1a69bc1e70299 0x53269cc38707aa 0x16f2638c58518e2)))) (q (q (q (w 0x270269dc95b1036 0x14d42a789bf0b3e 0x270606c8ae0937f 0x2b86345891b0ab1) (w 0x226269ec0d912c9 0x28944794d3f91da 0x14d42ad85831a83 0xf04448814e9a87)) (q (w 0x351e1b384709a8b 0x140864d4983fe 0xdc451f41098212 0x28fe25286b0821b) (w 0x32ca6a5c02f0939 0x16f26a6c7830eea 0x248435845bd81a2 0x354624a8b149a9f))) (q (q (w 0x3e42bc802302d5 0x35563bf86b09aa7 0x320634780331901 0x160a6abc5410ae5) (w 0x2d409f4d598a6a 0x352c34e4d5b82de 0x357611b82b49a97 0x4e26afc5090941)) (q (w 0x16542c781d9016a 0x29fe53f88fa9ac3 0x32626b1c0c10af1 0x3ec5cc4c998852) (w 0x359e054811e9acb 0x35a600f802b0599 0xe5a6b5c4791381 0x2e0c1ce47ff8ffe)))))) (q (q (q (q (q (w 0x35b606881e51707 0xa826b7c8d111d5 0x13026b8c6770cf6 0x200263dc68b18f6) (w 0x2f3a6b9c0c701ae 0x35d63df8119094a 0xa6a6bbc7830b0d 0x1b3c33f8d79866e)) (q (w 0x209a367c749176a 0xe1c6604d7b9a0a 0xf043c086b49983 0x23e447a889b11a2) (w 0x347c35a4d7d8f7e 0x161c3c1877f0782 0x4642d584a51afa 0x128c2ca4d7d8f7e))) (q (q (w 0x24841e086b5021e 0x8a43514d7f9466 0x9a4280849c9b03 0x1cbc34e869f0ee2) (w 0x76409c4d8386c6 0x9f413c88049b0b 0x361e4828630900b 0xe5a6c4c81b02a1)) (q (w 0xd7c3b44d8b8422 0x363e1b883969b1b 0x1ada6c8cab11111 0x34c54a4d9394e2) (w 0x365e6c88b0a9b2b 0x76c3fb4d998476 0x2bd26cdc7490f86 0x12b46874af58f4e)))) (q (q (q (w 0x2f2e3748bca9a1f 0x2c3e5fc8d9b161d 0xa43d3850d0939 0x974350869f063a) (w 0x30c2350c6770e5e 0x367633b8b3f19ea 0x35625a7c35f169d 0x19f43644d9f8946)) (q (w 0xf7c1644da18e86 0x19f46184da386d2 0x1ca417a4da58e86 0x339a6d3c31d062a) (w 0x8fc3484ce78dd2 0x36ae23c8aa49b53 0xe626d6c2451665 0xc8c3594daf8192))) (q (q (w 0x72c0b54db1864a 0x4ac0b641cb82de 0x12b467f4db387ba 0x2b461ee8ad099ff) (w 0x121a6daca1b0d19 0x2042243cbbf116a 0x1f4245ac4790b6a 0x36e61578db790d6)) (q (w 0x4bc3e685c714ed 0x36f61b38bda9b77 0xb1a668c66f19a1 0x10646d64dbf84ee) (w 0x1f426d6c7b706e2 0x36d63bb87811b6a 0x37062ae877f0d15 0x8fc1bb80c50735))))) (q (q (q (q (w 0xec421483ea9b87 0x12545cd4dc58766 0x372606f8a949b8f 0x372e1b887b71665) (w 0x2a726e6c41107e9 0x2aa254ec38907c2 0x2dca554c7a904ae 0x1f1465e4b738a26)) (q (w 0xcdc1134cbd8fc2 0x1f9c2774dcf866a 0x374e128800a9ba3 0xe3c5b84dd584c6) (w 0x375e20a89d296e3 0x3766164809b0599 0x9ce002800904e5 0x35ae2db86e51ad5))) (q (q (w 0x5b26edc0230941 0x5b26eec169003e 0xa5c1e84ddf80be 0x1d0c3684de1871a) (w 0xb744074de38cfa 0x1f6c1fa42dd919a 0x20ac4258a7d02f2 0x379602b82d09097)) (q (w 0x1d526f3c05905a1 0xcd41784de98e1a 0x15dc077800a9bd7 0x37be25684e09bdb) (w 0x12826f8c42b191d 0xe1c5564df38a16 0x37d613182d0955b 0x37de167805717b5)))) (q (q (q (w 0x266a6fcc2311005 0xf426fdc9a9081a 0x125c26f4dfd8526 0x33542c34dff80a2) (w 0x380612d82d099ab 0xb3a5c3c38d170d 0x127a701c2c90042 0x38162bc85770a12)) (q (w 0x381e127825f0015 0x151470387a30761 0x382e03681b29c13 0x1e12706c60f0bf5) (w 0x1272707c58711aa 0x75c1e84e11805a 0x11dc23e8a209c27 0x385e28e84c89c2b))) (q (q (w 0x7c0118a830761 0x1b5c3368b5e9507 0x109c0bf81ba96bf 0x152409a85989c33) (w 0x2e1e0048b869c37 0xa8270ec0d316cd 0xb44351832f0cee 0x1c00f8d69005a)) (q (w 0x38863d1858e9c3f 0x15dc01680b50015 0x1741664e238ae6 0x17455a4e259bb2) (w 0x841644e278106 0x2ad414783551c4e 0x34c63768d3086ab 0x2c5a6a4cd4917b5))))))) (q (q (q (q (q (q (w 0x37da58bc4930df2 0x2cb26fbc2930de6 0x36f46fb4b2d8df2 0x389e23c855c9bef) (w 0x34c2714c3671bc9 0x1a7a715c2930f96 0x161a716c7930f0e 0x355613a89211aaa)) (q (w 0x242768deb0805 0x1a320c3c1870726 0x35f26f5c66d0dae 0x9243474e2f8dbe) (w 0x184c2774e3188fa 0x4fc0b64e338c1a 0x38ba71ac08100a6 0x169c69b4e2f8502))) (q (q (w 0xd0453e45a78232 0x38de24985789a6f 0x100a71cc1d70279 0x26402f4e3b85d2) (w 0x38fe0e5813e9c7b 0x3dc720c25f0761 0xcc060816a9c87 0x161c262855d021e)) (q (w 0x247413a88c711da 0x1b5c23c868f122a 0x167c25285350cda 0x1ad46b7855c9c8b) (w 0x14d4252859f08f2 0x17a43234d6f8cda 0x2e1444d887c9c8f 0x36463183c090fb)))) (q (q (q (w 0xd46bd4c6386e2 0xcec38e4d7b8076 0x1e443c98e49866a 0x37463f28dd09c97) (w 0x3692617c67d185d 0x1f3470d4da58dde 0x2dc63e68b709c37 0x2c1249dc5491275)) (q (w 0x1cb43114b058b42 0x34361c88d0c8c47 0x2daa48bc677122d 0x1f145924b6b8f9a) (w 0x37fe37c8dfe964b 0x2c5a549c6d71525 0x1f9c0c34b178f4e 0x2ce1be80b2830f))) (q (q (w 0x345262fc37f18bd 0x1bac6ce4d1586e6 0x2d3e3988b4e9b3b 0xd526bac59f1ae9) (w 0x2cb45a1435587b2 0x24e0f48092965b 0x34e20f4c7a71a51 0x10546b64b438012)) (q (w 0x1b3e3e186ce9a53 0x3522350c6e90d41 0x1eac6f64d3987b2 0x35b63cf8e229a93) (w 0x35526f6c3d91bed 0x1f742f34d558f7a 0x340e3e08d028bcf 0x281a504c7bf1411))))) (q (q (q (q (w 0x1ef47224a078f82 0x32ee3dd8cba9bef 0x3432693c77f1a4d 0x31c0594d0d8d02) (w 0x1a861af86a08167 0x5926b6c78b1ad9 0x33f2711c3e500a6 0x391657a84930ba6)) (q (w 0x1c72726c18312bd 0x393e17487290e86 0x2392728c1830375 0x226c48f48e58e62) (w 0x30de3728c369ca7 0xe4433f824d178d 0x94c132800a978f 0x21a64348d349cab))) (q (q (w 0x13ba448c891077d 0x395e3968d358e4e 0x396611e822d1005 0x396e415883b0245) (w 0x1a7a5f5c54917d5 0x1f944894e5d8e4e 0x2e365128b8c9227 0x397e4ad895114c6)) (q (w 0x54249fc07f127d 0xeca0f6c1ed0076 0x2b144ad4e6184ae 0x11e42da8dc0958b) (w 0x2fda732c6e11cc7 0xbb44894bf78dd2 0x39a65158b0a9ccf 0x1da2735c9530fa1)))) (q (q (q (w 0x23f2736c76f0a0a 0x31c62d4e6f8936 0x332e06b8cca9ce3 0xe6a739c0d90ab5) (w 0x251c5764e759b6a 0x2bb621381830fce 0xeba06dc0db1269 0xfc5d14e77870a)) (q (w 0x39e639984ee9747 0x23de18d873111ed 0x373c19d83110e39 0x1f940e9844708b6) (w 0x2aec57786811226 0xe4403a806f09de 0xb9c0038aed084e 0x111e1b88b848623))) (q (q (w 0x23da489c72b1cf1 0x1c57688f79842 0x109c20181d30622 0x2a4273cc39105ce) (w 0x1fec4e94e7b9436 0x1a3273fcae91cfb 0xc6c18a871f0452 0x3a0e50c839c9d03)) (q (w 0x2f1a1aec35d069d 0x39fc73c4bc7851a 0xb9c188831b06c2 0x1c57688e5084e) (w 0x2bb606688008623 0x39e65128ab1180d 0x39fe3c087730779 0x277a742c09b00b5)))))) (q (q (q (q (q (w 0x221c0a64e8788f2 0xf0c3bb83ba910f 0xf0e5408b368777 0x261e4d386e3130d) (w 0x269e1be81110781 0x368a734ce691115 0x7a2744c6f704c2 0x2ac45494e8b81f6)) (q (w 0x11e455c87d09d1b 0x25643e84e8f8b6a 0x3a4e17b87349d23 0x37c608087ab1be1) (w 0x30d274ac5c714c1 0x9645d84c3586f2 0x3a5e14083ba9763 0xeba74cc27f0565))) (q (q (w 0xe7274dc38307ae 0x49c1e84e9d846e 0xe0c1eb83b09d3f 0x3a8e110829a9d43) (w 0x2a414c6711051 0x95c1358ea58a8a 0x36e06d839c9d4f 0x2dfa73ac23f1ce9)) (q (w 0x1eac52b4ea987c2 0x3aae40283c094af 0xaca5bac7a916e9 0x12942c14ead8066) (w 0x3ac608c8d3c9d5f 0x3ace06280d51015 0x28a275ac80b117d 0xbc24f4eb78832)))) (q (q (q (w 0x3aee23c8b589d73 0x2d641cd84731b01 0x186430884ee96b3 0x3af64f38d819306) (w 0x15d2091c8390245 0x19f47274ebf8926 0x3b063f289fd1336 0x3af2761c72f1335)) (q (w 0x2db43474ec589da 0x3b2604c805a9d8f 0x27aa765c1dd0299 0x27664ec89e31ad6) (w 0x230c5318a2516b1 0x151c72649eb9192 0x1ddc4f54b598c1e 0x24f24f5c0d90eea))) (q (q (w 0x11cc5604e4d8b8a 0x1f947274ac18182 0x2b042bb4e4f8cfa 0x2b063b987770ae6) (w 0x136a2f9c5f30f49 0x28c1674ecd892a 0x2cb47124ecf813a 0x15da596c6771baa)) (q (w 0x3aea768c573005a 0x1bb45964ebb94ba 0x3b4e011849e965b 0x315a1dacdd50769) (w 0x260a75dc5b71d76 0x2b744e94dd79bae 0x6f42f7818e9dab 0x12446f74ed78366))))) (q (q (q (q (w 0x28bc1cb449180a2 0x19dc3978af4945f 0x39362a08e4c9bdf 0x1c6c1134ed98c2a) (w 0x97433b8a408e37 0x36166c2858e9483 0x262276dc7df09dd 0x1efc4dd4edd8f7e)) (q (w 0x1b22770c9fd1dbf 0x86414d4ee38e92 0x27e46b589e69dcb 0x3b9e4ca89df1ad7) (w 0x27e44f38ebb13bd 0x2802774c7750eee 0xf343654eeb8f62 0x3bbe3fe89d29ddb))) (q (q (w 0x1bbc5da4ef193ea 0x278c2568bca9de7 0x1d2437787669deb 0x3be614b8a7a9def) (w 0x1d9c2518517098d 0x3bee3a486e91796 0x3a1277ec09f193d 0x3a165948bf90042)) (q (w 0x2a8400f80b50209 0x150431d8ed90af2 0x139426d8e850966 0x1e9c24985290dea) (w 0x3a164f185cf020b 0x17240828ef513c9 0x2f2c4f641059d0a 0xf3436449e5895e)))) (q (q (q (w 0x19dc37487491542 0x26ec4fe85410b86 0x4144f2863b13ce 0x27bc2e78cfe820b) (w 0x1ecc3d789e713fa 0x3af45604cff8f6a 0x2c9469487890fbe 0x1d243738041047e)) (q (w 0x277c4fc85410b86 0x33fc4f389fd13de 0x5041ca87af020a 0x1ed43d98ef11dd6) (w 0x1ed44f741058f6e 0x2ffc3a48eec9583 0x26ec4fe86ef095a 0x1ecc560863b0b92))) (q (q (w 0x33fe7758ef10f6e 0x3bea4ecc9e513b1 0x1e243f089eb1cae 0x1d243738041164a) (w 0x27f44ef86e90cee 0x1ecc3da854f13b2 0x153c7758cff1dce 0x3bda082cef1020a)) (q (w 0x4144e949d98a52 0x2c92082c9950f9e 0x14b45f147cf8e92 0x1ccc35349e586da) (w 0x19ec3d247338932 0x33fe50d868e93d7 0x414694c4411375 0x13ba082ceeb0f6e))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c4ed4e858932 0x1ecc4fe4ed98dce 0x3bb62e486669dcf 0x1a8a77ac5490f49) (w 0x132c2bd4ef79d0a 0x124427744cb8aee 0x30bc320867f0016 0x12b4379858f0d9a)) (q (w 0xa4c2a085c519da 0xa4c7018d0a8923 0x3bac2208ef0985f 0x27b277dc7b71376) (w 0x271a4f6c7b30f6a 0x1ff44e84407880e 0x101e20389d293a3 0x3bfe3d88a010896))) (q (q (w 0x3bfc780c7b71375 0x1d3c33e86d09dff 0x12b462686cc9e07 0x21a626c5c90de6) (w 0x14a46cd8a1d15fa 0x217642e8b249e0b 0x1ebc36487991e09 0x1b2a782c7490de6)) (q (w 0x12bc3788f078e92 0x38cc6b64f059e0a 0x170c3648ccd0cfa 0x34453c89829adb) (w 0x29e62a085c30182 0x7944c186150cc5 0x2234421814d03ba 0x277c2e08a790732)))) (q (q (q (w 0x1504550810f0eee 0x124477d863b0b86 0xa4c77d87af1e0a 0x1bc46b64491820a) (w 0x1ed44e682930f5e 0x170c2a08aa10e92 0x41424889cd0c76 0x1ed47758eff1df6)) (q (w 0x1b4458386c88923 0x273608287af0e92 0x3bec31d87890fed 0xa4c248878b139a) (w 0x1d243d781051dd6 0x1bc442e44919dd6 0x27362dc8cc690bb 0x18ec6268a731dd1))) (q (q (w 0x1ebc0828efb1582 0x124408282930e92 0x2172248ceff1dd6 0x1244780485d8e92) (w 0x37645ed44919dce 0xa4c5b886ed1baa 0x34e44c24a7987b2 0x3aea4c2c405081e)) (q (w 0x27ec4f087750eee 0x27c46f6898514f2 0x27fc21a89c90f6a 0x1ec40828491137a) (w 0x17404e8666930b 0x4dc5598a0d1c06 0x292c1ec82931296 0x29e66f686f106aa))))) (q (q (q (q (w 0x29e468c863509dd 0x1bc46d083551496 0x26144f485c30a82 0x27fc4f882931bda) (w 0x1ec40a087af137a 0x1ed42488efb020a 0x4163db84911a52 0x5ac04f802b058d)) (q (w 0x5921aac04d1bba 0xf446178d69013e 0x124602683dd0526 0x5ba4c2c055010d) (w 0x25247424a4b808e 0x2c1e14b86cc94f3 0x1d9c626c0a30ed1 0x14a41038666998f))) (q (q (w 0x18ec2c884b117ae 0x283268cc12f0b96 0x183c2774d299636 0x35b602980869a73) (w 0x37b60b4816f025a 0x3632701c1db08a9 0x8c7024d8d8de2 0x132275dc5791c67)) (q (w 0x7cc0434ee78a2e 0x9a44934ee9840a 0xdb43b84efb8936 0x3c162968bf89dff) (w 0xf4258ac49b1629 0xf7414984911a16 0x3c260298bda8923 0x25f2785c72b124d)))) (q (q (q (w 0x1e9c58a4f0d820a 0x2a843cd87ce962b 0x3bac560863b025e 0x1edc7868ef11376) (w 0x3bc42e5897c9e1b 0x2b060828f0d1582 0x342a778c02d0d45 0x3c3609785c71bba)) (q (w 0x10b64cd842d1305 0x3baa787c0f10015 0x1edc4dd8ac10882 0x171c6a9800a9583) (w 0x2c0c0214d53825e 0x55c2ca4eeb898a 0x2b044e84157858e 0x26e44ff84410f66))) (q (q (w 0x274656087b30f6e 0x27b43db8d191371 0x27cc4ff810512f6 0x41656087b313a2) (w 0x25ee07781030015 0x2c1a4dcc0091df1 0x97c70249d18cfe 0x1c0a4f9c7ab0762)) (q (w 0x10541ce4703998a 0x2b060728f0e93ff 0x594583c02100bd 0x26a2662c081039a) (w 0x301c5b04d19880e 0x2d8623c8ab1144a 0x26a2603c2771b71 0x1f2c6f04add95ba)))))) (q (q (q (q (q (w 0x3be61a28db89bc3 0x36e72c80db072d 0x27de3fe87fb13ed 0x27dc4e787f913a9) (w 0x181406f8be8939f 0x27de66283b093ab 0x2a313c6271609 0x6ca5f4c0e701ee)) (q (w 0x47a72cced703a6 0x28945c5411f9076 0x308418e483b942e 0x1eac5bf4b8b8e5e) (w 0xa7614e8d1296ff 0x344e13582570015 0xa1a76bc0c10761 0xb1a787c80110be))) (q (q (w 0x161a788c24d06ba 0x1d02789c53d0152 0x2c344e34f15926e 0x3c666e88ae69e2f) (w 0x38da78dcba7138d 0x8fc5864e378f4e 0x121e27c84869e3b 0x2e82722c6f51c89)) (q (w 0x3c7e0b581690132 0x3a72790c7cd025e 0x1bd426d4f238826 0xddc6d74f258926) (w 0x108c4cd40db81b6 0x15362fb854c9b5f 0x160a793c52d09c5 0x1de45174f298a66)))) (q (q (q (w 0x1bec7934a2f8efa 0x3cae0608a949e4f 0x16424986f909c1 0x1bb46ea8ad089c3) (w 0x3cb607c800a95a3 0x3cbe073812702d5 0x1314462c8c512ad 0x3cce122839c9e63)) (q (w 0x15e279acdf713f5 0x3be279bce05005e 0x11e45484ef98502 0x2d5c23c8e7a9e73) (w 0x3cee242868e9cf7 0x266c79ec409138d 0x3d06114868e9e7f 0x1b34363821919e9))) (q (q (w 0x116e0e6845a99eb 0x127a75aceb50951 0x3a142bd4f438052 0x3d1e06f8a289e8b) (w 0x1a3a710c7971c41 0x285c5588b8f0aaa 0x1b645fe866d1126 0x48641b81208aab)) (q (w 0x3cea41bc2650765 0x94c56f4f3b8482 0x3d261408c3495bf 0x2eca7a5c2811865) (w 0x38ec2774f4d8a72 0x28da7a7c39302fe 0x4b42c84a378726 0x322607b8c889ea3))))) (q (q (q (q (w 0x316a7a9c1d30315 0x3d4c2014c5b819a 0x2f361148bcc9ea7 0x38b27aac0e91e59) (w 0x23b43c24e2d84ba 0x3d5e0708d248f0b 0x15827a6c0cd1e99 0x3842428f5714ba)) (q (w 0x2e0636a8b809eaf 0x27ca68dcd1b1aad 0x38224f9c3b104c2 0x202c29f4e098f56) (w 0x3d6637087008a7f 0x3d6e1c480e70761 0x2cf2254c8bb0951 0xfc40243c38786))) (q (q (w 0x3d7e07c8a8e9ebb 0x15e27b0c2291759 0x124c5cd8f639d4e 0x124c7b18b289737) (w 0x3dc13583aa9ec7 0x1f9c3f28f449ecb 0xddc7a64f458f36 0x3d9e40f80449e9b)) (q (w 0x2e327b4c29314e5 0x24043054b8d942e 0xd40a9460b9006 0x106e453841a9203) (w 0x2d82453cbd90ab1 0xf541d74bd98dca 0x325c5c94f6b8706 0x10437382b4992f)))) (q (q (q (w 0x152409a85929edb 0x1cbe39787709edf 0x24025c5c2691715 0x1e84521490181ae) (w 0x99c1d64f7196ea 0x94c0054f738846 0xeb41d78c510056 0xa424e4f75885e)) (q (w 0x26ec1ea89949eef 0x330e66189829ef3 0x232a7bdc01b0ac1 0x7ac41348cb84ae) (w 0x3dfe6d789c69efb 0x3e0629a85a10ab5 0x3e0e33686d918ed 0x3aba6b7c6d71add))) (q (q (w 0x15627c2c5350b3e 0x2a7c3c60908fe 0x390e3c5867f1c86 0x1a3a7c4c05302dd) (w 0x5b27c5ca9305fa 0x3e2c1f94f8d825a 0x11e4336889f1562 0x2c6c6f280869f17)) (q (w 0xa3c1644de58df6 0x379637d8b1b1bca 0x91c01b801d18f1 0x1f94277401d80ce) (w 0x1041594c799e9e 0x84e10982889e9f 0xa264c180eb1985 0x277a658c1e11961))))))) (q (q (q (q (q (q (w 0x9945d64cc39862 0x8ec7638b369f1f 0x315a763c66d068a 0x7847be4f9186e2) (w 0x1a0e38786829efb 0x167c5148a5d16c5 0x2d063e68b4096c7 0x1f5c64bc77b192d)) (q (w 0x43c5e747d78faa 0x794069814c9f27 0x3e5e68283be9f2b 0xe627ccc137010d) (w 0x3e6e066837786ee 0x3a8a2afc77f0abd 0x14347a143338666 0x2ec62148bb09d47))) (q (q (w 0x2742762c54f1d89 0x1f0c78149d18f96 0x346622f8d189e07 0x3dba465c7a91195) (w 0x41447d4f438f9a 0x388e1028e2291f7 0x29026f7c6e91bdd 0x1e9c2b24a418dd2)) (q (w 0x343e2e28d0e8acb 0x2b7a63cc42718f1 0xf5c79744238846 0x2d7e3de8b5e95bf) (w 0x3542793c0571e4d 0x1ef47c24d518ba6 0x3dbe3d48f729e5f 0x318a69ec1051a79)))) (q (q (q (w 0x1ef46b74c63820a 0x3ac63e08eb09adf 0x26e242ec7c510b9 0x1b647a549b9871a) (w 0x2cce0828b329e97 0x29fa4b2c10512c9 0x98c70f4a7f820a 0x124637684909c3f)) (q (w 0x33126a9c5411aa5 0x1e9c7b14cc583ae 0x366636c8d989ec7 0x27da4f9c7ab13e5) (w 0x11f400e49f783ae 0x21f63e0887c803b 0x3dba7b9c6d71f15 0x1f2c4dc4f6f870a))) (q (q (w 0x16762ce89d49373 0x12424eac7bf1e95 0x1ecc6cc44918f96 0x3a3e3708e8e9b33) (w 0x390a5b0c5af16c1 0x3845764e4387c6 0x76067801c95db 0x3d2e06f84151451)) (q (w 0x1372240c4810ac1 0x3bc461c4f85930a 0x15327c5c3b31de3 0x13ec0d2454d817a) (w 0x172425844fb8ac2 0x22464488f949f3b 0x2ffa7cfc2591759 0x1f2c6fe4bff8b92))))) (q (q (q (q (w 0x2b472d4dfd87aa 0x4bc4be40ad838a 0x1b544ed41c593de 0x9ac1d84fa18db6) (w 0x1347024fa381ee 0x184463c4fa580b2 0xce414f46198c32 0xbb61768d0d0e3a)) (q (w 0x2ff2525c0f91495 0x3ea60868fa792c2 0x2d8a01cc0391eb9 0xc08f4f5d81be) (w 0xbe017800a823f 0x1ba448b869d13a2 0x3e42ba49d18cee 0x2c6c5714fab8936))) (q (q (w 0x3d7c6804fad8df6 0x124c37c8f5f9592 0x397633c8e5c9f5f 0x2a7d8c47d0989) (w 0x35227d9ced101da 0x35dc5c24fb59da2 0x3ede75185749aef 0x1dc272ace551335)) (q (w 0x20f40a64fb98e62 0x3ef607f81bc9f77 0x25927d9cfb30aed 0x9d46bb4fbf81a2) (w 0x1e926bbc1191466 0x1cb434e4fc18fce 0x206446d851e9f87 0x3f1643982de9033)))) (q (q (q (w 0x21a61a28869186d 0x5427e3c3791709 0x10244344fc9822e 0x21a638984028813) (w 0x3ed2204c0410811 0x25ea7e5c79f0cfe 0x9843518d010cf6 0x3f3624987a70df2)) (q (w 0x2e427e7c25907d5 0xef41df82850506 0x353e6a7894e9fa3 0xec27e9c05915a5) (w 0x1e0467f4f419e82 0x3f5637d876e99ff 0x13ba4ffc0df13fd 0x10544d44fd79d82))) (q (q (w 0xf8c37d8fd29fb3 0x3f6e121839c9fa7 0xc444cb4fdd81c2 0x3f7e2da89de932f) (w 0x156a6a5cd4b0d3d 0x3dda0cac1950326 0xa247b84f778a1a 0x3dc679f8405109a)) (q (w 0x386670c807518f1 0x6dc03a806f1e31 0x1f9471d4f198376 0x21a63f288689c77) (w 0x2bfa7f0c0570149 0x1a3a7f1c37f05b2 0x35c2404cd199a2 0x3f963d48c388903)))))) (q (q (q (q (q (w 0x20da7f3c26b0765 0x2c6c7f0483781fa 0x284430b8a3a9fc3 0x3fae610876c9fd3) (w 0x3fb6442827511c5 0x129a7f7c119110d 0x1ae635c86b30976 0x3ee2153c2a70d65)) (q (w 0x271a293c52706ca 0x31bc4a84fb98fc6 0x3fc635189f898df 0x3fce4c1861713e9) (w 0x3fd6115827b18bd 0x27e27fbc5370ab5 0x395c4ca8ff98dc6 0x1d2461989fc9ff7))) (q (q (w 0xa241d84c338e6e 0x26547bc8b4304c2 0xfe27fec383076e 0x1f742f1885b042a) (w 0x35cc487837f0c62 0x2894413880d11fe 0x1b8466189fc842b 0x27e21fcc6d30daa)) (q (w 0x178e36986e31ee2 0x23fe1d98fcf075d 0x243e06986051529 0x2b2661cdb51665) (w 0x3e540d081a50116 0x34c0f2881b10a6 0x1f4450d8e628117 0x22c0a940ad8dc2)))) (q (q (q (w 0x2eca045c0d31036 0x1d142774f7186e6 0x28ec3078fe91f9f 0x185c6514fff9422) (w 0x1fdc3a284ef1947 0x2bbc31d8ffea003 0x2bac4c189ef164a 0x143c3324fff889a)) (q (w 0x3ee47ff89c6a007 0x38362a38e0c9fff 0x328c292809f0ed9 0x328c70684eea00b) (w 0x1d1422a8a1103a6 0x18ec3e287f70676 0x3dcc42e89fc9c1b 0x1f442048951132a))) (q (q (w 0xcdc369899b13f2 0x1dbc398872d13be 0x308c0ee8a11013e 0x185c6518525200a) (w 0x1f843ef87ef09de 0x2bac31d8e0d0fa6 0x27bc2dc87b706f2 0xfb422f89831376)) (q (w 0x17643314fff9ffe 0x1bec50e5007993e 0x28747fd8766a013 0x9d44a787d10da6) (w 0x189431b87f50b0a 0x1b747954ffb8a5e 0x26541f589fd075e 0x40043a290090f86))))) (q (q (q (q (w 0x17f430784ef0bb2 0x3fec51d8ca30cce 0x11345778a110a5e 0x14d42a78ae9070a) (w 0x3cae2bf89b51306 0x19ac3558bb513f9 0x4002355c6d30946 0x1b5430789fd0f86)) (q (w 0x98403c89f9037a 0xebc1f5825904be 0x3fc2805cca30766 0x27f401480270daa) (w 0xe245da800b1cb2 0x1b4c80587a1070e 0x32bc3b74a239446 0x27c0a8833b0976))) (q (q (w 0x30451181dd1422 0x1f4c3ed87dd192e 0x128c36986ab10fa 0x23544a78bcf0fa2) (w 0x22645198a251086 0x33bc5c286251126 0x1ff479589c706f2 0x26ec4da811915d6)) (q (w 0x15fc29a85a31306 0x1fec22f81411ffe 0x2ed63ef90009447 0x13a430b8071189d) (w 0x314470383ac80e3 0x13ba627cf79132a 0x3fa451d860f176a 0x18ec2288bd71422)))) (q (q (q (w 0x327a5dacaeb0f8e 0x13bc030860f0c6e 0x20dc0378bf1014a 0xa8c19e83451336) (w 0x2c7472b48378a5e 0x27f44fc89d90e92 0x1b9c36e86e313be 0x341c13f89fc963b)) (q (w 0x2a8c1e3801b1e06 0x31d41598ca9056a 0x13bc0a381430946 0x189431b8ffb0b06) (w 0x2f5c04485350f8e 0x256c437894f04ea 0x16e43e88951144a 0x183c51d401b8f6a))) (q (q (w 0x6c2314c51a002 0x1f444ad8c511162 0x1ed42dc87c7163a 0x28445eb8bb513de) (w 0x20dc00dca1308a2 0x112c5eb8a1100e2 0x313c0a0845308a2 0x260c5758383076e)) (q (w 0x3dcc4a848379446 0xfe442e87d113fa 0x28444fc89df066e 0x185c6518e571846) (w 0x1f7c3f784ef200a 0x18ec3cc87d30fc2 0x271c1bc87b71c1a 0x2bf422a43f99376)))))))) (q (q (q (q (q (q (q (w 0x8544ef81bf0a52 0x5441a483410976 0x227c3fe87fb146a 0x1f4436988431126) (w 0x1edc2c38a33129e 0x226446a81190a6a 0x27bc1bc8cef170a 0x26ec4e38aeb07f2)) (q (w 0x288e22f89830b72 0xb54423817907e1 0x7ac3188215120a 0x325c0638a2303c2) (w 0x1aac43e87db0fba 0x23544a785870fa2 0x2264519889f144a 0x4645c28cef1126))) (q (q (w 0x117c1fc89ef0a6a 0x1edc2dc89830ff6 0x271c3fe8aeb06f2 0x10244ef42159376) (w 0x395c61181dd13f2 0x13bc80286171946 0x18ec3f087df0fde 0xfe64e3845f1c1a)) (q (w 0x1b4c36e86cf13f9 0x253c2c387d10946 0x2e1444c8a3311aa 0xfe44f785350232) (w 0xde45758215132a 0x16e43db89c71336 0x260c4dd8425085e 0x1cb437a8766842b)))) (q (q (q (w 0x1aae04e876e87f3 0x328c628860f1db5 0x2bac508863b1476 0x11444f78bd70f8e) (w 0x1b5465a8a1c8d9f 0x35cc64547ef8da6 0x40242ec8666908f 0xa1c08b8c331ff6)) (q (w 0x504423885f104e 0x22429a857f0a9e 0x28944a789210a5e 0x26543f787d112a2) (w 0x283a42fc7b50b72 0x1f4c3468c510e3e 0x2ac42978ce10ce2 0xb0e16180a48d1b))) (q (q (w 0xc1438f80631406 0x217c1a082d5060e 0x256c4a8887b0d1a 0x2c6c29787ef0fa2) (w 0x2bac508845317ae 0x27e43da853508a2 0x381c05382291ffa 0x15fc5a182890762)) (q (w 0x271c217899b0d9e 0x5044c185b9084a 0xe0c1db8f790f8e 0xc1641b8215132a) (w 0x21bc23181470569 0x27e44ad823b1162 0x176458e83f90fa2 0x29943f887f51ff6))))) (q (q (q (q (w 0x284429786171946 0x5042288bd70036 0xd142dc87c70a9e 0x2ed44f787b50a6a) (w 0x10bc4cd830515d6 0x6e41b82151306 0x1d345778a1118a1 0x18c210ac7e30fee)) (q (w 0x2240224305838e 0xf401b8fd0860f 0x2d647e78b24806f 0x3cba346c63b0fc6) (w 0x18ec77646cf8c4a 0x2bf450847ef8a52 0x2d5c4ef85290fde 0x277a41bc85d13fa))) (q (q (w 0x1b9c58e89fd15e6 0x1b4c41b899517fa 0x2afc13b85b90fa2 0x28cc4a887c50c76) (w 0x43c4428a1713de 0x26ec69e8f911d62 0x271a41bc9a9020a 0x3da242ec3730896)) (q (w 0x1b844fe89f90e92 0x137a42fc7c716ae 0x21c251887d80ae 0x1994312863f0b06) (w 0x2a8c7c084730bfa 0x28443f789ef0a6a 0x217c4ef852915fa 0x217e2dc87d10da6)))) (q (q (q (w 0x27e43f08e5713b1 0x1b8c58e89df13fa 0x217c4ca86e70dba 0x9d447689510fa2) (w 0x315c442888d142e 0x1f1c06c810510ba 0x20de4d488370b72 0x2e5435987091049)) (q (w 0x260c41b8aea904b 0x73422a401b8036 0x20de3e08d7688ab 0x27661b883731359) (w 0x283e3ed87dd192d 0x1a4c6f980070d05 0xde01b81528d07 0x39b43b3809f2005))) (q (q (w 0x1a4e29287490de2 0xda511cf9d0b25 0x253c4ad8a331036 0xde3db85b916ae) (w 0x1bec550854717c5 0xdc4ef8c250b92 0x34c0f28891021e 0x28d63db863b0b72)) (q (w 0x206c35983b91f29 0x253c4ad8af39242 0x1edc2dc8b570db6 0x1a0c65e4b598f02) (w 0x15c3b88be309ca 0x277c61285c90df6 0x2c6c51a836f16b2 0x2c9439b844f0a9e)))))) (q (q (q (q (q (w 0x2bbc29787cf13fa 0x24845044b598fc6 0x1f44504c94f1466 0x2d644ca8b1d176b) (w 0x16e400d87b713fa 0x2c9439b87cf0f8a 0x277a611c9bb0fc6 0x115401b87ef8fde)) (q (w 0x2c943e7874d13fa 0x3a4201bc9c706f2 0x265467886e71086 0x17244ef84b10d26) (w 0x1f842cc859309de 0x224408780370f36 0x117c3db89c706f2 0x334c2dc80d303ca))) (q (q (w 0x26ec01bc7c50c76 0x27f2611c01b1846 0x9dc36986af1e0e 0x25641dd84a30fa2) (w 0x20f44218a33106e 0x27bc4dd81191f2a 0x308c357c9b50b72 0x48c16e483d8036)) (q (w 0x28942ad8e710a6e 0x21041f98ce91f2a 0x22b4457889d109e 0x3c03541239156) (w 0x118c0a981a50682 0x22c440d88530116 0x1e0c1bf855b11de 0x12c470d8188801f)))) (q (q (q (w 0x1f3c31d8c250bf6 0xc841f9406b8a8e 0x16620c4c89d0116 0x14cc2cc42dd9446) (w 0x28947ca855d021e 0x256c4a884731036 0x12c404a8b570a2a 0x34c6128a3b13be)) (q (w 0x14bc4fe863b0b72 0x253c0c4895a9157 0x280c36987d10313 0x288e2dc81e5067a) (w 0x794511812308c5 0x48e04485b901a6 0x16e406981e5001d 0x54c19186b8801f))) (q (q (w 0x22c440d808b08c6 0x239c47788bd1242 0x1f6c3ee8b93119a 0x17f400781230ef2) (w 0x16e406981e51156 0x27f43d980890afe 0x246c056400f89e2 0x19b436a84790d16)) (q (w 0x1cb461289f913be 0x34c007871f0a1e 0x3e4fe87b30b72 0x22b44278a2509f5) (w 0x7940918a2308c6 0x280a091c5b901a6 0x118c6d8833d0da6 0x23bc49088b10116))))) (q (q (q (q (w 0x1e0c2ad808b91ce 0x16e406981e50f02 0x22c5c944f18f66 0x79427881230ef2) (w 0x22e3d985b901a6 0x26542e480571a41 0x1f445ab86dd13be 0x7940c441238f66)) (q (w 0x32f41e58aa08313 0x48c4ef86830b92 0x27f431d854f16ae 0x2e4c0c441238a8e) (w 0x2894231855b0f06 0x48c4ad89511162 0x1ac2fe808b0eae 0x27f44e3800f09de))) (q (q (w 0x334c229844b0e6e 0x18ec59287cf17ae 0x34c0f281910afe 0x6c2dc87c7076e) (w 0x22bc58e8e6a801f 0xcf458d8463132a 0x2e54153899480d7 0x176408980150df6)) (q (w 0x118c7ca81531546 0x22c440d8a250cbe 0x17f430086091242 0x2a544a7895b12a2) (w 0x1b4c39b87f50fa2 0x153c0a08a030eda 0x1ed42dc80d303ca 0x21f2091c52f13de)))) (q (q (q (w 0x2e5c4ca89df0df6 0x266c33686d51b32 0x1cb4285873113f2 0x34dc4cd41898e3e) (w 0x13bc47281170dfe 0x2243da86371ff6 0x265450f89f8854f 0x26a436e86d51ef2)) (q (w 0x298c4a88b090fa2 0x11cc55288ef144a 0x1d5c04c85d909be 0x5043fb90070cbe) (w 0x27bc3da85b90a9e 0x39ac45744df8a5e 0xa9c3b784630da6 0x180430484df0fea))) (q (q (w 0x48c0c485350bfa 0x7943da808100d6 0x34c2dc89ef0a5e 0x137c32c80a48313) (w 0x1fd402b8f2700c6 0x1dbc4ca89df034a 0x1b4c36e86db10a6 0x6247c08a9511de)) (q (w 0x12cc22589c70246 0x14bc1db80d313fa 0x1ed45eb808100d6 0x1f1c2dc800f13de) (w 0x18e00d81e5107a 0x27e43708a9b1b55 0x18c7828bf713be 0x2f5c040852f00d6))))))) (q (q (q (q (q (q (w 0x79400789ef0f6a 0x16e441e87c701a6 0x17f4455400f8036 0x18e4fe857f0116) (w 0x277c3e88a1b1525 0x143c4fc8c250daa 0x2f5c031871f1cae 0x1f1c1db89fd0f66)) (q (w 0x1f7c2778fb90b72 0x2ffc4ef40638fc2 0x21047ca8cf1021e 0x266c1a28463115e) (w 0x1a4c4ca8bd717f6 0x79431d80630e92 0x1f843ef84ef0b72 0x36c408b882680c7))) (q (q (w 0x3e540a98847011a 0x28946708cdf08c6 0x254449088b11036 0x1b543e8894f12b6) (w 0x16e406981e50cda 0x197a045c7b50a6a 0x2a542fe82750d9e 0x17645ab86db129e)) (q (w 0x22c4fc862313be 0x1494069854f0282 0x3bf4782408b93de 0x3e0467885fd13be) (w 0x22b44578a251082 0x1a4c4ca834508c6 0x2f5c5fd899b0fe2 0x27bc04589fd0e92)))) (q (q (q (w 0x1f7c7dc84ef00c6 0x3c3cc87d30fc2 0x6c41e80d303ca 0x14b45a8400f95d6) (w 0x1a347f48aee8037 0x2c943a689831c1a 0x28d2031c45f0c76 0xdac4a7895b15e6)) (q (w 0x1b5457787d10a5e 0x27f42dc80370cda 0x1cdc4dd8ee113f2 0x1e243e78b2500c6) (w 0xde575800f0f52 0x2754031ca710fa1 0x27e44fe85b9163a 0x1cdc4dd8ee1132a))) (q (q (w 0x1e243c387cf164a 0x2bac01b800f0f52 0x22e242868a806f 0x8047f48d390cc9) (w 0x16640878f951306 0x248440d86b10946 0x1b543e8894f12b6 0x1d3429787b30cda)) (q (w 0x2f5c66989fd0e6e 0x16e431d87cf164a 0x1e343c4878715d6 0x3c3d489f9006e) (w 0x1e343c382dc806f 0x2d5c0ee87ee8247 0x285c4218951029a 0x27f44e38b09111a))))) (q (q (q (q (w 0x26ec22580d90b72 0x1e243e78123021e 0x26a406c89650c76 0x18ec3e78123021e) (w 0x2bac01b800f0f12 0xacc13f8d06806f 0xaa47b342a79952 0x1f4400a8801097e)) (q (w 0x253c0a783bb154a 0xdec40d889b144a 0x23cc13a81eb06fa 0x16146388cef11f2) (w 0xb7608c85350b72 0x3b2a1bdccab1351 0x17f44ad90071036 0x27f436a8a950fa2))) (q (q (w 0xb7431287f70e92 0x4642dc854f0282 0x2bbc183815089bf 0xa1440f89c71efa) (w 0x3a5c7cb8d7506f2 0x9d440d8b850776 0x1f444a7895b1466 0xc1e08c85b90daa)) (q (w 0x33bc5778379138d 0x1d243fb86251ff6 0x137c06b830713fa 0x26d42dc89bb0232) (w 0x28744c343078a6a 0x1e1c18344df8da6 0xc1e1bd89ef0f12 0x27ba278c037001e)))) (q (q (q (w 0x3ac44dd44fb806e 0x13c657584f109f6 0xa9a341c37b001d 0x36c44ca8463028e) (w 0x3fec3fa8d072012 0x283c5088ce1200e 0x2f5c04481891306 0x153c0a089c713be)) (q (w 0x1ff41db87890f0e 0x22c449086a90966 0x114401b895b10de 0x14d4336894f0896) (w 0x3e042fe8dab09e2 0x25445128aa5090a 0x3c2dc86d50fa2 0x1a4e27d86830f6a))) (q (q (w 0x11fc35982111521 0x1f6c3ee88510e82 0x20344138ce11282 0x1ed429a81171a0e) (w 0x1ae6558866d0daa 0x334c8038fe91a71 0x36c423146cf9422 0x1b3c7fd81430d72)) (q (w 0x271c4c18bd70112 0x1e1c3fd854f0282 0x256c458892112a2 0x253c2258451006e) (w 0x16e436a866d0fa2 0x13c400787b50a6a 0x13ec34980d701a6 0x3bcc4ef46938d06)))))) (q (q (q (q (q (w 0x28946ac8dab0946 0x1f444a7895104ea 0x43c6fe8995163a 0x1e3c3c58bd71ff6) (w 0x1fdc31287b50a6a 0x1ae63c387890e92 0x36ac2518ef31341 0x254413a8a251ab2)) (q (w 0x2f5c26f87d1129e 0x1a143da878b0d72 0x1e243a487f70c4a 0x10244cd44df8f0e) (w 0x1db458788e513be 0x50c6fe806b132a 0x2f5c2978ffb021e 0x366c3da878f138e))) (q (q (w 0x112c22887f70c6e 0x1ae3c387890e92 0x26a20a1c2751b3d 0x1a4c4fe84df00d6) (w 0x14d427885b9001e 0x1ae575868309f6 0x1994331852b0bb1 0x1f4458e89948813)) (q (w 0x9d4476895110be 0x22144468a171306 0x271c5848f710312 0x1e243c38bd70896) (w 0x13c41db85b9001e 0x14d403580d9020a 0xdc35484b309f6 0x1d9c31b8e56806f)))) (q (q (q (w 0x1ba43a4852f0fee 0x1e1c3d689fd17ae 0x3c2a780370f12 0x27d4035839509e2) (w 0x1fec500400f8ffa 0x2542007c00f006f 0x1b8423c87d11602 0x164a035c1050b72)) (q (w 0x4f20c4c5470c82 0x137e0bf80bf089e 0x113431d8fe90d19 0x46453f44f195de) (w 0x1a0e31d821489f7 0x11345088a6515dd 0x15362a687a48d1b 0x1db2349c70f10d2))) (q (q (w 0x18fc32886931636 0x183c2778cd30e8a 0x4022349c4050c2e 0x176457782150fea) (w 0x50434186930d1a 0x8561c2800f0a9e 0x11345778a110811 0xb7431284098f8a)) (q (w 0x1ebc2a781410182 0x2bba341c7c513de 0x5fc0dd81b7012a 0x101434183b31c0e) (w 0x3c3e389bb070a 0xa2473384ee8d07 0x1a360c88405034e 0x1a341d984df1c0d))))) (q (q (q (q (w 0x1f1c34186170c1e 0x50410a87950f8a 0x8561c2800f080a 0x86c10f854d0805) (w 0x13c422583eb075a 0x50407e80eb0016 0xe14202854f08be 0x112c1f540fd801e)) (q (w 0xe14202845f075e 0x3f6007814101fa 0x86c20181a70811 0x30416e82890c4a) (w 0xfac4dd83af075a 0x1ebc3e287c713de 0x153c22f814101fa 0xe140c8800f080a))) (q (q (w 0x2540db40fd842a 0x3f457541a78376 0x13c418340fd9352 0x3f6575844b01fa) (w 0x118427884fb13dd 0x3c06c85b91376 0x3f6575844b01fa 0xa8210ac9130d49)) (q (w 0x1e841c38ef3066e 0x1b4c1d989df0596 0x30401984a30976 0x5340a88bcf0fa2) (w 0x28cc42188d5129e 0x27bc08c8b851132 0x1184706835f060e 0x1edc2dc840504b2)))) (q (q (q (w 0x3cfc4e389bb06f2 0x3c68c845f080e 0x28e45c242dd81fa 0x27bc204c7d1060f) (w 0xb744ca8e0d0bc6 0xde43db81910b72 0x346422f89c71376 0xb7657580fd001e)) (q (w 0x180c2ff855719a1 0x13bc31b8a4888c3 0xd94297807117e2 0x2bac5eb80810402) (w 0x3f468c8f3f05ba 0x2d62038c00f080a 0x27bc31d87cf0246 0x1c44c1810f0232))) (q (q (w 0x277c5ab89fc81fb 0x17f43578c250f9e 0x1e0c51289590ab6 0x3e54448883f1086) (w 0x260c06985b901fa 0x2bac03889bb0f6e 0x27bc59289f481fb 0x311408c8c6d1866)) (q (w 0x332c6508f951a9a 0x28cc490881b144a 0x1f444a7895b12a2 0x26547b789f90dc6) (w 0x26ec3db80fd07d6 0x34c4d485b90282 0x375c4c184171336 0x112c038800f08be)))))))))) (q (q (q (q (q (q (w 0x271c205898281fb 0x1c6007807101fa 0x5041f58259169d 0x260c7ba840508be) (w 0xc6a07ec00f0816 0x48e03a8a3d066a 0x1cc409184531841 0x1f843ef84ef0fc6)) (q (w 0x13bc205898301fa 0x1f7c68c8f3f138e 0x1e743c487e30fc2 0xdc007840500e2) (w 0x1c67f78a28801f 0x92a07ec2451bd5 0x9146c741238422 0xc6e12882c885bb))) (q (q (w 0x3f0a25dc50317c5 0xd3c16444df9d0a 0x344514434f9bb2 0x9742498c1089e3) (w 0x221c514454d8df6 0x178e3088e508aaf 0x279a2ffc72d0ee1 0x24fc3a04603801e)) (q (w 0x1ecc0318b5e8c23 0x8fc15a46178b52 0x129436d86b48d07 0x3ba44e7468d8f6a) (w 0x1bdc1684693840e 0x344c59446af84c2 0xe0c1ea8e408d73 0x1d265b686908d9f)))) (q (q (q (w 0x2d823ccce3f02d5 0x3340708ab108c2 0x1b843e8881112a2 0x16be08284790b5e) (w 0x14012813f1c45 0x1f3e5e987d0804b 0x3c42397c6f70e5d 0x170459947d38516)) (q (w 0x2eb23f7c6e10fc7 0x1f423f8c7ab01de 0x13b439a483d8b52 0x21bc59b473589d2) (w 0x213e3e18ee29083 0x1f4242fc5c1181d 0x34c2d3487d8b7e 0x221e0208b828b4f))) (q (q (w 0x22461c183d515e1 0xdcc122840d072d 0x22b6296876e9157 0x221a479c38715a9) (w 0x1b7c7a74887846e 0x24fe06b8c409237 0x2f6463380c708c1 0x1b946658ab1144a)) (q (w 0xde466b8eaa88c3 0x261e37187d08dcb 0x1edc3718a47171d 0x283e5198b849407) (w 0x3662243c4870d1d 0x104c7994a118b5a 0x4143da89a49437 0x287608c8fbe934b))))) (q (q (q (q (w 0x3ebc37c8b271ba5 0x123624684ee943f 0x5560aa80b51a45 0x288e1c480ef13e5) (w 0x6ec78c8073128d 0x134c2bc4a358306 0x28f610284709477 0x311a524cddd1bbd)) (q (w 0xfd457f817302ea 0x81455d4a658fb2 0x4a42ca4a7188e2 0x1f6452c4a7f8a92) (w 0x111a56ac10506e6 0x239e47384479466 0x1286014850d0941 0x273a0eac5f503a9))) (q (q (w 0x151c2c78b210c82 0x16437982cc8a1b 0x31606283768de7 0x1da21bbc7a71e89) (w 0x25424e7c6ef0e86 0x129441b4aeb9cf2 0x160c0898eb495e3 0x1e7c10a45838b0a)) (q (w 0x244c65642158f4e 0x2bce61e8c3e9227 0x3ef2580c0330991 0x49c14e4b0980e6) (w 0x15ac10a429d8012 0x39c5f242158a86 0x2c766de8470961f 0x30ea590c38516ed)))) (q (q (q (w 0x1e847784b258646 0x5325a7c3ab075a 0x32420efc11503be 0x5d405948d991b2) (w 0x2d86371887c96b3 0x282a5b6c6f515e9 0x174c7af4a0b8a6a 0x3547ed4b838926)) (q (w 0x15042e38576972f 0xc6e145831a97b3 0x6a5f2c04d1be9 0x20c37d876f1bd2) (w 0x9143f7401b8a5a 0x36d43f74bf186e6 0xdb455d4bf78dc2 0x303e21a83e897ff))) (q (q (w 0x11c2611cbff08e1 0x17345ea436186c2 0x1641f282d097ab 0x13862e984e0984b) (w 0x309a619c43d1dd1 0xa046814c3b8b6a 0x310605b81d4987f 0x3c2a623c0d51a49)) (q (w 0xac2627c2670cf2 0x1047b68b35164a 0x30ae0208c2a964b 0x2366dc808d0561) (w 0x372a628c40f1e8d 0x1dc2633c2370dba 0x1d9a636c3690dee 0x29644a74c718e4e)))))) (q (q (q (w 0xdc420a8bf29917 0x293c1228e6897e7 0x8a46e54c9786e2 0x1ba637489fc993f) (w 0x12c2506ca0d13f9 0x1aa43aa44b18d52 0x12ce35484b28eab 0x27f233bc67713f9)) (q (w 0x1b044fe467d8cfa 0x1b1e36389fc8d83 0x27f2366c6cd13f9 0x1b2c4fe46c98d92) (w 0x1b4636889fc8d97 0xa7a150c6a90541 0x1aa4526429f8d52 0x1bbe37789fc949b))) (w 0x27f2375c6eb13f9 0x7cb8f96 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220454363217924),(7,5704785945),(9,10920940892388331929605),(13,9371981927871478571153),(14,257522057164194992526507319301),(18,4340913555048982131126227610738821),(23,108312969625746),(27,2080833),(28,22064925534484117701410825),(49,197370256883800),(53,3726625148993857298457),(56,217903743264660562530653118484),(63,222654191878160),(69,107598382910851810973097989),(70,732896170405942860942269513745),(73,1062181872851422762905601449992),(79,1450145),(86,841834894010688850359902347284),(89,15237393441090730926099),(92,117659959255191),(98,1387141674135920659),(109,14648101936199520034845),(126,107598382906348209667743789),(130,974901),(132,954862087519273109),(134,11363649245956488470569),(143,16321753078515690612342788),(144,14462634679850527547410),(145,30224768984009643862933508),(146,66195256380948201331654803),(157,609131183648982553635815882901),(161,124828933210828237672472661),(165,148568824826174063128862687240),(170,100066363891861),(171,2743285699111548520257579277003388536124285077),(173,109961968525449),(195,986391685037916307),(196,9408947483511224983702),(202,102761941677051503249170459),(211,8117414155484147122321),(226,100615448084504),(229,7969822189595405746312),(234,122608030015634),(239,84628054247696038992486420),(244,69218973125745250625945748),(246,84628386437713650757320721),(247,29016581061176261829951504),(265,10847144907794861588519),(266,8449568168489692463253),(267,130869835760325128897200163),(273,75566940623001156505100451),(274,9224480056517621768355),(293,30224768984008544149979140),(311,1026919682631073957),(313,1026919682362613907),(314,3383639),(324,99516675170332),(334,74357424232831849524830355),(335,819750800968704103),(336,819750800901554279),(339,402911604487639949898563575517626958413828),(349,65288230010875998232559764),(353,576942928943622281823312289932),(366,11363649245956488470573),(374,41543162098846422859991187079067631779),(386,12913288357932669026327),(387,1697904891965882393),(388,742796666782169733297973993489),(392,102815948365981),(397,70126146975197199670255779),(405,15975375790182915981350),(409,100067035119783),(423,70124486718683272657010846),(424,106114751766686),(426,65288783422208707308732549),(430,97318390276254),(432,7121289991998519222432),(443,9261296970277437530260),(445,16442490932),(469,846777897163456660),(474,69823915520289693616095378),(477,170427993604118),(481,31133566345105061095743524),(508,1071982619355881673),(509,11585104749883421966362),(515,105565599014965),(516,35667148997763491896377369),(525,14610109570293113913372),(529,8707705475438841536675),(534,106115556016156),(547,1860034478551244825),(554,864793395251757217),(555,139650863153334),(556,8080475629690918437011),(557,1144019870683611297),(560,8458014897930380349059367029735449),(576,102762089264516544027893765),(579,484580203336479633740105084101842656444420),(582,1053962173867958469),(584,8523427186985137283222),(592,125358554259597),(596,215511124738119),(600,13423403111),(601,14362927207),(605,1044956624216236208),(613,73752592523266994701131924),(623,604185469892033728732838142157),(624,8449568162993812086937),(627,222658218901580),(632,11363464595622852796441),(635,12544182333624451440660),(637,26599578012717786016718868),(639,126941195970631135958433804),(646,9076784491345179361472),(659,127557107556497),(671,27204004159657835187290116),(677,75566940623001157109194899),(678,1031441426146500777),(681,107598235323379625314517013),(682,255046176753636887344634470436),(683,217895582830901704302031716372),(687,12544231877068844466196),(690,8560320693827207323812),(698,990910679573102740),(702,10330559516384881221640),(705,465525886129820184426455963180520165285892),(712,999917878962077846),(715,139650460467345),(718,12544222867120810532893),(723,84628386433234242399084569),(727,3726679198787327926308),(734,84628386370166254490329113),(753,66196547783655892404306060),(755,1022641234502095135462077472788),(761,74357940935343790536409266),(767,1044961021591658672),(769,14227611673),(773,237712598388855278441920086020),(776,4649079464410648657936),(779,3837386693624382169126),(780,8154420250116200046739),(782,995412078834753689),(785,1099004218328064201),(787,12618144956902162472982),(827,15369789542),(830,15772442726),(833,89464348029142593159110664),(838,13208332681419566948390),(841,1144009973669503121),(848,8523427196332261351593),(851,1062977070777794724),(853,1071984266475348105),(855,8449437547608025669768),(860,8523427203479959412882),(864,135805726416998),(867,9076870068534930620518),(868,9076870068534930358374),(869,1071984267951915110),(870,9076843043636752203878),(871,9002835366219214913669),(872,9076870065234516426854),(882,51509978307092269850572739081467461636),(884,15638241382),(885,128108474212454),(887,15638012006),(889,69822882502617717389164697),(896,13134581738870691110980),(897,52174673558427725714595725385543155735),(898,124826092412250233525387314),(901,126941712560545388294848554),(909,75868766168444007664091299),(919,1031438675689709737),(921,8560320691627646886052),(922,130307430506668),(932,10957852425724612870180),(938,1144045712696524903),(962,12581228962302216781874),(972,534854781291855219797137703048),(997,16577388646),(999,188574163861592),(1001,55617339989819574940057736),(1003,841837614647162787488694763540),(1009,31434764804860238193000473),(1015,30528070440149266311970841),(1016,7859155248048000762003),(1023,881506399244266231986502672420),(1024,216056316706820),(1025,218255339962372),(1026,16624242828372074685399044),(1027,126033025614159698469126149),(1028,3911142140323983622172),(1029,224852409729028),(1030,224853215133712),(1031,217706389553168),(1032,31435797948646748888268820),(1033,3449141),(1034,3481897),(1035,3514653),(1036,3542139695506580029456),(1037,3547417),(1040,3252489),(1041,47189459978138878384724701075998933008),(1042,318055458698229378802318810305425890917779585531789316),(1043,215507366297616),(1044,124825317342716425280978979),(1045,220455168622608),(1046,126034501605920164077404172),(1047,487303957775044286251988678992109318160400),(1048,128452353245149422426816524),(1049,14499546213186808733714),(1051,15237406969484752117785),(1052,3252503),(1053,126033911292098154500366356),(1054,1693418338057379913),(1056,130870020457456594485321764),(1057,3514649),(1058,8449478081654275063981),(1059,7971828803990444490275611287429138),(1061,427409608209262990929310593521936714842128),(1062,1044961019779457187),(1063,1148545463832297638),(1064,216061149134924),(1065,3547421),(1066,25692736069540179337207812),(1067,130568489947322884614144026),(1068,130568490019389275818967082),(1069,15385134061506068627506),(1070,140200013897779),(1071,1693418337855938585),(1072,3252519),(1076,8744815140217403359386),(1077,3088681),(1079,3547433),(1080,3186987),(1084,3481901),(1085,3547437),(1086,1693418338057461785),(1088,14905257468874591666192),(1089,3350833),(1091,1785032802502925514603269586100244),(1092,228706338275416),(1095,113944653095951862753304596),(1096,9003042532902391062676),(1098,3449143),(1101,3547447),(1102,3383611),(1103,3416379),(1106,3547451),(1107,56496895874739940316337276238619648082),(1108,950371684984594581),(1109,1387164214527172653),(1110,1071984268153323665),(1112,3547457),(1113,3187055),(1114,3837377677628094578708),(1115,3219781),(1118,3252551),(1122,3088713),(1123,3514697),(1125,1062977070777671843),(1126,217710416576588),(1127,89464347790447414392070149),(1128,3481959),(1129,224307486343244),(1130,3514711),(1131,3285359),(1132,8215217717723365528774725096161300),(1136,29017208385583305726230532),(1137,12617996332616766644249),(1138,15906586797),(1139,1535775305380569113),(1140,292185284737256998297772924948),(1142,3514709),(1144,11363577188362316185625),(1145,9002857884217620324500),(1147,8043627187986475761804),(1149,170427993726998),(1150,990909029164671124),(1151,4949383369092322121448492765479060),(1152,84628054382809525573066757),(1153,604172774547398091968487817364),(1157,4320608862524291282464005604655240),(1158,1130522268021661844),(1159,3837359664329901973529),(1160,3514721),(1161,73752924587170621149184163),(1163,1099008066954502308),(1164,3449189),(1165,89464311009550906924777497),(1168,3383655),(1170,3449191),(1171,8707894651364685938852),(1173,62870636635070970534658181),(1174,9003078578194030895252),(1178,218256615301124),(1181,7933059316282608001171),(1182,8449599696438547857609),(1183,102762089264516543759458309),(1185,7416383839136856023180),(1186,2474709017822220544144454808125460),(1187,12550824068),(1188,75566940582470409327886514),(1189,8191327264458147430550),(1190,109961364119641),(1193,3449209),(1194,129756332163183),(1198,117661167190105),(1199,8191345281055680061594),(1200,2548021),(1201,3383679),(1202,270246217768943636),(1212,51511966255614090670908775577913057330),(1213,117110136389781),(1218,905319193217540233),(1219,1693418337856061481),(1225,126457260343401),(1227,6899902028320287932460),(1228,97318120980524),(1231,100067638698036),(1234,14362771575),(1235,11437512780695071825939),(1242,14362787959),(1244,8523359633541422145688),(1246,17047142519),(1247,841868142865311970392248328250),(1248,257522056795314166893839196185),(1254,116561655046169),(1255,1062978720179495088),(1256,73753182900152591858458770),(1258,13208364209366676987945),(1260,102266795630643),(1262,11363464595622852927529),(1266,8560284665579138719889),(1269,75566940623002805772632227),(1270,15436791927),(1273,4381527900321481439729077982666900),(1275,4949403174923987960913817177890964),(1279,11363577191111095255069),(1281,3726638649896664899604),(1282,117657945514073),(1283,103374594981763243682750486),(1284,13909340484717529980969),(1285,102762421323925919248326729),(1286,6789226074625289551974),(1287,1860034478551220249),(1288,32644797613785566025162777),(1289,17114816716),(1290,11363577188362316300317),(1291,3416373),(1292,3088693),(1293,11363649248705133256724),(1294,3210003715043230982169),(1295,567044850271465209527587250322),(1296,3911115109376611991556),(1297,534854480019712089810678390931),(1298,3416405),(1299,1396198905532047410),(1300,1387141674270367764),(1301,3481957),(1302,1607818055877279780),(1303,37178453918299658996064292),(1304,1026915284316102803),(1305,3383607),(1306,66499000599488435286417556),(1307,75566940623001157109244051),(1308,3088695),(1309,604185167070210948325566480521),(1310,7121289990348714746001),(1311,886400735498763035597200875593),(1312,1099005318040756393),(1313,1044961022799421613),(1314,12544673261168609632338),(1315,169882466189400),(1316,534850550051423522048869318800),(1317,65289853400915678338359429),(1318,100067035111527),(1319,11363649245956354228269),(1320,1026913077574344741),(1321,70125409069397757016703121),(1322,886458763938104537794700689430),(1323,7859159751647963676829),(1324,15237560108916392214578),(1325,9003002018649833939091),(1326,2793781),(1327,2793753),(1328,9076798002144061595846),(1329,3547445),(1330,52174774849148249988580305232969465860),(1331,8560320677881603981457),(1332,886400735498763035597200613417),(1333,9224371956933029675167),(1334,9076798002144061595798),(1335,100065961246871),(1336,7121289991998519247001),(1337,9076870067985375895718),(1338,959370087072440467),(1339,9076770979996407218326),(1340,619044377030187124733630783666),(1341,609131183648982553635815882898),(1342,3911115109377417396240),(1343,9076770979995400216723),(1344,2548009),(1345,604184865318240770250125680773),(1346,1071984268623225001),(1347,16443154516),(1348,64382716314358482300223624),(1349,1071986469257093289),(1350,12544222866020157857812),(1351,69219378967641615043338372),(1352,1603338098971279396),(1353,13134568225872584286281),(1354,468424944620576788),(1355,13909241395078958186516),(1356,7121258459103539544200),(1357,187474652233816),(1358,9002880406064584663187),(1359,9002857885867424555155),(1360,9408839395470833500310),(1361,12544177830023884120084),(1362,1531271707766587412),(1363,9003002020299303198868),(1364,1031427681110368419),(1365,102258675392541),(1366,9002857885867424686243),(1367,35667149038294789903327252),(1368,3416421),(1369,106114751733918),(1370,8560158545546373832840),(1371,11678261392),(1372,13909331477518141128740),(1373,12953542800),(1374,1396180759362314278),(1375,170427993727014),(1376,89070979195029),(1377,1387138925356941332),(1378,1697886199932551188),(1379,9076626847213192241302),(1380,8560320698775009566884),(1381,9002984002600916123795),(1382,8523368657784919367830),(1383,35667148997748648355184660),(1384,69823915515782244624121992),(1385,8560118012050081652872),(1386,15237582615918338859061),(1387,9003074085041173471428),(1388,11476934800),(1389,1031425481348817032),(1390,98967589756989),(1391,7969817698090406273160),(1392,2190757759251544686370865824809028),(1393,8560118009301034098824),(1394,13135104154777997049892),(1395,75564800543957035869487248),(1396,16845856894),(1397,7646725942633622651467742987976725),(1398,1769961386357833749),(1399,17114292368),(1400,124825391300854247319855129),(1401,49183545350827673320773063241950625796),(1402,8707908163813708046537),(1403,8560118009301436801160),(1404,8560158546095726952584),(1405,1396185707433091094),(1406,1148545462288375977),(1407,11585127268431583133738),(1408,99136972084698533870510148),(1409,99135754527523827993837585),(1410,1540282755446382614),(1411,900812295524974729),(1412,66498779238551853317988485),(1413,1603340847884836900),(1414,1387144423317872676),(1415,55617340025843423485517960),(1416,12953460894),(1417,8560248627436069265541),(1418,8449581680390569140357),(1419,8707921674611717644457),(1420,1099007517265797316),(1421,11879653534),(1422,7121289990349184639136),(1423,824254399589310608),(1424,8449478083853700997289),(1425,1108014716520554694),(1426,402911604142804331267225231345749936250896),(1427,8560320698775009304709),(1428,1040457422299799716),(1429,73752924596188818204934349),(1430,4949479940807540128452388091789458),(1431,8449478083303542390937),(1432,121506639339669),(1433,3837319117087701352484),(1434,89464311009554755215458312),(1435,89464311135655545251635236),(1436,1130524467246309524),(1437,1693410641006108727),(1438,1396172513025081385),(1439,1040457422434017446),(1440,7932928714643804045465),(1441,74356833937021490886369432),(1442,1387141124380270633),(1443,73753035317191153861034117),(1444,119859250946199),(1445,128655344099495),(1446,11437512782895236112425),(1447,4949482416688061493138747525865636),(1448,1062963874759049385),(1449,1062977069368484009),(1450,1693418337990279241),(1451,206715098931273),(1452,124824727087445609443172371),(1453,84628054328766330044620820),(1454,84627943648301887787311124),(1455,13208332683068834390054),(1456,13872483023717459632153),(1457,250090185208498722006635028500),(1458,7221379649562506678158901750562836),(1459,102762421346442267177754644),(1460,102762421346442267177951261),(1461,7969961829224420925593),(1462,1062975421309165769),(1463,206715166064695),(1464,968375087236694163),(1465,9003042556543501631629),(1466,8449455562006669402260),(1467,8449478083853298319529),(1468,226507315019864),(1469,170981977817176),(1470,64987511238522682488291475),(1471,7859159753297432559769),(1472,13208400242012121243718),(1473,8560320691627378376857),(1474,1396163716932059161),(1475,74356833941526190025367704),(1476,10921224649951651635208),(1477,8449455557607280443525),(1478,126033911292098154030465044),(1479,11363649243207575085076),(1480,16624427273292065200537604),(1481,12544339963460102823956),(1482,3800475185030400983044),(1483,11363464594522804264965),(1484,65289853454972069885542548),(1485,604183958144391328747717304468),(1486,10330847766002486419464),(1487,7932901677101242024083),(1488,74355727132375418508853392),(1489,812120101421584147896101838865),(1490,11437512780696078565398),(1491,1387144423317872660),(1492,217895582757101217208311382024),(1493,32644797613767974040444964),(1494,9002853380617992962196),(1495,1067482319874031792),(1496,869294245496037524),(1497,227807566732857313112256561172),(1498,35667370430758768756580393),(1499,84628054247692739853574152),(1500,70125113957525223174881433),(1501,84628054391824420939399176),(1502,103367511454560235954036806),(1503,213857293451268),(1504,66497856833785376866992273),(1505,905324691513983121),(1506,134705677983913),(1507,1040434329870999715),(1508,75566866754954021060403378),(1509,140203236565190),(1510,10921215660898096848934),(1511,103367511405016791560798230),(1512,62870636635070971071570060),(1513,3088727),(1514,64987179224166896868991112),(1515,17114259600),(1516,9003002018100078125204),(1517,12953510032),(1518,8560284664479895593158),(1519,9076793500193768792262),(1520,131407546130650),(1521,1044956624216260784),(1522,70126146975193350909665413),(1523,73753035317191151377784965),(1524,99516675203221),(1525,9076798002144061104275),(1526,3726638652645578285097),(1527,7121289985950198530201),(1528,30528070440152565048254489),(1529,227807566732857315861169872925),(1530,995415378645057565),(1531,267425577109543161499457191961),(1532,1148544912532775088),(1533,130855642439825),(1534,1396172513025105961),(1535,12953542833),(1536,1396207701625069618),(1537,1044961020786090153),(1538,8781690636508180324518),(1539,50477006868934906477879332),(1540,130855843790957),(1541,38387305910397901178519568),(1542,477901681393104261213775462552),(1543,7121285487299111747736),(1544,1044961020786090148),(1545,130856716443824),(1546,1071986469458567338),(1547,65289410679062857581273236),(1548,8191327264457341984921),(1549,1148547661311639727),(1550,117657945448533),(1551,300845505733192607123278528083850012336273),(1552,11879686302),(1553,869298094726381728),(1554,70125113998057619821199513),(1555,1693418336983523369),(1556,8449410519962276364451),(1557,732891939128613175295111102489),(1558,812119194395164532798566768648),(1559,70126220762173494709846185),(1560,8781695141208057897161),(1561,106115154321561),(1562,1396185707433091110),(1563,89464237222574612355031048),(1564,604184865318429938479321612420),(1565,1693418336782196777),(1566,89464347821972611783745544),(1567,3837386685925653028889),(1568,122608030015637),(1569,314463368523481624088825462792),(1570,16624242828369326241873924),(1571,11363649242107861999621),(1572,126033652970105136648265733),(1573,767561209928672056132652630020),(1574,1071986469257224337),(1575,8671001156069300281517),(1576,11363577187812694728733),(1577,99517815996548),(1578,9002857885867424719011),(1579,11363577188362316300313),(1580,11585037196439035723818),(1581,12544200349672429494291),(1582,89464347758918368374235141),(1583,124825391170226766032961571),(1584,84628386437713650757304337),(1585,25691703047370651400871958),(1586,1126020867820241055),(1587,31133086752279891898900521),(1588,13208332683067693391913),(1589,73753035317191153861173381),(1590,1062975420101042345),(1591,13909259411126936436756),(1592,1071985919501574352),(1593,10330856773201271357448),(1594,4828446213876116401538299106672057831812964360),(1595,107598382910851810972770345),(1596,8043699253277296402579),(1597,2190757759251544668352068463411268),(1598,7221379648655221950059385349939220),(1599,777463219122592087540249108499),(1600,59155027327946957275563899344960913417),(1601,3969935580539473968679928356883916310154911780),(1602,12544222869320035377172),(1603,12953510065),(1604,6936804533563640979589),(1605,13909394535609304498226),(1606,562205623273948927328412147479558953918485),(1607,9002880406064719110292),(1608,7099685189522523655457626275430420),(1609,108203214755541697383677987),(1610,89464347903035205851840537),(1611,32644797613770723289374765),(1612,9002880403315805757604),(1613,13134568226422339739683),(1614,11363577188362718978073),(1615,6087893967067937169461),(1616,84628054184644544429195281),(1618,89464347776934416151093256),(1619,11585104750433446322202),(1620,10920940892388331905032),(1622,9003074083389556687011),(1624,1783461189653897241),(1625,767558489697981452629196275716),(1626,17114718310),(1627,869298094525046944),(1628,869298094457921696),(1629,767592648272532594379320647705),(1631,94905178111042243969409047),(1632,12148170884),(1633,32644834507274264206811172),(1634,60453080139246041629401236),(1635,130857723297937),(1636,1396172513293557801),(1637,1032473428561955796012945842181),(1638,1071984270166646947),(1639,1071983718397567139),(1640,7220795340956863731536012347850756),(1641,140204243247326),(1642,59489889687644719326815724927050891286),(1643,11437512782895235981337),(1644,13134568228071808999492),(1645,84628054148616846921859080),(1646,10920972448372451778596),(1647,126035018231857714397929491),(1648,126035018231859363464044579),(1649,1062978718635786415),(1650,13134563722822712401961),(1651,127008962420909),(1652,703177749821822150881258446868),(1653,12544200349122673451028),(1654,8523368657784315240595),(1655,3468379745757912514585),(1657,7221379650771543236788617971671108),(1658,609136625549358428175966994597),(1659,869295895300382880),(1660,1115653860228999157785186401443844),(1661,51513588684945883987831368965108867097),(1662,1022435876964696212),(1663,13909313461468149473316),(1664,70126147119328882098208916),(1665,468422193693638681),(1666,216057726263300),(1668,119687567279481713177509904),(1669,12282388612),(1670,1058448727910678691),(1671,8523364153085176242329),(1672,3911101602428839280644),(1673,125906229436562),(1674,1387141124380139545),(1675,84628054184646193965113349),(1677,4949472510447811757483962417119432),(1678,604183656060523895077528502472),(1679,2941239),(1683,7261360160768445546277880891457540),(1684,8523224525001905651848),(1685,73752334255334215747051668),(1686,8449478083853298245780),(1687,9003002018649834152084),(1688,9076838541686392299686),(1689,125905692565650),(1690,130307497607372),(1693,113944837495814414101848084),(1694,3136216738748392742934),(1695,2793783),(1696,2810197),(1697,292182262422707962826025648148),(1698,2393542227302386202213211216969736),(1699,7121289990348245041297),(1700,66498890031626628634001540),(1701,604186074354943536047022768328),(1703,113945612425733335698653254),(1704,9002970490153102155909),(1705,604179726793211598816805068946),(1706,1022571721747150195846537592854),(1707,9003002018649968648388),(1708,103367511432038939215175750),(1709,4381530368342877992108847482986632),(1710,89464347812967062064930824),(1711,1026942225304035460),(1712,609131789255712101706524459157),(1713,9002984002601856040981),(1714,65289853454972069885542553),(1715,10256632915856673923093),(1716,8560118005452541960325),(1717,8412670100868289601561),(1718,783719254499467401),(1719,31133566489239492302782484),(1720,1031449121452834983),(1724,100066833784994),(1725,16624611794784794387357705),(1726,31435871731112846156939289),(1727,4605438757239141006403171110384577788753887270),(1728,128657693253660),(1729,604184865318429938479321850029),(1730,4990007617582793537179848369430674),(1731,14462814860124271362078),(1732,15975276702193544249352),(1733,11363464594523139924003),(1734,1071986469189820585),(1735,1387141674270367780),(1736,196270745256024),(1737,113945612425733335698423846),(1738,3837337146331765121049),(1739,35667296643782474791059492),(1740,3984960646214125461545),(1742,69823915659915026832359586),(1744,1108014716520554662),(1745,8560158544446459527332),(1746,129208120172745),(1747,465521676315952699018382164108),(1748,107598382910851808959569961),(1749,12544240881519320178708),(1750,31435797948630255207292957),(1751,103916399665196),(1752,108203214755541699262816303),(1753,65288746528717261757423752),(1754,3984965149813752881188),(1755,163285396422744),(1756,35667148997742050480013348),(1757,968391031162069145),(1758,106115154452649),(1759,6789194545579271716903),(1760,7221379650771543236786418746949652),(1761,11363649242107258019859),(1762,4949358608175768619530508869763220),(1763,534854479687616651637969551493),(1764,3837337146331765317661),(1765,3837319117087835594788),(1766,94905178111042244170719258),(1767,1017911384065999011),(1768,16845996219),(1769,1031417234474549380),(1770,125905424130194),(1772,8560118005452542083217),(1773,1026937276964839561),(1774,7969822190145161576581),(1776,1040432681274597526),(1777,1108014716453175462),(1778,7416419880579332604062),(1779,70125113957525223174865049),(1782,534855083523274103454310801556),(1783,1040457422299799725),(1784,959372835784401053),(1787,4381456082568430915963916080717860),(1788,14646953510047129419780),(1789,98967589724219),(1790,8523220020303370723478),(1791,8449545644995675234437),(1792,70124486732196270763475077),(1793,1004408282503626926),(1794,604183655912936430039030988932),(1795,99517145063570),(1796,7859263336088862007444),(1797,56825417187140972093513861),(1799,2474746155116704740840080767598614),(1800,954875284611965077),(1801,9076626847213796245663),(1802,32040260867454665727688722),(1803,812120101421584147895967424520),(1804,66498963701488990584733843),(1806,102762421346442267177754649),(1807,604184865318240770800217137285),(1808,999917878962077875),(1809,7121204404911619604625),(1810,574464631308560197744541761668),(1811,102762421305909871135760404),(1812,70125113998062017867710609),(1813,1040457421293019305),(1814,9113754549483296104617),(1815,3800421132487614603289),(1816,107598235323386771469148165),(1817,4949472509238775234879745149796489),(1818,4381530368342878032642343640907921),(1819,8449581680390569533588),(1820,117659959230615),(1821,8670816494189718904986),(1822,900812295256481924),(1824,73751264213560905203613829),(1825,69823841719803699407298706),(1826,8707894644217054699668),(1827,1144036915731415198),(1828,1126029664987136175),(1829,135805525647535),(1830,1031445275377049801),(1831,129208119943341),(1833,2924855),(1834,99516876472364),(1835,15906676954),(1837,25993897577256564964868112),(1838,1099007517265797284),(1839,113944653095951862283403284),(1840,73752924452054386326397076),(1841,881516070650823149021578207252),(1842,107606942218116409842016276),(1846,130857454641328),(1847,8449599694786998206597),(1848,12544200349672429264915),(1849,102762089264516544363667481),(1850,762603709034301523601597472788),(1851,9002857887516893552788),(1853,463926292661215268),(1854,1572991),(1855,170430946533414),(1856,7221003337553885376090680167538786),(1857,1697890048424574996),(1858,1053968221517553861),(1859,109957941469253),(1860,1031430429688012966),(1861,69218973125745250625945753),(1862,15385071002865149583433),(1863,4353918045686252249124),(1865,1067481769849749549),(1866,9076798001594171441305),(1867,1396172513025007638),(1868,89464348038147043567673352),(1869,9002857885317668741268),(1870,11363464594522804396052),(1871,74355727132375418844422291),(1872,9002835366218879410324),(1873,125357748953229),(1874,117112149655684),(1875,1031441426817654949),(1876,73752334178765874249744537),(1877,51509978297187238379037696593942937604),(1878,10921089541962830520358),(1879,846786653983331405525146026057),(1881,1842001386934575125),(1883,11363442076524667445268),(1884,1026932878649893029),(1885,604183655912936430039030988937),(1886,128657692196892),(1887,8449599696438547783828),(1888,129205166456876),(1889,15906676780),(1890,121510733455388),(1891,257522661737762757282076401705),(1892,756693258285949060),(1894,70125667490469417988964485),(1895,8560230603689764896913),(1896,9003002018649834406021),(1897,1026932878649893001),(1898,105564659490869),(1899,9002839869819446394901),(1900,125357748199465),(1901,140204578652364),(1902,819747499144962088),(1903,12214788199),(1906,819750800968704165),(1907,99139628415845147576139784),(1908,106114550341785),(1909,54503702640835042062978554688285376516),(1911,1572961),(1914,75566940623001156840734867),(1915,604185469892033728732838142116),(1916,2393581855892155243920844168437796),(1917,8707894651364685750405),(1919,1062977069368483985),(1920,1491063),(1924,869295344739098761),(1926,64987621946024667173355673),(1927,16322195845417702990692356),(1929,103367511405016790553763859),(1930,1765480330611736622),(1931,1387210944174006308),(1932,544750443698973227946163257492),(1933,1387210944174006292),(1934,11363649248705535975465),(1935,609131788111892360949530804372),(1936,65289927187904619238072468),(1937,11363487112520941248532),(1938,8449581680390435315910),(1940,103370942634526338850676806),(1942,959355791340642450),(1943,12618036868861838139465),(1944,113945095817803035383988232),(1945,11363649245956354187284),(1946,345764772171009431550445834850400467492900),(1947,604183655912936430039031128212),(1948,13134545706773861965860),(1949,107598235323386772274356229),(1950,102258943959085),(1952,59155595175988692269867840611656941636),(1953,999917878961954963),(1955,11363577188362450542621),(1956,11437553339481406758953),(1957,11363577191111229612061),(1958,3394597273063037247507),(1960,8191327264457341788313),(1961,619035913036677177452637946002),(1962,117108861247637),(1963,30528771542542449228791813),(1964,13134581738870489555012),(1965,9002839869818506780819),(1966,250090185208498722006635028509),(1968,9002853380617992831013),(1969,69823915664425224804671636),(1970,8449455563656138006661),(1973,9002857885317668872340),(1974,10920801280799883427865),(1979,116561655931021),(1980,101716972716072),(1981,102762089264516541343498245),(1983,103915996004396),(1984,1531274456680013844),(1985,13134568225872583958569),(1986,534852968530387177594783252633),(1987,102762421305909871135793181),(1988,65288783422205408773832849),(1989,40546159957512831434937174097583816868),(1990,65289927187891973579284616),(1991,9002853380617992831109),(1992,11363577188362450542617),(1993,103368729025234195102474310),(1995,14500537022695069630468),(1996,968374536876777616),(1997,1387155418501259283),(1999,9002853380617993003156),(2000,125357748199527),(2001,73752924434039987816833157),(2002,4949472509238775234862699766775945),(2003,1391668913397735465),(2004,3800484175735572308009),(2005,8449599696438547390597),(2006,7416419872882348507272),(2007,69218973125754595669475481),(2008,812120101569158100485777981445),(2009,73752592536779443454361757),(2010,73752592536779443454517410),(2011,68916889258320926084333709),(2012,17114816570),(2013,15200513451097743081492),(2016,74357940935341590908985522),(2018,14610298713230186733602),(2019,1396163717200535577),(2020,84628054391811776958373896),(2021,73752998414692509659340981),(2022,8449581680389965389993),(2024,767558491468891406651252408324),(2025,905323042515001497),(2026,1071971074013790377),(2027,981896881502994476),(2028,98960409075741),(2030,11363577188362316259333),(2031,13422501973),(2032,62871558972274656884695180),(2033,11585127268431583092771),(2034,574473397570472579474476269700),(2035,73752924452054386326274181),(2037,1071986467646316702),(2038,11400511223751936237593),(2041,121509792972828),(2042,15237474508084322050083),(2043,12544200351321898524692),(2044,15301681193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481076,get4 s2481076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f237ec6a90df9 0x1bc44fe46ed8dda 0x1f263e489fc8de3 0x27f23e1c7c313f9) (w 0x1b144fe46bd8d7a 0xa4e14989fc8d8b 0x27f233fc67f13f9 0x1d3c4fe47438e86)) (q (w 0x1d4e3a989fc8e9f 0x27f235dc6bb13f9 0x12b44fe474b8e96 0xa5e14b89fc895b) (w 0x27f2146c28d13f9 0x1b0c4fe46bf8d7e 0xa4614889fc8d87 0x27f214cc29913f9))) (q (q (w 0x2b344fe4295852a 0x2cfe59f89fc959b 0x27f2594cb2913f9 0x1aa44c94bf997f2) (w 0x2f165e289fc9327 0x27f2651ccbb13f9 0x33344fe4c839906 0x32be66789fc9957)) (q (w 0x27f265dcced13f9 0x245c4fe4bcb9796 0x32f66d089fc922f 0x27f2666cda513f9) (w 0x30c44fe4ccf9b3a 0x1a8635089fc9863 0x27f2673cce713f9 0x34c44fe4ced9bc6)))) (q (q (q (w 0x2f1e5e389fc99e3 0x27f2683ce4f13f9 0x37bc4fe4b2d965a 0xed61da89fc9a33) (w 0x27f2248c49113f9 0x34a44fe4ad795ae 0x290652089fc9a43 0x27f2691cd8d13f9)) (q (w 0x29cc4fe4c2f985e 0x27b635489ec94e7 0x27f24dcc9b913f9 0x343c4fe4d259bc2) (w 0x33d667a89fc9a1f 0x27f2568cad113f9 0x38ac4fe4d299ec6 0x34de6fe89fc9a63))) (q (q (w 0x27f269cce4313f9 0x1aa417649d193a2 0x2c8e59189fc85db 0x27f26a6cfcb13f9) (w 0x213c4fe4c05980a 0x1ae635c89fc909f 0x27f2379c6f313f9 0x1aa414e49cf939e)) (q (w 0x6e354801a853b 0x1652354c6250fd9 0xa4c36649fd9b0a 0x3be26b9c6f10f96) (w 0x17142c74d758dba 0x26b44cb897e9aef 0x265e37387e292ff 0x26b62068373046e))))) (q (q (q (q (w 0x53a5f8c40d17e1 0x206c650804115e6 0x106474e4af390de 0x324e2538c929b0b) (w 0x37726c6c5b90fa1 0x366e685812f07b6 0x29926cec23b1d1d 0x16a45aa4a658822)) (q (w 0x3686197829a9b3f 0x1e926d2c7ab1d51 0x3d4a6ebc5410f92 0x377e00482e70622) (w 0xd426f0c36717a1 0x378e1b08a7103e6 0x335613a892119a9 0x53a6f4c0fb17b1))) (q (q (w 0x46457d4deb8226 0x37ce1ed8cb69bdf 0x37ca6fac4191e65 0xcc6394df39866) (w 0x1f2c6178a0d07a2 0x12bc3664c2f8526 0xdcc207839698e7 0x3836774816c9bfb)) (q (w 0x299250fc5d3143d 0x17145664a659fc6 0x386e37886ca959b 0x1f42715ccb50fed) (w 0xe0c7d14a97952e 0x3dc7f34e3f87ae 0x393e3cf86a49c87 0x34a2728c4ad14fd)))) (q (q (q (w 0xec2694c6b901de 0x4ac5244e598ade 0x34042b2857a9ccf 0x2ee22b2c7a70926) (w 0x19ec0054bb987ca 0x150407485789a03 0x94413184b30016 0x124c3d38faf09c2)) (q (w 0xf645e18bda89c3 0x14c1684bc38526 0x39ae1978ee49cd3 0x3e2273cc41d14e1) (w 0xa343794e91840a 0xec423283b29d3b 0x93c1ef83b09d53 0x1bc46d14eb1870e))) (q (q (w 0x2b226d1c24f051a 0xf4c1d84eb58dea 0x56c2384ecb8706 0xe0c1ea83b082b7) (w 0x3b8e33b8b6c9dc3 0x379a74fc38f1d3d 0xce41504de78df6 0x32fe65f8d669ddb)) (q (w 0x69e0d38ae7036d 0x3222506cf091419 0x40c7c74d6787c2 0x10a41d74ef18f56) (w 0x3bce3d583d30706 0x2cd659a84b718d1 0x3be624985d3151d 0x24443f8cb10699)))))) (q (q (q (q (q (w 0x378e20f8de290ff 0x265277ec3731665 0x3c0e4fc89c71e3a 0x2d52782c5a91d5d) (w 0xda45dc4b558b82 0x3c1e20c8a4e9773 0x2f4e7828bd31b3d 0x347e35b8d1f0781)) (q (w 0x131c462c8c50fa1 0x3c2e37385c10082 0x1b32788c1050fa1 0x27d2366c7c9095a) (w 0x80c4fa45cf8b9e 0x17462e889f48407 0x27d2327c64f13e9 0x7f44fa42018402))) (q (q (w 0x185630a89f483fb 0x27d2290c52113e9 0x14944fa46138c26 0x18ee31d89f48a4b) (w 0x27d231bc63713e9 0x18fc4fa46398c72 0x18f631e89f48c7f 0x27d2328c65113e9)) (q (w 0x14a44fa46538ca6 0x14ae29589f48a53 0x27d2297c52f13e9 0x195c4fa465d8cba) (w 0x196e32d89f48caf 0x27d232ac65513e9 0x17244fa45d58baa 0x172e2e589f48b93)))) (q (q (q (w 0x27d22e1c5c313e9 0x19644fa42098412 0x183630689f48cb3 0x27d2307c60f13e9) (w 0x7dc4fa46358c6a 0x7d60fa89f483ef 0x27d20f8c1f113e9 0x81c4fa420b8416)) (q (w 0x19a633489f4840f 0x27d232fc65f13e9 0x19944fa46638cc6 0x198633089f48ccb) (w 0x190a333c66713e9 0x192432246438c92 0x14c632485308c8b 0x186a2edc6490bb5))) (q (q (w 0x192430f461b8c92 0x175e32485d68c3f 0x1a4a324c6f71805 0x104c16e46938106) (w 0xfe629183f885bb 0x37824fac3d91639 0x17347284b1d840a 0x37861f28e909807)) (q (w 0x3f825dcc6fb1771 0x1b5c30b4e518102 0x1b5e3de8d9e8c2f 0x13826cfc7bd1d5d) (w 0xf9450644e18ba6 0x155611f8554941b 0x30aa26fc4e909bd 0x1ef45e94c2b8dbe))))) (q (q (q (q (w 0x2bc62d58af097a7 0x30ba748c7bf1fa1 0x10445324c2f8de2 0x600088249d5f) (w 0x20962ea82090cd1 0x2c4478ec74b0edd 0x73c1058f27810e 0x1dc2795c65f0cd2)) (q (w 0x18ec6694f338a52 0x197a79fc7c519a7 0x34a27a2c6630142 0x253c36b4d298b9e) (w 0x1494309865e9e9f 0x346e2a08d1a9ea7 0x15ca7a7c9211e9d 0x2f8a7afc5e90be2))) (q (q (w 0x19a40ec860d1622 0x3ec1f0820902d2 0x8240b44f638a52 0x333424684da9ecf) (w 0x14a42e78635095a 0x261429584e29ed3 0x3dbe2e6863d010e 0xb227b8c2611eb5)) (q (w 0x9845bb829308ce 0x1a8a7b9c3830dda 0x172426d4f758dd2 0x82c3334f7d895a) (w 0x1bdc4264f898a56 0x17dc2fc87a4909b 0x17c62f885f28bef 0x43c0488b8907a1)))) (q (q (q (w 0x206c01d814f02a6 0x10fc1a8409190de 0x18e433045f388e2 0x198629584dc8bf3) (w 0x2e263c083b90d19 0xee63c083b90d69 0x34ee0698d3b1b19 0x3e3e3d88b7b1e91)) (q (w 0x12ba7cac20b17b5 0x3e76698829316e2 0x3e8e002800904d9 0x36327d7c5250cd1) (w 0x2212562c0d9158a 0x283e1b98399141e 0x184c7dec60d09dd 0x26f466989b49f7f))) (q (q (w 0x3ec47947af8f5e 0x334e3e18e2a937b 0x1e92638c74318e1 0x2fa715c3830f96) (w 0x1a8c12b800b0712 0x3f0e2f585ef0f52 0x12b46bb86ef1ed1 0x24f26bbc5410f92)) (q (w 0x3bda7b4c5430c1a 0x3c9a77bc7a71cba 0x376a793c20b03ee 0x3df433484e317ba) (w 0x1bbc2e484ad1e4e 0x7d42fc4fcb8a52 0xa54277898517be 0x2cfc66784e3091e))))))) (q (q (q (q (q (q (w 0x33343e484ad1efa 0x123e37785d50a52 0x3cdc0b78e331731 0x17e607d87ab07c2) (w 0x333604387470ed1 0x38ce07d83e102d1 0x5b47e7c05517b5 0x3f4609783db0412)) (q (w 0x13ba733c0811ccd 0x124c7b486231632 0x3dba7edc6770f4e 0x2cfc25685910532) (w 0x123e24785d5025e 0x341c7d1821b005d 0x2c6439387e50e3a 0x86e33b87431cba))) (q (q (w 0x69e3f38183034d 0x2aea4f1c5ad13c5 0xd8620f83610416 0xb2a683cb1b0edd) (w 0x1bec799405780ae 0x30ac54083bc9e67 0x1db2540c28106f2 0x14bc5ed4f6f8a5e)) (q (w 0x3f8604185309f47 0x30f411c833f19f1 0xa040208c2b1236 0x33e62978666987b) (w 0x21a7f3c52909c5 0x29527f4c1f70416 0x1f444a78a331242 0xeca7f7c5ad0232)))) (q (q (q (w 0x172432f4ff18f12 0x1f242568bde9ff7 0xc5c04a8ad89ffb 0x32d46914ad9863a) (w 0x400631d858e9fff 0x18825a8c35f16a1 0x12bc36346218a12 0x5d40bb8a20a007)) (q (w 0x2f6c10589f4a00b 0xe9c6df83c4a00f 0x119c0b6816f021e 0xa0430b43c588d2) (w 0x402608d85869b7f 0x402e33185030ccd 0xad2806c0891d21 0x25444378ab11902))) (q (q (w 0xdac00d4c8192b6 0x7dc31e8666a01f 0x301e6038ceca023 0x334a734ce69010d) (w 0x14bc3b750138c6e 0x405e2fe8664a02b 0x140634e85010ecd 0x1ea454f8f650015)) (q (w 0x8040434f659552 0x406e29484dca033 0x1b6c36b84a51a9d 0x40761228dca9a9f) (w 0x1246248812715a1 0x2b463d483e31ee1 0x38fc16683570541 0xf8c003804d17ca))))) (q (q (q (q (w 0xec2166c2610f52 0x2ac46794f71870e 0x8cc5104cf3944a 0x14e406e8553203f) (w 0x2ac42ac85610a6e 0xa4c65e5021944a 0x182446950238de2 0x32c2ac880b0c02)) (q (w 0x33643bf8671002e 0x11e43458e630d22 0x407a00bc5b50dc2 0x2e82469c7230e42) (w 0x1a4e5ea812f0d26 0x336637d852909c9 0x71c19487010c21 0x2f3c5af86b11606))) (q (q (w 0x248455888c71e5e 0x253c4a8895904ea 0x1c06252866d08f2 0x127a731c2611cb9) (w 0x3bc7da857b0b9e 0x407e3d580050012 0x21a812c6f91591 0x3645615027978a)) (q (w 0x40ae4478d8ca053 0x40b63d1838913f9 0x1b225d2c1051749 0x90462e502f8cee) (w 0x40c62e38b1498bb 0x3cea819cee902dd 0x157e06e84850abe 0xef408882791001)))) (q (q (q (w 0x324a81acd051f2e 0x4544078b91117a 0x35456148bd8232 0xe2477a4c93847a) (w 0x1b2c60284ae9deb 0x14a4043874b0522 0x1bb41058f2703ee 0x40e6292849ca06f)) (q (w 0x2943b8851300f9 0x3bb281dc52f00a6 0x19dc34f4eed95c6 0x128c79484caa07b) (w 0x14f408d85848997 0x3ca629487668237 0x199260bc5d5182d 0x76c323503f9e4e))) (q (q (w 0x410627485250cca 0x173c821c5290cd1 0x198c29485d8a08b 0x1d0c27750478cca) (w 0x1ab43e4902ea093 0x1ab613b86d30e6e 0x2a817c41509e1 0x203a825c545092a)) (q (w 0x2cca826c3490682 0x199a827c2370dce 0x1152828c2070a56 0x198c5eb8aef0676) (w 0x1f142e587f71e8a 0x81c0fa808688ab 0x159637c8564a0a7 0x170c2a087c52001)))))) (q (q (q (q (q (w 0xf7478482c6a003 0x28366de8a0ca0ab 0x1912796cf2d13cd 0x3d542eb50578bd2) (w 0xf340298e2302da 0xda482a828b17b6 0x3d562bf8c3307ba 0x30cc4fa846720a9)) (q (w 0x6a82cc3cd20ab 0x11047aa8bdb08ce 0x6e5068c3313ea 0x3d5602c85d502d9) (w 0x5b400d85d113cd 0x3c241ee8c3320b2 0x41062889040a0b7 0x1bdc4fc505d80fa))) (q (q (w 0x30cc4fa846705a2 0x277a82fcf0907ba 0x30413b905f1ade 0x41640b2801b1eaa) (w 0xf746198a0d20aa 0x27ba00dd05b1e12 0x5b400d8d6f8b96 0xf7461990591e12)) (q (w 0x6e2208a010ff2 0x2f4418681ab20b9 0x59401590071f46 0x10f477483dd1e12) (w 0x6ae5ed83670036 0x59282acd410b09 0x41661ee843d1dd2 0x4162706c43d1c19)))) (q (q (q (w 0x5ba82dc12701d2 0x383a82ec2090ba2 0x31ea707c7dd0a76 0x1d0263dc4770e46) (w 0x230466a8d550652 0x208449b8043098e 0x230625288cd10a2 0xfcc07e8a2b1145)) (q (w 0x23043ed82db0e42 0x145c1b98e0f18f6 0x10d4044892b1392 0xa8c6f9840517b6) (w 0xafc36987b30282 0x96c4ce8027001a 0x98c4fd866d094a 0x11a450684410036))) (q (q (w 0x36ec3fc89f11be6 0x12c42dd810f0882 0x1fe44d540fd941a 0x4164220905d01fa) (w 0x6c1ee825f0056 0x307c33440fd93be 0x9345ed852f04b7 0x82400d82bf07ba)) (q (w 0x82467c8bda857f 0x3d415f800a8fb7 0xf743fc85d120ba 0x27c215fc0fd20b6) (w 0x3bf44e448a38882 0x26ac6f98405086a 0x6c114824f0882 0x36ec45185a90da6))))) (q (q (q (q (w 0xafc0058a0d0962 0x279c4ef905b01fa 0xafe1ee8e0c81fb 0xb3a07ec6fb01f9) (w 0x2a451cab3079a 0x36f457148c1a0b6 0x4ac45148cd87ba 0x2304095c02b20b2)) (q (w 0x228e466801b07ba 0x3f400d83dd0255 0x1fe42e581aa8257 0x49c0b6844113d2) (w 0x2334451812b0016 0xf7407e8ab51dd2 0x28043fc8fa281fb 0x6c15b830d17a2))) (q (q (w 0x10ca095c28f1dd2 0x4ac560801b074e 0x10d42208bdb0516 0xa3c77489f520b2) (w 0xade013892a8257 0x14ba095c3cd0255 0x2f6c15b84d50bae 0x3f42a7801b0016)) (q (w 0xf7421f8ab3059e 0x191a15bcc330256 0x6c43d686650be2 0xf3c5e8904100fa) (w 0x3e8c0d5900717b6 0x87c5dc84410bae 0x8741268251049e 0x3f42a7801b000e)))) (q (q (q (w 0x30cc095843f1566 0x2ee42eb81aa8363 0x110409580fd0a9e 0x6ae0d882b7024e) (w 0x2f6c0d8c52f0cd1 0x1f6c32385e9043b 0x6ac21f82090882 0x277c6fb89ee843f)) (q (w 0xade128822913f2 0x26043138d410b39 0x3cd2186c9a113c2 0x27c2186c30d0ff2) (w 0xada186c30d0ff2 0x6c50680fd0356 0x2acc16786fb07ba 0xade09583dd087e))) (q (q (w 0x1104005825f0619 0x283400d82291772 0xafc093810f0256 0x7ec15b80fd043e) (w 0x3f60d583dd02de 0x6c07e82630015 0xadc0d582bf024e 0x87e015800a81fb)) (q (w 0xafc09382b701fa 0x87a07ec01b0356 0x1f345b89059158e 0xf7409580fd025e) (w 0xbca00dcf090036 0x384c3c384491cba 0xc6c1968b1b06be 0xe3414582511852)))))))) (q (q (q (q (q (q (q (w 0x1fec4e540fd87ba 0x14c5eb89e10036 0x5943fe82068257 0x1ff4103903a8357) (w 0x2f5c58d81ab01ca 0x49c3fd89e108a6 0x2b6c00d89cb000a 0x276c1ee86d30256)) (q (w 0x2782095c6db0daa 0x2f941b587fb17ae 0x276c07e812b0016 0x1b4c36d86d51396) (w 0x3802095c01b07ba 0x1eac36741ab809a 0x2d7c33a824a843f 0xca4787424b8d1a))) (q (q (w 0xafe3d58ee0856f 0x274a186c52f0149 0x2e8218dc7fd0036 0x37741aa82070792) (w 0x172c3e6812f07ba 0x81c0b6432d93de 0x12c460c435580a6 0x2e840438f5503b6)) (q (w 0x2d04147829306aa 0xf742e5832d1a16 0xc6c4f787cd025e 0xc6e1c18d36851f) (w 0xcb61f8877d07ed 0xdae3c0877907e9 0xf260bb817314f9 0xf3602c85d51fcd)))) (q (q (q (w 0x19a21e7c8511b0d 0x2940b7825b035a 0x2fa0d6c20700a6 0x280212dc79503a6) (w 0xfde3fd83f188a6 0x13561eb83831e3d 0x175e54884732035 0x19840b684a31f25)) (q (w 0x189e0438985040e 0x379a330c4af0da1 0x1bec1e646cf86be 0x401c1878770879b) (w 0x17dc2fd47ad86be 0x228e496901e8fb7 0x1e920e8c1d10bf5 0x394238dc6810e36))) (q (q (w 0x403c5ed48c18a5a 0x24ae37c82d0919b 0x1944c0c37914c9 0x17447b3499d80ce) (w 0x3b407f800a9343 0x27261408ba49357 0x173c69484b31e49 0x19ec81249cb8a52)) (q (w 0x2786294865e93b7 0x25ea4f4d04b0ae9 0x381c1d880fb170e 0x1e543d5838307aa) (w 0x92a4f8c5410a8a 0xadc6a741238246 0xdd46c5424b8c2e 0xa1a4fdc0c51e1e))))) (q (q (q (q (w 0x283635886b50652 0x1db2532c5c31aad 0x166c5674ab59622 0x4142bd85730182) (w 0xe361c689ea958f 0x2b3e27c84f50991 0x19a25c3c52f0cc9 0x2f6c05190511c8e)) (q (w 0x3f442388441087e 0x5ba051c2090baa 0x20c02a8627148a 0x3252313c5350baa) (w 0x17543334a458dce 0x1b745344ba18a52 0x1b740318a698f6e 0x1ea45a740638f6e))) (q (q (w 0x2f5e33b8f74969f 0x2925fcc52917f1 0x34ba60fc20506da 0x344c1d94c7b8f1e) (w 0x29be537894a992b 0x1e92578caf1129d 0xeca697c67b0722 0x24b62bd892d1d72)) (q (w 0x34de36a8d911521 0x24aa6a0c005031d 0x199a495c3e300b2 0x3ec2ba4d878a52) (w 0x2bb47bd8ac29b17 0x1c12576cc5b1002 0x173c7b447058e0e 0x15042e185768e0f)))) (q (q (q (w 0x1e9c7278ac698b7 0x266437d87689b23 0x125408185789333 0x1548194dbd8f56) (w 0x22ea6fbc3e101f6 0x1edc63484a7206a 0x248440d8d1718d3 0x2d844a7895b1466)) (q (w 0x38060f385bf0f6e 0x38362a28541027d 0x383e2ea820902dd 0x2b22edc5410bb5) (w 0x254451285c101b2 0x9143484e1390be 0x39463e6838c9c9f 0x176e2bd85db0ae9))) (q (q (w 0x3ae61b982db18b1 0x320e4378ab11905 0x19824edc25113b5 0x19fc14b87cb195e) (w 0x5a471e816a8cc3 0x3136626853082d7 0x30ea657c5292071 0x7c480c4c3b820a)) (q (w 0xc0c80281a29c7b 0x2a4c12382330e46 0x23ac4298a2b1e72 0x11e42da856111de) (w 0x14dc30085588607 0x3ba636e8f8e91d7 0x1c8437084792041 0x71c7824f098e46)))))) (q (q (q (q (q (w 0x14f403f8f1f8b0e 0xca45068f0f10c6 0x28363d984a50d62 0x2146390872310a1) (w 0x1c02787c5c314c1 0x1c845854f358ff6 0x353c4a887411562 0x236c45987fb0fa2)) (q (w 0x1ecc37084770a3e 0xd042d487fd0cda 0x16a43d98d369167 0x342429d8d9e91b7) (w 0x11dc40f882110a2 0x45c53e4f678e42 0x12946cf85890a76 0x3da431588509ed3))) (q (q (w 0x1d043088043126e 0x2c2c26387211ece 0x256413a8ab1118e 0x1f446a7894f12a2) (w 0x11dc23e88b30ff6 0x19b43d986e111b6 0xd041a284a50b52 0x44c3e785868c57)) (q (w 0x10e41088030086 0x34440218d0917a5 0x12942d487b30dc2 0x474407404388ee) (w 0x3c142c4853d1006 0x1f3e25285a90f66 0x16063c18581077d 0x16043828b890b0d)))) (q (q (q (w 0x1ac451980430f9e 0x2d7c50684a50f66 0x1b5c4a782751242 0x10e370866d0b52) (w 0x147c0e38f9711b9 0x10c26388190f9e 0x12942d48477141a 0x256446382751466)) (q (w 0x1b5c4a7892116be 0x1a2c33686e10f66 0xbfc36b89511562 0xd0431582470466) (w 0x1ff433686e1068a 0x344478f88188087 0x1a2c2608f590e46 0x248455888c70d62))) (q (q (w 0x253c4a8895904ea 0x16a433687b30dc2 0x16a43fe87d1094a 0x19b435883290466) (w 0x2d7c25286e10f66 0x231c4ac86d685ff 0x16a437082ff1606 0x1ecc69b8f4f094a)) (q (w 0x91c69b42ff8b52 0xbfe2d487b305fe 0x14ec52c85e11b3d 0x107c4e3434184ea) (w 0x131e0688df48983 0x3df22c0cd15138d 0x2c2c23985e18dde 0x1782315c5290d22))))) (q (q (q (q (w 0x149c4cd45e18a52 0x107e20f899a8a4f 0x25ba1b1c3631335 0xeea3e7c9a3001e) (w 0xa4c5964821900a 0x30444cd48b39f3a 0xc8619082de91b7 0x1a4a4b7c37915fd)) (q (w 0x414c33346939f9e 0x17542e787ce9347 0x70c0e08a068f9f 0x70e7f984ee8383) (w 0x274506cae30541 0x39b42988ecf0106 0x9744cd4b038ede 0x2d7e3df8d7e965b))) (q (q (w 0x266a608c67f0015 0x143c2774a439486 0x38dc75f85431a13 0x95612a899a9a23) (w 0x1b2a6bfc5cf1fb5 0x32f43a187c9095e 0x199431c8b109beb 0x1fb2767cf270ee2)) (q (w 0x20924b3c89f12ce 0x168c0a748258a52 0x1b344f74f1f8232 0x9dc36989df0cee) (w 0x1b8c4fc82810dce 0x3d3e2e486668d9b 0x2f7406f84a31a85 0x18942f484ef0386)))) (q (q (q (w 0x3c9c41286670bfa 0x31c44f385d51cfa 0x17a43334d438a52 0x175479388251ecf) (w 0x13bc73e8f698a52 0x16846a1837b0c46 0x35fc29489e718e2 0x1edc4be8a010ff2)) (q (w 0x213c36686e30cee 0xa0433b82770da6 0x188c0d384ee9a87 0xdec4c1841d070a) (w 0x36406989c71352 0x226c78f8ca30182 0x189447188f91036 0x50433b857f208e))) (q (q (w 0x238e4f3800f13a6 0x23e67c08a5f1e3d 0x260c52fc60f0385 0x17f447c80d31e3f) (w 0x3c4e98f2711c6 0x35fc29489e718e2 0x1b8c1548a010ff2 0x9dc369884f0d9a)) (q (w 0x277c6a182810cee 0x17e2154cff90dce 0x1b362e582090a82 0x97637c825d1849) (w 0x1c2a427c6f71c59 0x115216bc73b05ae 0x14a44d144558c76 0x1cee3d98b808e17))))))) (q (q (q (q (q (q (w 0x15ea02bc27700ad 0x266a05bc0bd016e 0x3b0c3b840bd94ce 0x266a471c33d068a) (w 0x173c49e48f9989e 0x9ac3758b46927b 0x268e3d58dd68dd7 0x334a133c2671335)) (q (w 0x2fec4cd4a678c76 0x14063968500968f 0x223c5ab4b818dd2 0x23345e14bfb8b6a) (w 0x14a43778f26919b 0x313e31a8662984b 0x1e92669c37914b1 0x25ca6a1cea5071e))) (q (q (w 0xe1c73049738ff6 0x5260a482b09aff 0x2484716c9d513f1 0x1edc43e894f1cc3) (w 0x1b745b74f758dba 0x1a2c3a38c089ef7 0x26a2604c473091a 0x15d43d580c1171e)) (q (w 0x3fa45888c091aae 0x18d450087fb13a6 0x411432f863b0c7a 0x17044ef85290b36) (w 0x32cc3be87ec9813 0x21c33380890c4a 0x274c80884371fd2 0x280461a87fb138e)))) (q (q (q (w 0x183430984ef1e7e 0x1edc4ef85291812 0x317433685c10b36 0x24a444d86dd0502) (w 0x27bc4ea892512d2 0x27e448a888510ca 0x25f47ba8f7b0b5a 0x36344f38e61129e)) (q (w 0x1b743db8e61129e 0x184c277477d92fa 0x1c1c7268b19124b 0x277c4f786f50926) (w 0x17042dc89e70f4e 0x1b743db8db69813 0x1b743db8bb49aaf 0x1df44be8c09176b))) (q (q (w 0x1fe03f88808efb 0xa0436e87b71fdd 0x21f436e8a089103 0x1edc4be88810efa) (w 0x3d7c72b477d8dba 0x277c72689e69103 0x344c5cc4a0993de 0x266a5ccc3e101f6)) (q (w 0x1f1450049139226 0x150425185951813 0x2a241f089d29b6f 0x1eac07d8579099e) (w 0x2ff44d444cf8962 0x28043e28595099e 0x36dc35b89291136 0x1df414086dd0f6e))))) (q (q (q (q (w 0x1fe45da87fd0b36 0x226c1dd44cf8a82 0x165614086b71252 0x90415880151521) (w 0x248c4fc886f1562 0xf0452a8d051252 0x5614086dd0f6e 0x5444b88d11c59)) (q (w 0x43c2ca84a71176 0x16ec36e87b7099e 0x16c44f38bb50b4a 0x22045b64015976a) (w 0x28042498ef91542 0x150458a87a713be 0x226c1e0810f13ce 0x2f7c72b44cf86e2))) (q (q (w 0x282450087c516da 0x19ac25189e713be 0x133c4948a690d6e 0x1df414086dd0f6e) (w 0x16942dd85b10b36 0x133e00a87f9176a 0x26a407d8e3713bd 0x5426789e70a82)) (q (w 0x16ec2d8859b0efa 0x2ed42d289ef176a 0x12946c986d6802b 0x16564e589df099f) (w 0x3b1c5488f611335 0x15457748818dba 0x271c440847309ba 0x226c55885291992)))) (q (q (q (w 0x185c494892313be 0x542e8828113aa 0x22063be80fb0f56 0x2804440859513f1) (w 0xa0436e87b70ff6 0x16564f784b3002a 0x1bd44718ead09c5 0x19b42ea852913f2)) (q (w 0x133c6ab806313be 0x1edc2ca89e70b42 0x543be82810dba 0x229a2cac9ef0966) (w 0x209437a8a250bfa 0x277c4a885d50a52 0x168429a84cf0fa2 0x16a46ab82b09103))) (q (q (w 0x41744ef82290066 0x174407d89cb03d2 0x1b743db888113ce 0xf844f784b30502) (w 0x542ca89d30efa 0x3ec019905c914f 0x168443789e70562 0x275411d80631252)) (q (w 0x266c45389f90cda 0x274c10483e119ee 0x1df414086dd0b2a 0x2ff22cac9ef002a) (w 0x229e4ea89291136 0x355c4e988e30565 0x138c2d088810066 0x27e479286f513ce)))))) (q (q (q (q (q (w 0x277c2ea8529114e 0x27bc2ca89a9099e 0x1df414086dd0f6e 0x3be2267c4b3002a) (w 0x16563d3879f1aa2 0x220629486f50ee1 0xf84453ccf71335 0x2d40b748e38412)) (q (w 0x3cfc27740b582da 0x1adc2518bdf1253 0x1b744e5c89711a2 0x199c2818b3d0f8a) (w 0xa043db863b0cc6 0x8241b884cf0b96 0x1aa24eac77d002a 0x29a43bc889512d2))) (q (q (w 0x1edc5fe889711a2 0x21c21b89c694ab 0x1644297812d1513 0x133c2e58a550cce) (w 0x128c3be80150412 0x2ff444b88d10d6e 0x29563db86dd0502 0x183411488e5062d)) (q (w 0x30ec25c89e70562 0x1b743e880150502 0x205429489df0f6e 0x199c3318a33129e) (w 0x164409683510412 0x29a43bc87ed0c4a 0x1adc251889512d2 0x1b74140889711a2)))) (q (q (q (w 0x1df400a85cb0f6e 0x29545a2899b099e 0x28045fe8893142e 0x36c7e244b993aa) (w 0x12e4202842d15fe 0xedc22e831f066a 0x19cc33a889f06e2 0x224c50b8b4507da)) (q (w 0x1fb43128591025a 0x25a4534877914aa 0x234435b84a3112a 0x27545008bfd112e) (w 0x172c3db86dd0502 0xfb6267877d002a 0x3d2c4f344b993a6 0x14343cd84550386))) (q (q (w 0x1adc25190010b1e 0x224c44b8a1711a2 0x1f1431d8f3f167a 0xfb425c87fb1402) (w 0xa0436e87b706e2 0x1df400a84cf0b96 0x33244e343ed9352 0xfb41f08b111cf2)) (q (w 0x54267863d0efa 0x82426785cb1b0e 0x277c22ac77d002a 0x19b403189e70b6a) (w 0x18c22a86cc80c7 0xfb400a84cf0d0a 0x33244e240638efa 0x2c445f18e790dea))))) (q (q (q (q (w 0x209433390110c6a 0xf8410485cb0a52 0x3a5c0878a4888ab 0xa8c1db8e790b2e) (w 0x292225cc3e10412 0x12e41b68b11025a 0x8242e582a308aa 0x543be806307c2)) (q (w 0x2c42031c3ed099e 0xacc019816d025a 0x4a0b6c3e1067a 0x2424401882b068e) (w 0x1fb45004013920e 0x5cc16a80130c5e 0xdac1f9817702ea 0x10ac4cd8983138e))) (q (q (w 0x11c473c84050852 0x1e043bc867502da 0x2054468896914d2 0x224c44b8895113e) (w 0x1edc10483e100c6 0x172c2bf82810dba 0xfb43be8015099e 0x4c73e8a008027)) (q (w 0x43c2518d1e8027 0x18e3e28aa10b1e 0x3a5c08781891251 0x1edc4e585030f8a) (w 0x199c28182810dba 0x1fdc19d90530cc6 0x4c31d8fb90f8a 0x543be84cf0b96)))) (q (q (q (w 0x1b743db89ca82db 0x198c33385030502 0x1f143fb833b20a6 0x133c2e580130c76) (w 0x1e6c59e80150efa 0x1edc0b6837900c6 0x1df42e582810dba 0x5426780130c76)) (q (w 0x561a386108027 0x26f4031ca9d0015 0x5b61f084291912 0x266a0c4c3e11ec9) (w 0x28cc5fe4315862a 0xca455f43ed929e 0xb8e171899a88ab 0xf9404281f31bd9))) (q (q (w 0xbae17582268973 0x34e2267caf10dad 0x28646c6450d8f42 0x18460828d150b2f) (w 0x7a2317c5cb0cc5 0x38242fc46b784c2 0x1f168068aba8efb 0x266a211c4231335)) (q (w 0x3124579482b9bc6 0x24a60638bb69213 0x129a4decc3d1d2d 0x39fc1dd86b50232) (w 0x8e411588011176 0x3a5a115c281134e 0x23466e8035117a 0x16e44de822b0562))))))))) (q (q (q (q (q (q (q (q (w 0x256c43789210026 0x1b746c6894f1466 0x3292046c7b70502 0x1cdc009422b8076) (w 0x10a6214899a8d6b 0x266a217c42f1335 0x9644cd4427884e 0xd7e1af899a84b3)) (q (w 0x266a134c2691335 0x94c4cd426584ca 0x936126899a84a7 0x266a187c30f1335) (w 0x1ca44cd47318e62 0x10ce17b84328e53 0x266a218c2f70861 0xc5c4cd431d863a))) (q (q (w 0x9be17b826e862f 0x266a03ac0751335 0xbdc17943198632 0xbbe17b82ee85e7) (w 0x1e2178c2f705e1 0xbdc03d407985ee 0x9b617b826c80f7 0x266a138c2f704e1)) (q (w 0xb9c4cd435b86b6 0x1ce039899a85cf 0x266a395c72b1335 0xba44cd43138626) (w 0x1f617b807c85d3 0x266a1a9c3531335 0xb844cd436586ca 0xc2e185899a85c3)))) (q (q (q (w 0x266a172c2e51335 0x2a644cd406f80de 0x269e569899a917b 0x266a4e2cadb1335) (w 0x2f044cd49cb975a 0x2956610899a93ab 0x266a1a8c3511335 0x34cc4cd4845908a)) (q (w 0x2a666c1899a94d3 0x266a550cda71335 0xbdc0c34ad39932 0x2b6e740899a830f) (w 0x266a472c8e51335 0x2ec44cd4af196ea 0xc46188899a96eb 0x266a520ca411335))) (q (q (w 0xbdc76a47338e66 0x2ec663c899a975b 0x266a56ec2f715b9 0x3f4c4cd4b8b9716) (w 0x2ede71d899a976b 0x266a5e0cf191335 0x19244cd454d8a9a 0xd3e1a7899a8c93)) (q (w 0x266a30cc6191335 0x23cc4cd48ff91fe 0x1fc63f8899a91e7 0x266a397c72f1335) (w 0x28d44cd47d38fa6 0x28c617b8a30946b 0x266a39ac2f70e69 0x2c244cd46a18d42))))) (q (q (q (q (w 0x3086691899a9613 0x266a63ccd191335 0x2f1c4cd4c9999ce 0x315662a899a978f) (w 0x266a10ac2151335 0xd744cd45f38be6 0x32966ef899a86bb 0x266a426c84d1335)) (q (w 0x359c4cd4cdd9de2 0x3226644899a99cf 0x266a67bcef31335 0x2b644cd4d059b8a) (w 0x34667ff899a95b3 0x266a68fce191335 0x2d444cd4d239df6 0xd861b0899a96a3))) (q (q (w 0x37ea699cfeb1335 0x3e7c4cd4d3985ee 0x1b3e367899a9aa3 0x6b2260c4c11335) (w 0x1eb44cd41ad85ee 0x6ae0d5899a85ef 0x266a3d6c8f71335 0x213c4cd425d84ba)) (q (w 0x5b60b6899a909f 0x15ca47bca311eb5 0xba2b9c50b0a1e 0x69c68f499b84a6) (w 0x310e08c8c429aaf 0x359e19a83310629 0x277a6c1c2651d49 0x15da6c3c9ef1c5e)))) (q (q (q (w 0x99400549e993d2 0x361c4be4d938712 0x360c1d94d879376 0x32947524d8391e6) (w 0x32963cd8daf19ba 0x369e13282531d49 0x99608182651b8d 0x36de47e8d830af5)) (q (w 0x35e24280d716c9 0x26bc4d9800f12e1 0x14e4065855a92e3 0x10263db8408935f) (w 0x26ce2b8802d1abd 0xc626afc6f71cb9 0xb3a6e2c00705ea 0x38f45c34a0d941a))) (q (q (w 0x2e1e3fb874d15de 0x25f251fc6df147d 0x9ec4c446038c06 0x17c05a4dc78506) (w 0x2ffc5384ddf800a 0x47608e83be94e3 0x308a538c41d14e1 0x283a5ffcabb0416)) (q (w 0x39643514a0f81b2 0x361e6c389949847 0x3cca6f1c3711375 0x12c45e24dfb86be) (w 0x198c3c38fe914c2 0x170c30686351a36 0x17fe29285fe94c3 0x29ce3a5829114e5)))))) (q (q (q (q (q (w 0x53270cc41f200d 0x3172089c1130186 0x31a63718c690502 0x38b61c480ef15e1) (w 0x2f6a71dc7431515 0x18d42ec4e59814a 0x30ba730c6690cca 0x3e42617c36907b2)) (q (w 0x11cc7734e799fda 0x3a062e18a650cd2 0x37aa489c2551225 0x3f843b54deb8186) (w 0x3db4191807e8ed7 0x2e4228ec51d148a 0x139c4994e97845a 0x13e462f80010e4a))) (q (q (w 0x9ec117853716ca 0x33846468c9b06fe 0x28944a7892112ae 0x19b44a88ab11e76) (w 0x13e68088b108003 0x21a499c52908e2 0x28944a782750c4e 0xdd4599462792a2)) (q (w 0xd0c74c4b65845a 0x2c3e1eb8b0e98bf 0x323413c83ef1051 0xfbe4a88ab1129e) (w 0x5ba414c5251a65 0x972646c0f7009a 0x1504566425d86b6 0x35445e3897a99c3)))) (q (q (q (w 0x3b0c48b4bc78f56 0x32962a18ca49d33 0x37da5a1cb4312f5 0x2b2c5cc4df78106) (w 0x124c3d385d301f6 0x27ae1c389ea9597 0x2e664e3823f1bf9 0x25f44f78fc7138d)) (q (w 0x80e10189829d5b 0x3b562e78c252085 0x383602f80811c19 0x23fc1f58c5512f5) (w 0x1ea46bf43eb8f56 0x16c406f8c849aff 0x5a40298b1e9dcf 0x260a58fd05302de))) (q (q (w 0x1b8480e4ef18c2a 0x3a42a28d2a9de7 0x287e3d38493143e 0x3eca695cf470859) (w 0x260a77cc9831d4a 0x391c33340f581ea 0x2d471a4e478cd2 0x7f44c14e3580a6)) (q (w 0x139e27388749df7 0x21d6335866d1ae5 0x15724c3c105130d 0x2802343c77f0d0e) (w 0x32d47234f19a026 0x1ea468983b09c8f 0x5e78480169e4b 0xe0c22087cd0d25))))) (q (q (q (q (w 0x124c38389128d27 0x15042e28e369e13 0x3d2e093816a9e77 0x3ec71b8ea71705) (w 0x3a9e2528cd49707 0x260a30cc6191aad 0x4044c14a5794ae 0x2bbc3fc8a008203)) (q (w 0x267e082899e9aaf 0x355e0fc8d5703f9 0x109c7b0c2e30f59 0x382e1ff8e0a9ecb) (w 0x2f9a1fecaef07fa 0x2f9e3c787a10042 0x1fe421dc43b1401 0x26a46ae89949eeb))) (q (q (w 0x10847058aba9abb 0xdc6ab80f113a6 0xff60788d5707fa 0x2a52fc19114bd) (w 0xe461c8839307fa 0x3c0c1fec44b1375 0x355e3fd8a011b1e 0x372c599885d1375)) (q (w 0x199c31d89ef0b42 0x7f629485d503fa 0x18ec33381dd08c5 0x25443e885a113de) (w 0x27fc4098a17115e 0xd1411b81fd1306 0x1fec5008105132a 0x7f629485d50826)))) (q (q (q (w 0x217636a87b31b2d 0x365e06984192055 0xf22705c0411885 0xf261f98dcd05aa) (w 0x25ba2f3c0d30bcd 0x8245f74f03913a 0x3fa432d8ce297df 0x3dee0698cea99c7)) (q (w 0x1db43b886fd0e85 0x1f427bec6570baa 0x28645ab4c8b9916 0x39ea7c7c0df1452) (w 0x291c2c04f938476 0x1b5436e8990948f 0x414c2e58dec9f2f 0x234e12388d29f3f))) (q (q (w 0x16d45128ab1002d 0xb6416d8a20802f 0x1dbc36182ce85b3 0x1bc429483cd00b2) (w 0x3f1e294876e859f 0x3c7636986d51e39 0x29aa7e9c6e11079 0x165c4784a6b8c72)) (q (w 0x23c62dc89e28b2f 0x1d2a4f1c6351ff5 0x3f6e3b8876d0dfa 0x404a7f0c74b0ed1) (w 0x18d43174fe78fc2 0xb7c0bb84e68c5f 0x274a273c3f307ea 0x3bc462d4feb8c06))))))) (q (q (q (q (q (q (w 0x13ba7f6c0c101a2 0x2ec09c45218a42 0xe6205dc1d70796 0xa6436441399fda) (w 0x1e9c3098b2a8797 0x18d453785fa9657 0x3fbe31e808694df 0x22f41ad8b4b0629)) (q (w 0x2d2e20e8bfe917b 0x3f027fdc6e713bd 0x17b42bd438b8716 0x266c6d385789f83) (w 0x188c7b484ee9337 0x14a463886770f52 0x16c7fe89e49b4f 0x172424784e30cd2))) (q (q (w 0x123e2948c25095a 0x27bc6c28a5d1f01 0x18843b885e106c6 0x260c06f85fd1cae) (w 0x17862948c7114be 0x36141b18ec31101 0x27bc7c088ef14c6 0x17842f486670b92)) (q (w 0x31c452f898301be 0x17f47fd8c250a52 0x7a22f0c6dd0da6 0x7a607d85d107c2) (w 0x3b92310c3330e39 0x29aa3b5ce6b0ed6 0x2fa52eccf50f22 0x342c4e881310bee)))) (q (q (q (w 0x15bc2578a5d0f96 0x21c31c86630b86 0x150c3068ecf0a5e 0x1d2c3a18fe91d0a) (w 0x2b5c24d903d0cee 0x15bc7a149d18f4e 0x15042fb85f1017e 0x1cac6914a5d826a)) (q (w 0x4344b08c348e57 0x2b5e6f8898294d7 0x37c63d583e111ed 0x2b2633d82571591) (w 0x32e2735c52d1dfd 0x18d43334eff9f2a 0xab46a24f438b92 0x36408c85a318c6))) (q (q (w 0x3142154c3710552 0x1162156cc3512c2 0x14bc3b844598bee 0x1b2a2d1cbdb08ce) (w 0x29c22fbc74b066e 0x6f44c1496187c2 0x11e42cf8944837b 0x25163ce8ff08b3f)) (q (w 0x150c2e8860d0aed 0x15dc63d8d8294e3 0x1e8c6c14c638f56 0x31343b34d458f56) (w 0xb6c1c08c7e989b 0xe064078a7d1006 0x29f6214835b0629 0x256c11b8a631a55))))) (q (q (q (q (w 0xdc43db87d11666 0x3446c24c7f880a 0x360e2dd904e9a57 0x28027b4c36917dd) (w 0x1e7c5954ff18c76 0x1bd458c84ef09be 0x1e9c38385cf0926 0x13cc27a86909ffb)) (q (w 0xaac5ce83b29fff 0x3044b24b9d8452 0x299c2574965821e 0x10944c14a679796) (w 0x403e2138982884b 0xc62809cdf92099 0x37e41cb5019949a 0x3e326fccfdd1f36))) (q (q (w 0x1b220f9cab303e6 0x3e3637486790e86 0x137e3d384eb09bd 0x3f7606981e70349) (w 0x21a3a4c749055d 0x19c802501b8c72 0x18620d0c1a1034a 0x3d8404341a58726)) (q (w 0x6ec58481c90bc6 0x26ac0d2800b00e6 0x1eb230cc3110c06 0x6ec0e485e38bc6) (w 0x6940058b0900e6 0xc4420286031356 0x260c209845f080e 0x1cc0dd8401082a)))) (q (q (q (w 0x180c4d581a50016 0x117c2038311080a 0x6ee20984151306 0x69400580730bc5) (w 0x260c20283111356 0x10540dd8ebd05d2 0x117c20386030a9e 0x2bbc22d41bb8826)) (q (w 0x2040be84490366 0x2c03981bb010a 0x101430189ab034a 0x104c22f84070622) (w 0x1eb20ddc4151306 0x2ec40be800b00e6 0x13ac27682e9176e 0xe442098311080a))) (q (q (w 0x101c20a89830376 0x3d9404341c988be 0x2f04277817d00ea 0xc4456081a713aa) (w 0x1ff452f417d8722 0x260c209840502fa 0x6ec22f8407082a 0x26ac51a417d8392)) (q (w 0x3d4c7de41a78622 0x27bc31d8f3f13c2 0x17042d689df0377 0x3a0c4c341c98b36) (w 0x2fe21c8c17d047e 0x217c3e889df0daa 0x28a41fe8580880f 0xd7c203895b14c6)))))) (q (q (q (q (q (w 0x4140e48391132a 0x34400789e702fa 0x7263fe87fb1402 0x26ec4ca84531635) (w 0x16b40388391080e 0x217c4ef85cf0376 0x72450d8a1712a2 0x4143fe87fb1402)) (q (w 0x34400789e702fa 0x306a0e4c9f903ca 0x18dc71e8a5511ca 0x14a44f090450c7e) (w 0x92a1c8c6150b9e 0x12c480089ef088e 0x277c42f894f0cda 0x239468c424b820a))) (q (q (w 0x298c062824b1fce 0x92411a895b132a 0x277c3f7885f047e 0x5f408283730722) (w 0x7244c1800f13ce 0x113471e424b806e 0x26ac68f800b1612 0x271c2138311034e)) (q (w 0x3c4f386150496 0x1ff401b81c91306 0x18f42c941a793f2 0x280209bc7cd026e) (w 0x26ec3fd824b8896 0x27e445589c705ba 0x2bf471e41a7834e 0x1b4c5008529208a)))) (q (q (q (w 0x1f443fd89df132a 0x285c4a8885f130e 0x279c30a8105034e 0x1ff40e48983001e) (w 0x6ec01b41a793f2 0x166c2e085ad13be 0x3c4f387fd034e 0x16fc7fe89de834f)) (q (w 0x69c00789e70b82 0x72631b8a008377 0x2a1c8c17d172d 0x109c4d58b09034a) (w 0xff44e341a58622 0x2804188cd15205e 0x3b6a1fec9830ff6 0x19dc5338fe709be))) (q (q (w 0xff450b895116aa 0x277c44389950dee 0x5f408287fd1ffa 0x3440d3800f13ce) (w 0x260c3fd8a0103ca 0x29044ca43fd8376 0x3ff44ef8ffb16aa 0x279c3d387d10ffa)) (q (w 0x298c1884407801e 0x28041fe840712b6 0x69c08289830ff6 0x8a46c843118376) (w 0x271c2398373161a 0x361c252844b098a 0x3b0c0be900113de 0x2564463895b14c6))))) (q (q (q (q (w 0x185408281bb080e 0x277c0208ffb0622 0x3ff425881410546 0xff600789e7034e) (w 0x109c0d282010c31 0x3c4f386150282 0xff406a8122834b 0x8a450089ef1d32)) (q (w 0x2c345d387fb0272 0x277c0d289c706e6 0x279c3d386851ffa 0x253c4908311001e) (w 0x101c4ad8a63018a 0x5f408281a70376 0x2e144fd41238ffa 0x35542c383290f06))) (q (q (w 0x1b6c0dd817d1d4e 0xe444a782751466 0x4145aa895b14c6 0x69c3fe8ffd13be) (w 0x4e6091800f13ce 0x45c1ce901308c5 0x22c409c8147028a 0x298c1c8817d018a)) (q (w 0x48c0828b5512b6 0x69c3fe8ffd13be 0x26ea08bc00f13ce 0x3fb47d98a291ca2) (w 0x18543d385410b86 0x131402081168273 0x231c09c89ef094a 0x1b6c4ad895914c6)))) (q (q (q (w 0x6ec0be810516aa 0x1ff47fe89df0622 0x45e00789e7034e 0x3ff408b8a67006d) (w 0x3c4f381a70ffa 0x4e65098a00822f 0x11cc24c81170ff6 0x45e00789e7034e)) (q (w 0x2f2c1b986db158d 0xdc3cd87a71f72 0x299425789df02fa 0xc4430a87a7022e) (w 0x279c0d387fd1ffa 0x1bdc3514037801e 0x3c8c33d8229132a 0x5f406089ab073a))) (q (q (w 0x3c4f381a70f4e 0x48e08b81230622 0x249c5c382291e2d 0x150c7828e570c4a) (w 0x48c2bd879f0a66 0x26ec13a8a630f8e 0x2d54267894f12b6 0xdc3fd8a0114ce)) (q (w 0x277c08b8a6513de 0xc443fe8ffd0c2a 0x279c08281a70f4e 0xd0c2314037801e) (w 0x48e71e8982822f 0x51e082889b1579 0x12ba0d2c0e91e95 0x69e1478d310afe)))))))) (q (q (q (q (q (q (q (w 0x3ada0ddc595143d 0x17446c543119432 0x194432a8d1c8687 0x1bf21c8c7950f0e) (w 0xff63b687671636 0x101e59c890d1f79 0x84a209c5c113bd 0x1ea44484213864e)) (q (w 0x10563d48e3e864f 0x300a213c42919cd 0x1f2c81144478f92 0x87e081821e8893) (w 0x37a2225cec3109d 0x107459044538f56 0x133e1c28ca488b7 0x35222c3c6790e55))) (q (q (w 0x5f46c745e39d4a 0x18663d58fb48c2b 0x1cba31bc78b1a99 0x16dc49f463b86be) (w 0x1cbe1ec8f728e57 0x2b623d6c7a91c85 0x1bdc731484f813e 0x22463748c70910f)) (q (w 0x3f42486c5d520a1 0x1f0408d493f8baa 0x26ae1b48f328237 0x3f2495c2611255) (w 0x4ac4c940fd8dee 0x1bae33b86ea8257 0x27aa4eac3e31919 0x1e9c78449eb8f52)))) (q (q (q (w 0x284e2e98b8293f7 0x28da50cc25914f9 0x1eac5cd4a1b8fce 0x288e2a28a22943f) (w 0x3c1251ac7b316a9 0x17045ad4a378f6a 0xee63bb83b894bf 0x40b23bbc545203d)) (q (w 0x1bdc1664a678f2e 0x29f63d18c94859b 0x28a466c4411199 0x1eac0b640a387b6) (w 0x1c2e2ea870a82db 0xb5a55ec6771701 0xf5c34942d78ce6 0x1a4e3d58db68ce7))) (q (q (w 0x472560c3dd163d 0x1ef451f411d8f82 0xaa63e082a8947f 0xef23e0cd771f95) (w 0x18147ee4ac786f2 0x27ce70489f295b3 0x92577c6d91d8d 0x1edc6ce40258036)) (q (w 0x17062e08bf695fb 0x86a584c6e71a75 0x1efc540421b8dd2 0x2a063de8d4e8f7f) (w 0x384a586c7bd19a9 0x4c412d4b1f820a 0x10e1a480428263 0x5212dc1a71165))))) (q (q (q (q (w 0x16b42044015864a 0x69600281a4864b 0x3e2a176c68105d9 0x16d405643498f52) (w 0x10262d98460815b 0x308a1a0c7bd0681 0x1d7472344618f52 0x1d762dc8d968d03)) (q (w 0x3d8a1c7c38f14b9 0x1ef438048b38ba6 0x297636f8c3c8e03 0x2672496c7ab1259) (w 0x1ef479a499d8822 0x2c863738b248f7b 0xf124c0c4111301 0x414c31343c588ca))) (q (q (w 0xdfe1bf83ee8c4f 0xc0a1e4c4110791 0x171453643038822 0x1f1e3e38a0087df) (w 0x28023efc7df1401 0x1f0c50047e18fc2 0x1fd63fa8a008f87 0x2802536ccb51401)) (q (w 0x1d3450047458e8a 0x1fce3f98a008e9b 0x2802220c4411401 0x190450047538ea6) (w 0x11462288a008c83 0x2802221c4431401 0x113c5004445888a 0x11362268a00889f)))) (q (q (q (w 0x28023a8c7511401 0x18fc500474f8e9e 0x1fde3fb8a008c7f 0x115a323c7e90c8d) (w 0x1fa43aa44578fd2 0x190e3f486428eab 0x260a22ec7e908b9 0x6044c1417f82fe)) (q (w 0x5ee0bd89828303 0x260a0d4c1a91305 0x1d44c141838306 0x3ce079898280eb) (w 0x260a075c0eb1305 0x3944c140ed81da 0x10ae215898281cb 0x260a210c4211305))) (q (q (w 0x7e44c141fb83f6 0x7fe0ff898283f3 0x260a0d7c1af1305 0x3c44c140ff81fe) (w 0x1b6036898281e3 0x260a039c0731305 0x183c4c1406f80de 0x80610089828c1f)) (q (w 0x260a0f8c1f11305 0x6dc4c1442f885e 0x6d60da8982836f 0x260a0dcc1b91305) (w 0x64408441b38366 0x6360c8818c8213 0x1da0c5c1910315 0x64403d40778322)))))) (q (q (q (q (q (w 0x1f60c8807c80f7 0x41a085c1910215 0x64421941078322 0x8360c8820c8867) (w 0x10c230fc1910c3d 0x2ebc24641918322 0x197c0e781c91636 0x10c629490450df6)) (q (w 0x3d14331874d156d 0x1fa63c487870fee 0x2a024c1c74d010d 0x280639b8a6d0cda) (w 0x34ca54dca9b0ab1 0x2c6c7ea4ab78e52 0x8043078664964b 0x3d140f880869673))) (q (q (w 0x18fc0434b558cc6 0xd741488e6896b7 0xd3e1148245069e 0x1fdc3688ff1095d) (w 0x5ba1aec67d0e9e 0x2d72027c04f01e2 0x16de2db804119b6 0x15ce2a085731a35)) (q (w 0x15d25aec5ab1775 0x2a9a5c0c0f51de2 0x28b46d44aa78c1a 0x3d45ec4a2d847e) (w 0x3d477885769707 0x1bbc7944b878ba2 0x2e6e03781b8972f 0x30247f883ef1295)))) (q (q (q (w 0x386a5d7c5410b86 0x1bbc4564bb194da 0x2ede04b8530915b 0x63a5a9c6f116a5) (w 0x63e0d9831d04e6 0x9ce1f281fb08e1 0x11dc4184bbb86d2 0x181e391860700d2)) (q (w 0x24e01f83470125 0x138a111c67f0445 0x3f82418c4db1bb6 0x6140924bc186b2) (w 0x7640e8412589de 0x11e411d8810830b 0x88c2b48ea883a3 0x270a5e5c3870f56))) (q (q (w 0x28941de8379137e 0x1f444a789511466 0x26ec1f087af183a 0x80c2158ff108e2) (w 0x2f2c4f38bf50c36 0x2c44772829b09de 0x10ec22284430bd2 0x1f0c2fe82770fee)) (q (w 0x1bbc37486d314da 0x26fe3ef84ee8f5f 0x2c423d7c1390f5d 0x1ebc60989c3888a) (w 0x2f2c30d47af94da 0x17a43288ee50536 0x1dbc09c87f70886 0x29b43d789c31826))))) (q (q (q (q (w 0x268c32147af8f86 0xe1c33f86510c36 0x186c2158a568c87 0x11e454b461b8c3e) (w 0x27e44ef86e10b6a 0x6cc29980c10f76 0x26ec0eb81d31296 0x268c4f38bf50856)) (q (w 0x195c257808700f2 0x186c294865b0a5e 0x1b1c39387290c86 0xa541c3821909de) (w 0x1da43d780070cfe 0x1eba30dcd790ede 0x164c80146438ff2 0x117414d81d70cfe))) (q (q (w 0x14bc32b8abb066e 0x17a42f586430a52 0x186e3b787af0c36 0x277c4e38e0b13dd) (w 0x4052321c95d12fa 0x1af43608abb06da 0x1c9c51887288cff 0x1764778818b09de)) (q (w 0x191c59886670766 0x204297820b0bde 0x10742878abb0806 0xb9c6bf8e928317) (w 0x2a5235ec00b020e 0x26544fc89ef0dc6 0x2fc76180c10d83 0xc2c0524a57830e)))) (q (q (q (w 0x1af4003804b05e2 0x199c09e85d914ae 0x11ac23684390a5e 0x100c55d89e7086e) (w 0x17bc2f5860d0c1e 0x10d427785e90bda 0x2ffc1ef8961070a 0x12e28785fd083a)) (q (w 0x6a43b784d90149 0x2aec4348bf508d6 0xe1402584ed0e1a 0x195c32c850f083a) (w 0x117209ec3e10bb2 0x36320d4c0830102 0x27bc3718def1472 0x27e44be8995138e))) (q (q (w 0x26ec27787270f76 0x3e02178c50f0c1e 0x27bc0698def1a7e 0xc2e4be89bb138e) (w 0xf7c1e985fd05e2 0x4f4333440387c2 0x3fa421c852f0c8e 0x12c27684371576)) (q (w 0xeaa09ec9e70806 0x76c38580f3198a 0xd6458882f10807 0x279c101847106d2) (w 0xbc609e8eff1696 0x2d3c005802b1989 0xda4042870b153a 0x2aa43d481cd08e2))))))) (q (q (q (q (q (q (w 0x1d8439a830b0cb3 0x279c0e68471114e 0xc2a35eceff1696 0x1af458884710c3a) (w 0x17f42a78bf50bd2 0x187677f8b4b0a1e 0x139629486ef09c9 0x1dba35ec42b1dfd)) (q (w 0x10f4233852f0eaa 0x100c588486997b6 0x824215847106b2 0x27ac14e800a8807) (w 0x17ac39a8f19082a 0x38aa52bc7c70bda 0x3b2a598c7a90cee 0x29434a866702ba))) (q (q (w 0x2f6c23388690a5e 0x2cc43d48df30412 0x1cd452b841500fa 0x100c5fa84ed0bda) (w 0x26a434ac50f11c6 0x4bc323844097b3 0x2fd40d7816903b2 0x143c5ec85e90c9e)) (q (w 0x2a5eccdf30412 0x2d0449d84b1052e 0x191c49f8f0d16d6 0x14bc525818d0cce) (w 0x11045ed843f086a 0x3bc4525c5d10412 0x199a5b5cbd90c1a 0x2fd42e885410c8e)))) (q (q (q (w 0x10fc29789a90806 0x2dac2f5844117b6 0x292a5b5c2090a1e 0x3c840d78bf50ad2) (w 0x199c2f486471b36 0x11045ed843f0a5e 0x2fd2525cdf30412 0x199c2f481d91c66)) (q (w 0x1f1c3fb4bd98412 0x1bc414982c897ef 0xb44297805c97f3 0x3c642774c038ede) (w 0x76c6834c1b8272 0x1bc43e187f70ca2 0x5942e5813e983b 0x134163802b02de))) (q (q (w 0x26cc66c4c23800a 0x30f62ea8059182e 0x2a1637d85291509 0x10ac5fa80fb0ef9) (w 0x111422180868efb 0x1df42e88bf498e3 0x1df67b482090856 0x1eac7048f371ac9)) (q (w 0x10ac2384c8d81f6 0x17643334c958406 0x31c46048fe90a5e 0x962652c7f70886) (w 0x3f9265ac2611d26 0x17447454cd59a02 0x339e0298c7099b7 0x341e19d8755141a))))) (q (q (q (q (w 0x335268ccfe9114d 0x379c7ad804d19b6 0x2fd266ac7a905a2 0x3ec079815d1ece) (w 0x19b473f89b699b7 0x253c51989210d66 0x115c5368fa10fa2 0x1d6439b86670b36)) (q (w 0x193c0ec82ba88af 0x3e7c6d789b508ae 0x14c0438cdb0756 0x143c65a89a7176a) (w 0x3b0c3ac870d0eae 0xaee13b905311c6 0xaec14f8e7d14d9 0x4c4dd42bb91c6))) (q (q (w 0x1c044c64457932a 0x26da380c991131e 0x1c0400989b11526 0x264c3e889511562) (w 0x279c4da8e7d14da 0x166c2e885cb0baa 0x1fec53647018e6e 0x199c2f484ee931f)) (q (w 0x143c38f8701134f 0x238c76187590e1a 0x26c665a82c88e03 0x143c82982bb0e02) (w 0xaee3ad870d0eae 0xce43a589b108ad 0x1d5c39b850f0576 0x1d2a15dc75b0e1a)))) (q (q (q (w 0x3faa380c73708ae 0x34644dbc4ef0c1a 0x1c342878701176b 0xce45da47018576) (w 0x143c15d87011362 0xaee3ad870d0eae 0x1c06386850f136d 0x277a4d3c59b134d)) (q (w 0x1c2c4a889b79d1a 0x239436a85e90fa2 0x414c3d989a713f2 0x279c3fd874d14da) (w 0x1d64386850f0e3e 0x2ed64e98ec30e02 0x1eac5bf830f1d41 0xe0c3808bb501f6))) (q (q (w 0x10a477f4b7f8576 0xaee15d8b7f176b 0x1c343ab8cb519a9 0x115c5364b7f8eb6) (w 0x336e73e83b70e6e 0x336c73e8a571375 0xaec7498b7f17ea 0x3c7c2a7850f0e1a)) (q (w 0x2f9c7f24a578e1a 0x3044fb8cc502ca 0x3fec4f781d7152a 0x115c536867708ba) (w 0x17a4333870b0b96 0x26545fa833b16d6 0x295c5a58c950412 0x1cdc1ca85fd0a9e)))))) (q (q (q (q (q (w 0x1ea43ac875b0eae 0x1c3415d8e9316fe 0x3ef44f349f78a1e 0x27de386850f13ee) (w 0x1c3452bc50f1f79 0x2c12b8f7096d7 0x115a083c7a9020e 0x1d3453682a11d12)) (q (w 0xaec74987370882 0x1d525bfc70d0a1e 0x1f241854be78676 0x2f9c33b8b310a96) (w 0x3a4c2fe8b7f0f52 0x17ac2f689e70576 0x27dc5b584ef0c1e 0x245a5850f0e1a))) (q (q (w 0x41c0038b7e8013 0x2dac277860f0012 0x143c15d8e9313ee 0x2bcc4774b7f8e1a) (w 0x34c4ca85611ff6 0x26ec4ef897d0d5e 0x2f5c37584730046 0x3fa43aa89a71662)) (q (w 0x279c3d487590bfa 0x9ac00685eb0bda 0x13bc3078009020e 0x3a4c4fb8b6b0eb6) (w 0x2dfc386850f0576 0x3c4e940098676 0x247f542bb92e6 0x263a004c9f716d6)))) (q (q (q (w 0xf5c1f189d308ae 0x1c0600487370e02 0x1cac4fc8af31d85 0x256c4a88a25015a) (w 0x3d0c4ef8ffb184e 0x279c09e89a701a6 0x183c3db8a6d1e4e 0x26ec22b89950c1a)) (q (w 0x1c7c2fe897d09de 0x1c343ab87370a1e 0xf841ef83d30eb2 0x3962004c0090e02) (w 0xa643b0875f1fd2 0x41742578a7b1646 0x2c010802709ca 0x15142b186610762))) (q (q (w 0x38ac4d185690ace 0x241e983830f96 0x295c38787110f56 0x9e4ae87d08043) (w 0xcdc14d8ee51795 0x1c445918ced0de2 0x217a2b1c02114ae 0x27e44ef823b1572)) (q (w 0x11cc330c97d132a 0x1eec00581030af2 0x15046eb89bb070e 0x12bc1ae85c30d9a) (w 0x1b4c37786f10d7e 0x1c4439387ab0e3e 0x8452b870f0e52 0x368430d46bf8ac6))))) (q (q (q (w 0x1c041ef8af88e03 0x2c0818ebb1e6e 0x12bc2e185410446 0x22cc02d47578f56) (w 0x88c2b384e500b7 0x199c38089e5000e 0x14a46128a850b9e 0x158c35f86c90eae)) (q (w 0x1eac30680090a1e 0x295c38787110e4e 0x16c27145638042 0x14a42e789e50cce) (w 0x190c4ca405b8c1a 0x17e4060818b1376 0x1e543cb87ab1c0a 0xecc23783b08317))) (q (w 0x62c32b856d0ede 0x86414a8fe900b6 0x1c9c3d58009000e 0x8452b87130e22) (w 0x1b143e187c90f2e 0x317 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,513166082437292778762465653930821398372387),(1,220454363217924),(4,1076490617901981792),(7,5704785945),(9,60480052191273),(10,38085258972453684080091166),(11,126034243351505880654127133),(13,106115154387097),(14,257522057164194992526507319301),(16,586850379631986229309900374112),(18,529896673720650313291829190789),(19,13872915423711204393064),(23,108312969625746),(27,4362510361),(28,22064925534484117701410825),(33,31133566489232894696235053),(37,586854308936142463124207214688),(39,65289410679057909309022236),(43,70125113921492577529503783),(45,315818760746665409717548455918493420781664),(49,73751596286481078164856964),(53,3726625148993857298457),(54,79724056453148),(55,79724055724060),(56,217903743264660562530653118484),(57,77524495597596),(58,112709404557340),(59,918813498284212253),(60,918813498284212269),(61,918813498283499549),(62,918811848412078109),(63,2361403943108284235792),(69,107598382910851810973097989),(70,3800412115392084123673),(72,589409937000352311808978711283472214949905),(73,129660873150806793201623057),(79,1450145),(81,7416460415725697441888),(86,102763048585289166102274068),(89,15237393441090730926099),(90,7969822190145161552008),(91,9003002016999425663123),(92,117659959255191),(93,12013731991),(94,8560320677880999845932),(98,1387141674135920659),(107,7221379649562506678158899602989061),(109,14648101936199520034845),(114,84122639949852),(117,99515802738716),(118,117107988783132),(120,84122639835164),(121,99516071190556),(122,117108257234972),(126,1031424931324518553),(127,117107988668444),(128,117110136283164),(130,974901),(131,567040617850360795480410062877),(132,954862087250812957),(133,7822230217109191819293),(134,11363649245956488470569),(137,84628054391811776824156179),(139,11806208974138395402272),(141,12617996333166656675859),(142,1396163716932059167),(143,16321753078515690612342788),(144,14462634679850527547410),(145,95668316930076),(146,70729687520766035332595859),(149,900820541056557159),(152,9113515829011533693075),(155,7969961829223414095968),(156,16845996158),(157,609131183648982553635815882901),(158,4807478310248163666723362720178272),(161,124828933210828237672472661),(163,238047958835238),(164,732891938611960216696983330839),(165,148568824826174063128862687240),(170,100066363891861),(171,2743285699111548520257579277003388536124285077),(173,60453412270721807450022025),(181,534850550051423518200377278596),(182,959372835649953836),(189,87421577486364),(190,4362575925),(191,102814740275228),(192,120406926319644),(193,120409073868828),(194,9224362949183414722711),(195,986391685037711405),(196,1031430430157873305),(197,2754464658254467825348785904020469258040164448),(198,981886983952621597),(199,176616994671336776666936687901183828524805379934486556),(200,864795044786577437),(202,102761941677051503249170459),(208,386578382959300113187698798991781612724244),(210,534854479650705150191821070483),(211,8449509606301105332326),(212,102266796384383),(213,70124486732194070666453036),(214,4381515513062185247146311508820013),(215,121508719665180),(216,990910676015915104),(217,6936696432327499284508),(218,8117288053044910587932),(219,8117414157133414563868),(220,8117414157133414498332),(221,1031441426146467993),(222,8117414157133011845148),(224,103374594954741094015049759),(225,1053963823470084124),(226,100615448084504),(228,122610244370528),(229,7969822189595405746312),(232,257522056795314169642081394708),(234,122608030015634),(239,84628054247696038992486420),(244,69218862355207165412843616),(246,84628386437713650757320721),(247,29016581061176261829951504),(248,88521357131804),(249,534855083855360537176006926472),(250,88521357598816),(251,106113677910112),(252,88520954880028),(253,106113677860892),(254,4077180324432435598404958967734317),(255,106113677795356),(256,88520417607708),(257,106113677393948),(259,88520954880096),(260,106113677860960),(261,106113677795424),(262,7084274890716094791709),(265,1324114368425951271),(266,8449568168489088360492),(267,130869835760325128897200163),(269,73753145997634154232348774),(270,8117540276066869051488),(271,959367338091946117),(273,75566940622992357526364262),(274,9224480056517621768355),(277,89464347776934416151158801),(293,12550856830),(294,92919806844972),(297,99516876611628),(298,125905155678252),(300,99517145063468),(301,73752924506099231457878118),(302,8449514115398290841644),(306,65289853477492267045396524),(307,125906229436460),(308,125905155432492),(310,6641584561993418833965),(311,1026919682362613805),(312,8412471993069535789101),(313,7121289985950198472732),(314,3383639),(324,99516675170332),(326,92919941062758),(327,100616656592982),(328,96218610196582),(329,100616656707686),(330,96218475946086),(331,100616522457190),(332,100617059360870),(334,74355690229874573739974759),(335,819750800968704103),(336,819750800901554279),(339,402911604487639949898563575517626958413828),(340,31737512881189049751379993),(342,38386530984999625062400029),(347,33549683922831348083081220),(349,105563317854293),(351,7859137233649222844564),(353,576942928943622281823312289932),(358,8449424030210529992807),(359,60755311630180694562226272),(363,126941712551537639015440429),(364,27203635112165480195047428),(366,11363649248705267540013),(368,96218744381484),(369,102816082649132),(370,129204361715756),(371,102815814148140),(372,129205167022124),(373,71032730632417732812112035),(374,5071186779642752109867098759782503),(375,837765199679471661),(376,39382862317552956757811298202582515740),(377,1053944579064422445),(379,574467049492303872373780381740),(383,31133566489232894897692717),(385,17614360282431007803802349858273337364),(386,12913288357932669026327),(387,1697904891965882393),(388,742796666782169733297973993489),(389,529894558580054297712249184285),(390,6493974569610130817120),(391,130304812818476),(392,13909092758696585568276),(393,130304812621868),(394,6936768498718703976492),(395,8707709976289287110700),(396,8707655929794820931628),(397,824258248953741414),(398,8707709976288884260908),(400,10994736876432382058530),(402,468422193693736985),(403,1031424932129874068),(405,15975375790182915981350),(406,1414163272302936090),(409,100067035119783),(416,1022569605905550898165438816306),(417,8117526766917120106592),(420,4706086072897311371058759033307300),(423,4705974641064590297249124884848677),(424,106114751643692),(425,11879702572),(426,65288783422201560281784416),(429,106114751733804),(430,619044377251466962980691558496),(431,11879653420),(432,869297544768520236),(433,12953460780),(434,11879456812),(437,1414184712846925850),(443,9261296970277437530260),(445,16442490932),(447,4203851100482221824176357747898525441899913237),(448,28683330100590361112347419116522316636333254246404),(453,74357940935341590908985527),(454,75566940623002805772673187),(455,4990076945549871640387038838448275),(456,611611296406903128170872504416),(469,846777897163456660),(474,69217792367483099657945190),(476,108202698242185890940477463),(477,170427993604118),(481,31133566345105061095743524),(482,421986028052822936972904207756153200238642),(484,6368978704955548536533258097369104),(485,74357719601438150637248614),(486,905332388095271008),(487,38085074460002242498494494),(501,4320628671379120338306127640068140),(502,1697913688058929193),(503,9076798001594171465878),(504,12282224766),(507,12282224705),(508,130857253314761),(509,11585104749883421966362),(510,71939794157208304476209255),(513,58337460013468884593803292),(515,9261319486076550807648),(516,1032472521720003615055436611609),(521,13422501913),(522,1031424932129742981),(525,14610109570293113913372),(527,106115557187628),(528,106115557187612),(529,8707705475438841454636),(530,103916399665180),(531,869294244153565228),(532,106115557138476),(533,106115557138460),(534,106115556016156),(535,103915995889692),(536,4807475834972584935293668211802208),(537,851282596234371101),(541,12953542782),(544,12953510014),(545,12953444478),(546,12953313406),(547,968384431072108646),(548,129204898570342),(549,135805055344684),(550,12550791294),(551,12550660222),(552,12282355838),(553,990910129817165977),(554,1396176911071617071),(555,100066833317991),(556,609140252142318295131740078227),(557,1031430430090764457),(558,837769597927276671),(560,4706086072897495897044092261384356),(576,102762089264516544027893765),(579,484580203336479633740105084101842656444420),(582,1053962173867958469),(583,4706086069572359507212711395901536),(584,8449433037409784758374),(592,125358554259597),(596,215511124738119),(598,118210990497894),(600,13423403111),(601,14362927207),(604,65289927228429318027944084),(605,1044956624216236208),(608,106115556130860),(611,11363649242107526488089),(613,465546823864372793967988000721574549979223),(615,959382731657486380),(618,74356907723997784650727572),(623,1044961022799683789),(624,8449568162991865798759),(626,7969898771128894931040),(627,427414925729758033086172967957571888758813),(632,11363464595622852796441),(635,12544182333624451440660),(636,7969961828124573704288),(637,26599578012717786016718868),(639,126941195970631135958433804),(640,9003083092240293970125),(646,8375637053915691892838),(654,49183403438341793131292977990675447833),(656,1053962173599522912),(658,14027432032),(659,127557107327020),(660,14027399264),(661,114912455172192),(663,14026940512),(664,941364485729419361),(671,27204004159657835187290116),(677,75566940623001157109194899),(678,1031441426146467884),(681,107598235323379625314517013),(682,31133566498246690349686825),(683,217895582830901704302031716372),(687,7221379649562506696173298448048133),(689,4990059612877942910519231856296032),(690,69219120699707185345888404),(697,604186376438783949220636958920),(698,990910679573102740),(702,10330559516384881221640),(704,1387210943368503321),(705,465525886129820184426455963180520165285892),(707,1058471820808724524),(712,999917878962077846),(714,1031449123533430937),(715,35667148984237849472958489),(718,12544222867120810532893),(719,302088503152122026567689191444),(721,8707908144020015472736),(723,84628386433234242399084569),(727,3726679198787327926308),(731,84627943648301887720202260),(734,84628386370166254490329113),(736,32644723700693638750437401),(737,119311441764448),(740,119311441666144),(741,119311441272928),(743,119311307448416),(744,119311307055200),(746,119310501748832),(747,7221072669752793914038463840911396),(749,604181237950558181843465830497),(752,4645219032813786020883967240478761),(753,8117540287061851127940),(755,1022641234502095135462077472793),(760,9076897086833958805682),(761,7121289990349184565292),(763,127556637810790),(764,4624924244112600568754731773853849),(767,1044961021390094432),(769,14228324417),(771,1052279562348547183656856559645),(773,237712598388855278441920086020),(774,121510733455456),(775,121510732496924),(776,3837305605739063255065),(777,121510330736736),(778,1387144423049437220),(779,463926292795432998),(780,8117540287063797440674),(781,22838706398942142767107824462420119951870835089510),(782,322624408105346778527192461954233657892893),(783,995415378107310109),(784,619041959436878880845826687143),(785,1099004218328064201),(787,513179209902563516877869396443401156223061),(789,881478295150072605618696093732),(791,8117553798958835507296),(794,122610245099616),(795,8375812720143709413478),(796,122610244640864),(797,125908041408556),(798,122609976205408),(799,122606217838688),(800,122610245099646),(802,1004422578033639521),(803,1004422578033639551),(804,125907236102188),(807,122610379333728),(808,122610379268192),(809,122610378874976),(810,122610110832736),(811,121510599204960),(812,315820090157230114235808943466048820289632),(813,121510061940832),(814,119311038685280),(815,999920078052524128),(816,4624884616428787774266902621749293),(817,999920078052130912),(818,999920077515260000),(819,999917878492004448),(820,990910679237263456),(825,7933005281335363149977),(827,15369789542),(830,15772442726),(831,9113560869956146217056),(832,591805766677361621685525856352),(833,89464348029142593159110664),(835,102762568938416952952135700),(838,13208332681419566948390),(841,66498779274588898083373100),(842,2642940513491928410014967194939975795461005408),(848,8449509609049883983916),(851,1062977070777794724),(852,14094316844858177667182),(853,1071984266475348105),(854,1031442519617773607),(855,8449437547608025669768),(858,131398552182825),(859,69218973125745250625986708),(860,8449568162992671047782),(861,131407277252710),(862,869295345543938076),(864,8412679160296964268052),(865,131404995551334),(866,135803042062438),(867,9076870068534930620518),(868,9076870068534930358374),(869,1071984267951915110),(870,564565645536151493112904228960),(871,7416419872882415575084),(872,9076870065234516426854),(875,206715098947657),(882,51509978307092269850572739081467461636),(884,15638241382),(885,9003042542797995417702),(886,128108473950310),(887,15638012006),(888,15637749862),(889,60755311598653848641806438),(894,1049464070926041191),(896,22838706398942142767107824462420119947472721428582),(897,52174673558427725714595725385543155735),(898,15237542090670196015154),(899,1031444725486919776),(901,999909629873037408),(909,609140252474319156062939545763),(916,15906725932),(917,12544200348022356516869),(919,8449478081104519176294),(920,15906480172),(921,8560320691627646812204),(922,130307430506541),(925,1612349146651205702),(929,16040943718),(930,16040943742),(932,267426484283500693791774654500),(933,16040452198),(934,16040452222),(935,131407411134566),(936,131407411535998),(937,131403384602726),(938,1076488965479981159),(942,292185284737243469905697939481),(949,39549320097733549837842482221934747745),(955,68916889244805178124820576),(958,310374242977349870565091449926231679770720),(962,12581228962302216781874),(972,534854781291855219797137703048),(982,8449455562006669238405),(983,547227834750364574096108273766),(990,7646725943238417602669485000040513),(991,31132533345454080179601433),(992,8412683682045311631456),(993,16576921702),(994,767581161927278360864053469188),(995,16577388670),(996,16577650790),(997,16577388646),(999,8006792250477536354356),(1001,55617339971801877559967788),(1003,841837614647162787488694763540),(1005,5071211541165059937815837818896562),(1007,16846250110),(1008,16846119038),(1009,31434764804860238193000473),(1012,9039904516195732144224),(1015,30528070440149266311970841),(1016,7859155248047396642860),(1017,16577716350),(1018,16040845438),(1019,1126035162746568830),(1023,881506399244266231986502672420),(1024,216056316706820),(1025,218255339962372),(1026,16624242828372074685399044),(1027,126033025614159698469126149),(1028,3911142140323983622172),(1029,224852409729028),(1030,224853215133712),(1031,217706389553168),(1032,31435797948646748888268820),(1033,3449141),(1034,3481897),(1035,3514653),(1036,3542139695506580029456),(1037,3547417),(1040,767539448599723605717449572356),(1041,47189459978138878384724701075998933008),(1042,990902431893364832),(1043,215507366297616),(1044,8781713141308351840300),(1045,869297544768987180),(1046,126034501605920164077404172),(1047,487303957775044286251988678992109318160400),(1048,574473094970082798742581878982),(1049,14499546213186808733714),(1051,15237406969484752117785),(1052,3252503),(1053,126033911292098154500366356),(1054,1693418338057379913),(1056,130870020457456594485321764),(1057,3514649),(1058,8449478081654275063852),(1059,7971828803990444490275611287429138),(1061,427409608209262990929310593521936714842128),(1062,1031423831812890668),(1063,1062952877159620652),(1064,1769974583719051309),(1065,3547421),(1066,25692736069540179337207812),(1067,130568489947322884614144026),(1068,130568490019389275818967082),(1069,15385134061506068627506),(1070,486445391383560228),(1071,1693418337855938585),(1072,3252519),(1076,579426063204390110540220653664),(1077,3088681),(1079,3547433),(1080,3186987),(1082,891813342875525219),(1084,3481901),(1085,3547437),(1086,1693418338057461785),(1087,14610042008051426533401),(1088,1062975419631140960),(1089,3350833),(1091,1099007517064077481),(1092,228706338275416),(1095,113944653095951862753304596),(1096,129207985897574),(1098,3449143),(1101,3547447),(1102,3383611),(1103,3416379),(1105,40546261367083156262927631633467203680),(1106,3547451),(1107,869295895300276268),(1108,950371684984594581),(1109,1387164214527172653),(1110,1071967224045117542),(1112,3547457),(1114,3837377677628094578708),(1115,3219781),(1118,38883833847283970555225795140625956908),(1120,905316444572622988),(1122,180877582467160),(1123,3514697),(1125,1062977070777671843),(1126,110513872101545),(1127,89464347790447414392070149),(1128,3481959),(1129,4021845121112090124306),(1130,3514711),(1131,3285359),(1132,8215217717723365528774725096161300),(1133,1044961020786016300),(1136,29017208385583305726230532),(1137,869294244153262124),(1138,15906586668),(1139,1535775305380569113),(1140,292185284737256998297772924948),(1141,12544195846072802246685),(1142,3514709),(1144,117661971980313),(1145,9002857884216949112876),(1147,604183654732200671040645521453),(1148,8671001156069300281388),(1149,170427993726998),(1150,990909029164671124),(1151,4949383369092322121448491356160044),(1152,84628054382809525573066757),(1153,604172774547398091968487817364),(1156,4828678943751653043220439213687511945685704724),(1157,4320608862524291282464005604655240),(1158,999909628463685728),(1159,3837359664329901973529),(1160,3514721),(1161,9003042552144851132460),(1163,1099008066819752038),(1164,3449189),(1165,89464311009550906924777497),(1168,3383655),(1170,1053963823471042656),(1171,8707894651364685938852),(1172,84628054382817221684649992),(1173,8449514108801690968217),(1174,39383004309275765649627078342993133716),(1177,534855084150548980800326729824),(1178,218256615301124),(1181,7933059316282608001171),(1182,8449599694789079015520),(1183,7933005281335362920544),(1185,7416383839136856023180),(1186,1130506872711053460),(1187,12550824068),(1188,75566940582470409327886514),(1189,8191327264458147430550),(1190,109961364119641),(1193,3449209),(1194,129756332163183),(1198,117661167190105),(1199,8191345281055680061594),(1200,106115422920857),(1201,3383679),(1202,680125461376196661),(1203,11622020790667822612574),(1207,11585127268431583174698),(1208,954868686333870134),(1209,105563317854232),(1212,51511966255614090670908775577913057330),(1213,117110136389781),(1215,6715348961458999623708),(1216,777464730242955100531137314820),(1217,131402243899518),(1218,905319193217540233),(1219,1693408991134523433),(1225,109962437927015),(1227,22065110055974098377670681),(1228,8781713139110066520108),(1229,604180029024652981778672402476),(1230,94905362578485730045304845),(1231,12215287927),(1232,64382421166437909583265888),(1233,75566202622626670157643878),(1234,14362771575),(1237,1062960025931423840),(1238,2693490376279687766041),(1239,12544200349672429297683),(1240,4807510502129056086436566025969830),(1241,125359158239381),(1242,14362787959),(1243,15385485336779781087317),(1244,7896035226495378194534),(1246,6288279869071146444598943278243865),(1247,138003340689534),(1248,257522056795314166893839196185),(1249,12953460862),(1250,1031425481080111148),(1252,11437445226701668032534),(1253,9002853380617388851244),(1254,116561655046169),(1255,1062978718166024294),(1256,39715473597214220588024473990514655328),(1258,7969808684294551576709),(1260,102266795630643),(1261,1031441426146468003),(1262,11363464595622852927529),(1264,999920078052466784),(1265,8117553798962057125984),(1266,8560284665579138719889),(1268,73752592536779442850381972),(1269,9224480048271284674723),(1270,14362271847),(1272,959382731389051049),(1273,534854479650705149092980662420),(1274,869298094457823392),(1277,8449568162991462678572),(1278,609131789255712101706524459154),(1279,11363577191111095255069),(1280,1076429586952806473),(1281,3726638649896664899604),(1282,117657945514073),(1283,103374594981763243682750486),(1284,1031445266718949448),(1285,102762421323925919248326729),(1286,574459795531526292528778248295),(1287,26297272793359132100304921),(1288,32644797613785566025162777),(1289,8560320691627378516121),(1290,11363577188362316300317),(1291,3416373),(1292,7121258457454271889452),(1293,9076897086833690108051),(1294,3210003715043230982169),(1295,69218973125754596944683156),(1296,3911115109376611991556),(1297,65289853472986468395065491),(1298,3416405),(1299,1396198905532047410),(1300,1387141674270367764),(1301,3481957),(1302,267426484283500700389649825833),(1303,37178453918299658996064292),(1304,1026913085091373101),(1305,3383607),(1306,206715098832921),(1307,12618036868861838114889),(1308,3088695),(1309,604185167070210948325566480521),(1310,7121289990348714746001),(1311,108202919603130170765549609),(1312,1099004214502015020),(1313,1044961022799421484),(1314,10920801276951391404057),(1315,56219404512104395393179673),(1316,534850550051423522048869318800),(1317,547234786885538149449778536544),(1318,100067035111527),(1319,11363649245956354228269),(1320,1026913077574344741),(1321,70125409069397757016703121),(1322,11879563308),(1323,1067481769380061280),(1324,15237560108916392214578),(1325,9003002018649833939091),(1326,732891635790272556924393431063),(1327,10330505466592283009044),(1328,4624931672357409889326385618821216),(1329,3547445),(1330,9003002018100078477408),(1331,65289927250954464466985112),(1332,125905155538988),(1333,314467297569306890674326806566),(1334,16040050790),(1335,41542837540674451530038806990527070304),(1336,9002997513396912554080),(1337,1108011414159958118),(1338,959370087072440467),(1339,9076770979996407218326),(1340,619044377030187124733630783666),(1341,609131183648982553635815882898),(1342,73752924555641026247819410),(1343,9076770979995400216723),(1344,495452590436966473),(1345,604184865318240770250125680773),(1346,1071967225186164832),(1347,16443154516),(1348,106113476460602),(1349,1071986469257093289),(1350,12544222866020157857812),(1351,69219378967641615043338372),(1352,1603338098971279396),(1353,13134568225872584286281),(1354,468424944620576788),(1355,35667148997762394196836372),(1356,604184865318429938479321849900),(1357,35667149015778442175201348),(1358,9002880406064584663187),(1359,9002857885867424555155),(1360,465521676315952694070445441068),(1361,12544177830023884120084),(1362,1531271707766587412),(1363,9002997515050206527584),(1364,1031427681110368419),(1365,102258675392541),(1366,9002857885867424686243),(1367,35667149038294789903327252),(1368,3416421),(1369,106114751733918),(1370,1071986467646480542),(1371,1071985917890379820),(1373,12953542800),(1374,1099009166331715686),(1375,170427993727014),(1376,65288746551240207293907040),(1377,1387138925356941332),(1378,35667148984234000980934681),(1379,1396180759630766118),(1380,8560320691627378516131),(1381,8449568162993476640921),(1382,7933059333877948137574),(1383,99135939067030405934293000),(1384,1031423831812808851),(1385,9002880403315805683756),(1386,15237582615918338859061),(1387,959372835784400924),(1388,85837312243827926678839308),(1389,7221003337553774560498457678463020),(1390,98960409075757),(1391,7969817698090406273160),(1392,2190757759251544686370865824809028),(1393,8560118009301034098824),(1394,13135104154777997049892),(1395,75564800543957035869487248),(1396,16845856894),(1397,7646725942633622651467742987976725),(1398,7971828866552503242797710313955362),(1399,31133566403660103058563113),(1400,8449455562006669197356),(1401,589386341256043423616385643722413902561284),(1402,8707908163813708046537),(1403,8560118009301436801160),(1405,1396185707433091094),(1406,32644723754743981238755369),(1407,11585127268431583133738),(1408,99136972084698533870510148),(1409,4827787950300406179649483396931681),(1410,1540282755446382614),(1411,900812295524974729),(1412,35666890729827963559452697),(1413,1603340847884836900),(1414,1022569908321459731210048946198),(1415,6752323570481449033864),(1416,12953460894),(1417,8560248627436069265541),(1418,8449581680390569140357),(1419,8707921674611717644457),(1420,1099007517265797316),(1421,11879653534),(1422,7674714822310257369228),(1423,3984951630217771130905),(1424,49183180312028507539387515983102156816),(1425,1108014716520284262),(1426,1071971074013733022),(1427,8560320698775009304709),(1428,1031441426146426982),(1429,8449581680390569566304),(1430,125905424130092),(1431,8449478083303542390937),(1432,9224403476630446973030),(1433,3837319117087701352484),(1434,7261835529744121383076156460572708),(1435,89464311135655545251635236),(1436,8191340771404375916572),(1437,1693410641006108727),(1438,1396172513025081385),(1439,1031442525658071142),(1440,7932928714643804045465),(1441,609131184718893711560438644885),(1442,1387141124380270633),(1443,130855642210348),(1444,119859250946199),(1445,869297544769216608),(1446,11437512782895236112425),(1447,574473397053909695618212077732),(1448,1062963874758991916),(1449,1062963874222121062),(1450,8191345279403995955228),(1451,206715098931273),(1452,124824727087445609443172371),(1453,1004398384079945824),(1454,84628017435285878737109000),(1455,562187348295793579882683085095202246246438),(1456,13872483023717459632153),(1457,250090185208498722006635028500),(1458,3837319117087701278755),(1459,102762421346442267177754644),(1460,102762421346442267177951261),(1462,1062975421309165769),(1463,206715166064695),(1464,968375087236694163),(1465,9003042556543501631629),(1466,869294245227429932),(1467,8449478083853298319529),(1468,226507315019864),(1469,170981977817176),(1470,64987511238522682488291475),(1472,7969952814325564178460),(1473,9003002018100078125084),(1474,1396163716932059161),(1475,9002970490149880463388),(1476,108202661276641798750887959),(1477,8449455549359735218220),(1478,126033911292098154030465044),(1479,11363649243207575085076),(1480,16624427273292065200537604),(1481,12544339963460102823956),(1482,3800475185030400983044),(1483,1071986467175972960),(1484,11364032074464669016093),(1485,66497856775236931906011164),(1486,381156796218863712594284294307411040403481),(1487,7932901677101242024083),(1488,999909628933513312),(1489,812120101421584147896101838865),(1490,1396146124611698710),(1491,1387144423317872660),(1492,217895582757101217208311382024),(1493,32644797613767974040444964),(1494,105557210341421),(1495,968391027940376672),(1496,891805646093008998),(1497,227807566732857313112256561172),(1498,869295345543938092),(1499,941364485729394785),(1500,905329639316308121),(1501,869298093518168092),(1502,103367511454560235954036806),(1503,213857293451268),(1504,1062977068361703526),(1505,905329640255856742),(1506,134701919838310),(1507,7859155248047731818540),(1508,75566866754954021060403378),(1510,10921215660898096848934),(1511,103367511405016791560798230),(1512,62870636635070971071570060),(1513,463922444504809545),(1514,64987179224166896868991112),(1515,1099004216314462310),(1516,36724304899077408430556234498351824925),(1517,12953510032),(1518,8560284664479895593158),(1519,9076793500193768792262),(1520,131407546130650),(1521,1044956624216260784),(1522,70126146975193350909665413),(1523,131407344033895),(1524,99516675203221),(1525,9076798002144061104275),(1526,3726638652645578285097),(1527,7121289985950198472800),(1528,3726571098101277630489),(1529,227807566732857315861169872925),(1530,995415378645057565),(1531,1126030763625996414),(1532,6789226074625289781350),(1533,31133234438832368334053396),(1534,1396172513025105961),(1535,869298094726381664),(1536,1396207701625069618),(1537,39549238888860927202296111160267669600),(1538,8781681621609257156710),(1539,40878527726902943940413098003691544612),(1540,16577650814),(1541,38387305910397901178519568),(1542,477901681393104261213775462552),(1543,7121285487299111747736),(1544,124804368728166),(1545,130856716443824),(1546,1071986469458567338),(1547,60755311598650549368684640),(1548,8191327264457341984921),(1549,1053954471447281760),(1550,75566645371481844003684448),(1551,7674714813513627435144),(1552,1071986465028489260),(1553,30575935737406906750176990916942798944),(1554,905329638778912864),(1555,1693418336983523369),(1556,8449410519962276364451),(1557,89464311009554755215458329),(1558,812119194395164532798566768648),(1559,693304759422878855196909445140),(1560,8781695138458540515430),(1561,106115154321561),(1562,1396185707433091110),(1563,89464237222574612355031048),(1564,604184865318429938479321612420),(1565,1693400194034868265),(1566,564567458482086986498050302048),(1567,3837386685925653028889),(1568,122608030015637),(1569,314463369556517323107945578504),(1570,16624242828369326241873924),(1571,11363649242107861999621),(1572,126033652970105136648265733),(1573,767561209928672056132652630020),(1574,8781713156154846675041),(1575,8117553799512282366048),(1576,11363577187812694728733),(1577,99517815996548),(1578,9002857885867424636972),(1579,11363577188362316300313),(1580,11585037196439035723818),(1581,9003002018100078084192),(1582,89464348029135995418124293),(1583,89464348038156389416509448),(1584,84628386437713650757304337),(1585,66498890031614534005981228),(1586,1126020867820241055),(1587,31133086752279891898900521),(1588,59489241091243754153706641080367521817),(1589,73753035317191153861173381),(1590,1062975420101042345),(1591,13909259411126936436756),(1592,12953190526),(1593,74357498213481072429416550),(1594,4828446213876116401538299106672057831812964360),(1595,107598382910851810972770345),(1596,1031441426145919020),(1597,990910679572963476),(1598,7221379648655221950059385349939220),(1599,477901980746452708171297759273),(1600,513181702691900304932342930458189138042916),(1601,4828678967348492693808195167154765567896133668),(1602,12544222869320035377172),(1603,12953510065),(1604,6936804533562298638380),(1605,36876591398275828505264178),(1606,4624924244112231615853911271088281),(1607,9002880406064719110292),(1608,7099685189522523655457626275430420),(1609,11363442076524398977029),(1610,7121271974300937355292),(1611,32644797613770723289374765),(1612,125906228920364),(1613,13134568226422339739683),(1614,11363577188362718978073),(1615,6087893967067937169461),(1616,84628054184644544429195281),(1617,767592042776271838820677640217),(1618,5071191727474822755922875398471776),(1619,11585104750433446322202),(1620,10920940892388331905032),(1621,1071984266945257574),(1622,9003074083389556687011),(1623,954878033189175392),(1624,1783461189653897241),(1625,767558489697981452629196275716),(1626,8744810645413466284197),(1627,869298094525046944),(1628,869298094457921696),(1629,7969961824275611672678),(1630,1108014716520022118),(1631,52177837646502966409797950340929347605),(1632,12148170884),(1633,32644834507274264206811172),(1635,130857723297937),(1636,1396172513293557801),(1637,1032473428561955796012945842181),(1638,8707921676258501705872),(1639,69218936178212807294337126),(1640,7220795340956863731536012347850756),(1641,124826092412243085021896759),(1642,4706086060202446458875745148280928),(1643,11437512782895235981337),(1644,7969898771131109802080),(1646,959369537114906668),(1647,126035018231857714397929491),(1648,968391031363125350),(1649,71335294322379397130362976),(1650,13134563722822712401961),(1651,869287647083831422),(1652,703177749821822150881258446868),(1653,12544200349122673451028),(1654,1108014714238320742),(1655,3468379745757912514585),(1656,9076829517442761146470),(1657,1032474637598514425730978979908),(1658,609136625364764877852272533606),(1659,7859182270745813352492),(1660,999917875270656096),(1661,51513588684945883987831368965108867097),(1662,1022435876964696212),(1663,13909313461468149473316),(1664,125909316288644),(1665,468422193693638681),(1666,4949358608175768597010310904315948),(1667,39715433032384131882314864019211755623),(1668,130307833176282),(1669,12282388612),(1670,1058448727910678691),(1671,7933059328928937877606),(1672,71637488919836350890975380),(1673,125906229436562),(1674,1387141124380139545),(1675,84628054184646193965113349),(1676,7121271974300803137580),(1677,604183656060523896177241456840),(1680,6789226070776260657254),(1681,8707894651364685422636),(1682,828762947690086502),(1683,7261360160768445546277880891457540),(1684,8449568162992670687328),(1685,11363433064927097757721),(1686,8449478083853298245780),(1687,75566940623002805772705955),(1689,1071986467646193708),(1690,130307497607372),(1691,4353895527688316682276),(1692,98960140623917),(1694,3136216738748392742934),(1696,981886983952621701),(1697,5071211541165059897263096381726852),(1698,7859263338287885090860),(1699,7121289990348245041297),(1701,604186074354943536047022768328),(1704,9002853380617724395564),(1705,604179726793211598816805068946),(1707,93095700582264533561024548),(1708,103367511432038939215175750),(1709,4381530368342877992108847482986632),(1710,89467152236011009591320584),(1711,1099007517063979172),(1712,609131789255712101706524459157),(1713,9002984002601856040981),(1715,846772948220084268),(1716,8560118005452541960325),(1717,8412670100868289601561),(1718,783719254499467401),(1719,119307280056406),(1720,1031449121452834983),(1721,1017922379719188582),(1722,292184982358124542765692166180),(1725,16624611794784794387357705),(1726,31435871731112846156939289),(1727,1031427680908894356),(1728,128657693253660),(1729,29319144620534637137338409),(1730,11363433064927097757716),(1731,7896107283539995852903),(1732,15975276702193544249352),(1734,1693418338057363481),(1737,815249949919035436),(1738,3837337146331765121049),(1740,3984960646214125461545),(1741,65289927228437015951573145),(1743,103366958029716727928602697),(1744,819752450236145826),(1745,869294245227552870),(1746,7859182273494592667801),(1747,574473396648049796948838629472),(1748,107598382910851808959569961),(1749,12544240881519320178708),(1750,31435797948630255207292957),(1752,108203214755541699262816303),(1753,65288746528717261757423752),(1754,3984965149813752881188),(1756,35667148997742050480013348),(1757,968391031162069145),(1758,7969952822025367494789),(1759,3800484190580187258921),(1760,7221379650771543236786418746949652),(1761,11363649242107258019859),(1762,4787228078621724427730910991917100),(1763,819747498070695971),(1764,3837337146331765317661),(1765,3837319117087835594788),(1766,94905178111042244170719258),(1767,1017911384065999011),(1768,16845996219),(1769,1031417234474549380),(1770,125905424130194),(1771,75566866754954021261688934),(1772,8560118005452542083217),(1774,7969822190145161576581),(1775,534850550051423522048869294224),(1776,7969862727489610219665),(1777,12214247475),(1778,7416419880579332604062),(1779,7416419876731041906841),(1781,84628054391810127288229896),(1782,534855083523274103454310801556),(1783,11437553330685313736729),(1784,564565040335286340711240327213),(1785,106115490046105),(1786,1058473469204021350),(1787,65289853477495015824629905),(1788,119997251173940307905888301),(1789,1062960024320213036),(1790,1387141124380196893),(1791,8449545644995675234437),(1792,2089338282383681990406944527196185),(1793,1004408282503626926),(1794,604183655912936430039030988932),(1795,99517145063570),(1796,7859263336088862007444),(1798,527426234952074045781106040964),(1799,60755643707594021924831328),(1800,954875284611965077),(1802,32040260867454665727688722),(1803,812120101421584147895967424520),(1804,7121285486198861332524),(1805,1071965574308085862),(1806,102762421346442267177754649),(1807,604184865318240770800217137285),(1808,999917878962077875),(1809,7121204404911619604625),(1810,574464631308560197744541761668),(1811,102762421305909871135760404),(1812,70125113998062017867710609),(1814,8449568155845845475372),(1815,3800421132487614603289),(1816,107598235323386771469148165),(1817,65289853441459620326613142),(1818,534854781291855228594036088977),(1819,8449581680390569533588),(1820,117659959230615),(1821,8707921676259642646630),(1824,73751264213560905203613829),(1826,8707894644217054699668),(1828,1126029664987136175),(1829,135805525647535),(1830,1031445275377049801),(1831,107598382910851808959569965),(1833,2924855),(1834,99516876472364),(1835,15906676954),(1837,25993897577256564964868112),(1838,1099007517265797284),(1839,113944653095951862283403284),(1840,544759813796547567840174211168),(1842,107606942218116409842016276),(1843,534850550051491080441796223129),(1845,1062977068898721937),(1846,130857454641328),(1847,8449599694786998206597),(1848,12544200349672429264915),(1849,102762089264516544363667481),(1850,762603709034301523601597472788),(1851,9002857887516893552788),(1852,28412966877251568434323481),(1853,463926292661215268),(1854,1572991),(1856,446491011316805195399534578862154670743560),(1858,1053968221517553861),(1859,109957941469253),(1860,1031430429688012966),(1863,4353918045686252249124),(1864,93695551297138414181285892),(1865,1067481769849749549),(1866,9076798001594171441305),(1867,1115663763749165848855449471942660),(1868,1099004214166470700),(1869,9002857885317668741268),(1870,60755311598652749063069798),(1871,9076626847212990832787),(1872,9002835366218879410324),(1873,125357748953229),(1874,117112149655684),(1877,51509978297187238379037696593942937604),(1878,1396233544712519735),(1879,777464730242932582533000462340),(1880,9002880402215488741524),(1881,1842001386934575125),(1882,1031448573777617060),(1883,11363442076524667445268),(1884,11585037196439035748397),(1886,128657692196892),(1887,8449599696438547783828),(1888,129205166456876),(1889,15906676780),(1890,121510733455388),(1892,756693258285949060),(1893,9002880403315805683860),(1894,70125667490469417988964485),(1895,584377824357790933357278576736),(1896,9003002018649834406021),(1897,1026932878649893001),(1898,8117526769666704064608),(1899,9002839869819446394901),(1900,125357748199465),(1902,819747499144962088),(1903,12214788199),(1904,9002835366219215044756),(1905,1062975420436652134),(1906,819750800968704165),(1907,12544222869319833788445),(1908,4685936913866316767273),(1909,54503702640835042062978554688285376516),(1910,4848070355068280757613172922318951),(1911,1572961),(1912,121510329843740),(1913,30528623901022121380716589),(1914,75566940623001156840759443),(1915,8560320698775345209508),(1916,73752592536779440232890396),(1917,88520954478620),(1918,3837319117088104030244),(1919,869298094457921632),(1920,1491063),(1921,15237582595026074394666),(1923,11363649242107862163485),(1925,4353791929502516191257),(1927,9076798001594171441248),(1928,206715166064693),(1929,103367511405016790553763859),(1930,1765480330611736622),(1932,1126020311822418016),(1933,1387210944174006292),(1934,936845491261218917),(1935,128657692295196),(1937,11363487112520941248532),(1938,8449437547608159715474),(1939,8560226105037402456160),(1941,70125815077932806009831520),(1942,729667262273962068),(1943,12618036868861838139465),(1944,113945095817803035383988232),(1945,1062960024790573152),(1948,13134545706773861965860),(1949,1031442526463664276),(1950,102258943959085),(1952,59155595175988692269867840611656941636),(1953,8080642292567367745632),(1954,999920078052008032),(1955,11363577188362450542621),(1956,11437553339481406758953),(1958,3394597273063037247507),(1959,8191322757009625055328),(1960,8191327264457341788313),(1961,999917878827917408),(1962,60755311598650549368701024),(1963,30528771542542449228791813),(1964,13134581738870489555012),(1965,9002839869818506780819),(1966,250090185208498722006635028509),(1967,9003015531098185310404),(1972,869298093518168160),(1973,9002857885317668872340),(1974,10920801280799883427865),(1975,1071986465498603616),(1978,12953542753),(1979,116561655931021),(1980,101716972716072),(1981,12544200349122673483801),(1982,4787230567197184505073083910135904),(1983,103915996004396),(1984,1531274456680013844),(1985,13134568225872583958569),(1986,534852968530387177594783252633),(1987,102762421305909871135793181),(1988,8191327256760424734816),(1990,1108014716318695526),(1991,31132976130364993710759965),(1992,11363577188362450542617),(1993,3800484189480675549225),(1994,106115154321504),(1995,125355600715879),(1996,968374536876777616),(1997,1387155418501259283),(1998,69218382699329952165290086),(1999,64986551989824697419333728),(2000,125357748199527),(2001,114911918612576),(2002,4949472509238775234862699766775945),(2003,1391668913397735465),(2004,3800484175735572308009),(2005,8449599696438547390597),(2006,7416419872882348507272),(2007,990910679035936864),(2008,812120101569158100485777981445),(2011,68916889258320926084333709),(2013,15200513451097743081492),(2014,1053963823135424608),(2015,128657693253728),(2016,75869098178331381450965140),(2017,38552257109177495535819790512599236740),(2018,14610298713230186733602),(2019,1071984268153323616),(2020,84628054391811776958373896),(2021,68916704772859192939429984),(2022,8449581680389965389993),(2023,905329640255725705),(2025,1693418337856053321),(2027,981896881502994476),(2028,98960409075741),(2029,71335036009419418331635880),(2031,13422501973),(2033,11585127268431583092771),(2034,574473397570472579474476269700),(2036,106114550341728),(2037,14228652184),(2039,1004420926081728608),(2040,122609975935072),(2041,121509792972828),(2042,15237474508084322050083),(2043,12544200351321898524692),(2044,15301681193),(2045,13422633001),(2046,125908377215072),(2047,13134550210373220933668),(2050,32039338390617948640468996),(2051,869298094457823328),(2052,846786653429897554816791928851),(2053,999917878290677856),(2054,93697101039816138354270212),(2055,103916398542876),(2056,7969961828124573556832),(2059,999913477223743581),(2060,584362711161498060632718368812),(2061,1004423125104984160),(2062,31435797948633004120645677),(2066,8449626716386238996644),(2067,1103474828042698854),(2068,11363577185613537116185),(2072,8449577176790941769861),(2074,118788399289918011688034308),(2075,8449478073406595055712),(2079,70125888882923499357519968),(2081,990910678767501408),(2082,990909029500059744),(2083,67103500519891230627397728),(2084,131406270922854),(2087,26599061526401721494249513),(2089,95668317397088),(2090,103065279977135281921474582),(2091,1004424227301081185),(2094,64382421166437909448949856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b140c585f70535 0x76c588418b8042 0x30942e7876f0cce 0x62c36584af0a52) (w 0xa6e2b187c90012 0x368c00581031c81 0xc922b3c7ab07be 0x27bc209823b1b6a)) (q (w 0x265438f897d13f2 0x17442fc46439376 0x1b4c37786430412 0x1e543e485670536) (w 0x1ca439385630f2e 0x190a14dc02114ae 0x1b4c37786f11be2 0x268c01087290e4e))) (q (q (w 0x1c4414d83890e1e 0x3f1c257402194ae 0xec41d986cb08de 0x1c9c0048a310316) (w 0x1e944d180ef0e52 0xe2438787ab0a8a 0x8452b87110536 0x27cc32b876e8317)) (q (w 0x62c1ef8369150a 0xa6c1c480ef0042 0x8c60140218012 0x335416887a917ae) (w 0x13b44538cb51d26 0x32543b78bf50cb6 0x143c1ef8369150a 0x252a0c5c0210012)))) (q (q (q (w 0x5bc1d8830b0176 0x2f5c61c8023005a 0x38e205dc6770f52 0x1e947e18ddf0f92) (w 0x95c1d083a70016 0x19dc05d869b04d6 0x2f6c2f685eb0f52 0x11c45fa873518e2)) (q (w 0x14bc32b8c95114e 0x17f43b186510cb6 0x62c01089e70a1e 0x1f242ec40bb9696) (w 0x17a42f6854b0cce 0x19dc3d48bf5020e 0x41e393850f1e3e 0x2c1d083a70249))) (q (q (w 0x100c5fa85e90cb2 0x841358257020e 0x1dbc5888f270316 0x143c00487270176) (w 0x36843cb86c8820f 0xb40038ecb0762 0x19dc0838bd71872 0x1dbc0c580210f52)) (q (w 0x277a016c0090176 0x41e4ca89f915fa 0x10ac77f829b9376 0xb439a846f97ea) (w 0x1c7c05d876f06c6 0x844f380090a1e 0xf4c14d402d8316 0x279c0c58363005a))))) (q (q (q (q (w 0x1b2205dc71f0042 0x10ac17887c90c36 0x1c443878bf5194a 0x842878e930e6a) (w 0xb41f083d30316 0x2405d876f0ca2 0x27342da89748537 0x13bc2518bde8ac7)) (q (w 0x25f44ca89df1e16 0x4f44dd87c90f76 0x195c14d872918e2 0x2ec3b785170a5e) (w 0x62c01080090a1e 0x2ee01683e107a6 0x17b42f582230e01 0x4f43e486c909de))) (q (q (w 0x1c9c3d486771836 0x143c01683d30176 0xb60c580210012 0x17ac3078b310615) (w 0x12c6d384ef0bda 0x1c9c33b8c1b1862 0x844f3850f0bfa 0x270a025c6ef0012)) (q (w 0x1cd45fa842b05e2 0x1dbc1b1804b0f82 0x2428785290dde 0xf1c64a404b8042) (w 0x1c441ae8bf50f5e 0x1d84010850f09da 0x1f0c025802d0de2 0x13bc2f68f188177)))) (q (q (q (w 0x2b205dc50f0176 0x1f440698951144a 0x62e4be89f913be 0x26ec3dd86d30c1e) (w 0x158c05d871f176a 0x1ba42878e9311c6 0x844f3804b005a 0x1ca205dc50f09de)) (q (w 0x1bc405d84ed08de 0x279c025802d0dd2 0x86287871f0042 0x1f444a889b713f1) (w 0x158c01087b90e3e 0xb60108fa10a9e 0x12e01086db13bd 0x9843578a831805))) (q (q (w 0x1ea41ef83690dee 0x1f346d88c748177 0x53c4dd8e5b07a6 0x1044de85b71942) (w 0x156c4f7877f132a 0x183c73880d3152a 0x248440d886f144a 0x25f472b89df1466)) (q (w 0x1f444a7895b12a2 0x2ec3d487b90bfa 0x158c0168ec30096 0xb601080090a9e) (w 0x27e447284131b31 0x12e38f897d1cae 0x3040d182fb0659 0x2aac11485fd1dc2)))))) (q (q (q (q (q (w 0x26ea05dc3df1696 0x11dc80280bb194e 0x271c555868b0fb2 0x2d2c44e88531562) (w 0x8cc4a7895b12a2 0x217c00e86ff07be 0x104c7d0866d10ba 0x277c277899511ca)) (q (w 0x1c7c4be8e5713f2 0x12c3d587b90a1e 0xb44f3860d1de2 0x1bdc66a402d8042) (w 0x13b439a8cb50097 0x1df43938fbc8177 0xda464a80bb17ea 0x2ee47183e10a1e))) (q (q (w 0x1b346cc85a913dd 0x2fd472b89f913be 0x238c010850f0e3e 0xf8405d8403132a) (w 0x16d477441a3805a 0x279c4ef89c71376 0x17a42f5860d0d2a 0x258405d89950346)) (q (w 0xb6010802d07c2 0x1eac07d8a3b20b9 0x2c445fa8be30a82 0x199c5ec85e90c8e) (w 0xf8410485d50806 0x394c7a440bb8a52 0x271c4dd862b0347 0x299c1d8822913f2)))) (q (q (q (w 0x134c26680a517b6 0x2d2c7fe87ab0af2 0x173c29490111622 0x1f3414f42238da6) (w 0x2c3d282271b9e 0x88c1d380ef0746 0x24cc8088b110ede 0x36f43d58a850a52)) (q (w 0x76c32342238b9e 0x1c3c38982230537 0x229c749807d0e22 0x2ec010871f0ca6) (w 0x18342878009150a 0xb42e78dbd1ffa 0xbee1c18bc88447 0x271c4dd81a31f05))) (q (q (w 0x31c45ed89f9132a 0x13ba0d1cb4b0e3e 0x143c10581a30e52 0x18340048a850042) (w 0x150432341a39ffa 0x88e778860d0446 0x25f44dd8c3f13dd 0x11046388ff11bee)) (q (w 0x199c4ca81db0446 0x14a401086d30346 0x68e2e78009150a 0x40442598ecd00b5) (w 0x1dbc1ac8b111fd2 0x16e2e78a850a52 0x25f44fc8a1113dd 0xc92185c9950447))))) (q (q (q (q (w 0x5241dd43a386f2 0x245448f8a3310de 0x366411d8f830502 0x25f44fc88e51376) (w 0xf844ca81498e3e 0x16c36981a307a6 0x2a14010860d1ffa 0x3d0c0a4405b8012)) (q (w 0x14a4010813d132a 0xf4c02d8009150a 0x36544f7413d87c2 0x25f40a4860f1e86) (w 0x279c29480210bfa 0x68e1f083d300b6 0x28cc558808b1d21 0xde4336894f12a2))) (q (q (w 0x26244c589911b1a 0x2240d18edd12da 0x11b409e843b18e2 0x8438f83d307c2) (w 0x16c4f38009150a 0x2fd420181488117 0x2a14010850f0e6a 0x3ba209ec05b0012)) (q (w 0x25f44dd89c70b72 0x238c68c84430347 0x16c4f38021027a 0x2a1404589951696) (w 0x2fd4215408b8012 0x143c5da8eff0e6a 0x4f47cb808a827b 0x16c0048a850042)))) (q (q (q (w 0x172430e82f08117 0x119c63881db0cce 0xdb4588846b013e 0x2404586f50ede) (w 0x22e02d89e70a52 0x183c4f380df17f5 0x3c3a09ec5fd0c1a 0x4022178cff11812)) (q (w 0x218440182870a7a 0x1d0412382751272 0x2174108894f0652 0x185c36b84a51502) (w 0x1ecc17889ef0b52 0x265460e84b10cda 0x1c4437f871f13be 0x27e42878e930e1a))) (q (q (w 0x1fda108c60d11ca 0x2ef2143cff11812 0xac463b8691096e 0x9d44378ab10c4a) (w 0x256c4a887f704ee 0x1f443e1835d129e 0x27bc3da85a91b32 0x1c44386823b050e)) (q (w 0x277c27788e513f2 0x1c7c30682111db2 0x14d454d42118a1e 0x1dd457043298f6a) (w 0x33cc4a887d10ee6 0x279c37085b508f2 0x31c21ddc9df13f2 0x824333846f8a5e))))))) (q (q (q (q (q (q (w 0x17f410883ba896f 0x106409e42118e3e 0x277c72b89a90c1e 0x3b0c0048a6d027b) (w 0x18344f344cd8422 0xf3a269c2111cae 0x2a040e38b890e0a 0x9d44908b95179e)) (q (w 0x640658bd308ea 0x14d419484a5129e 0x2d5c2da86db152a 0x1ecc4ef89bb13de) (w 0x183c78c8bf7050e 0x17f42ee85e90bda 0x143c27784d3099a 0x34d2108c2110e4e))) (q (q (w 0x22c10843cf8a1e 0x23c42d08976899b 0x10142198b331de2 0x10ec1f489d908e2) (w 0x110c7f444d38882 0x26a452884d28a7b 0xa403e8ef089a7 0x110c4a18f850942)) (q (w 0x175429e852918e2 0x134c2ea84b70c7e 0xf3c28784cd0a7a 0x1d843698d090e52) (w 0x84437784b30df6 0x19d46e386b28943 0x20d446b80030e82 0x11441f3839501c6)))) (q (q (q (w 0xc7c08780a902d2 0x9d44908f85160a 0x30400c894f08e6 0x189431f87d10652) (w 0x279c33385a1152a 0x14a42fe8ef11df6 0x17540a084b30f6a 0x2eac4dd40038422)) (q (w 0x274c00cc23b068a 0xa403e40a993f2 0x18fc0438f851286 0x2a45fb84510ca6) (w 0x1c7c2ea8003132a 0x1bfc1e785290a1e 0x1b4c68487290e22 0x1bbc25986fb0ec2))) (q (q (w 0x1bec18584a10422 0xf3c108871f0dde 0x3faa001cd090e52 0x18fc04f86670b9e) (w 0x2a62948995164a 0x12cc05483cd1329 0x2a610885290ede 0x2a60548c1d1329)) (q (w 0x1c7c4fc823b0e91 0x13942398ff90e52 0x193c31f80870136 0x1b243fb8277065e) (w 0xcf438787110f86 0x38e10885290ede 0x1144271863f1309 0x274c00c85d517ee))))) (q (q (q (q (w 0x38c25989f90446 0x1ca4388871f0152 0x1dbc4e182110a52 0x8442948d090006) (w 0x292001c9ef079e 0x136423884d30626 0x1dbc1f486d30dea 0x31c43338b11121a)) (q (w 0x2a1429e808b088a 0x17a44f78bf70a52 0x6610880030bda 0x25c2045cdc91351) (w 0x199c38587cf17e6 0x1b4c3b7809f0662 0x14a42fe89d30116 0x279c2d0853517ee))) (q (q (w 0x17b42f489ef0032 0x844001860d0c1e 0xcc43858fea8117 0x2a629486d30ede) (w 0xebc1d88735061d 0x136c26e81610dea 0x3fac29485d50cce 0xca454a84730182)) (q (w 0x279c2d0808b0152 0x1e5c3c389ef0032 0x183478c87f70966 0x17f400185e90bda) (w 0x4e414340038422 0x2f84001c50f0006 0x14d44738e728033 0x27bc4dd89a912fa)))) (q (q (q (w 0x199c2cd89e70bfa 0x274c29e84411e86 0x1c2c30680090a52 0x1d3410880190bd2) (w 0x183438586030006 0xc3a680190bd2 0x17844ca40038422 0x206c4dd8c2f0d82)) (q (w 0x3e0454a88ef11ce 0x1d547f48f4313de 0x34c294860d09da 0x16e400489a90c1e) (w 0x6619d80030bfa 0x54c2ad82a51a4d 0x2894665822f03ba 0x21747a189211036))) (q (q (w 0x1b044a7895b12a2 0x1bbc37a87d113f2 0x14a425a87b10da6 0x26a2045c5b9132a) (w 0x2a5436e85e10042 0x3a4c7f48f4313de 0x22c3b7836306b2 0x34c00c8a85132a)) (q (w 0xc287871f0bfa 0x14a4307860d09da 0x279c00182bb12fa 0x26044e340198c1a) (w 0xb4c42c408b9576 0x2c1078c291442 0x2fc34c82cb0092 0x6a2024c71f0f4a)))))) (q (q (q (q (q (w 0x1e3c5eb8263128e 0x1cdc361808b0092 0x16642c986570ede 0x15f40a781e3021e) (w 0x1f242398475097e 0x23b44f785610e56 0x1dec3bf8535113a 0x2ecc442888d14c6)) (q (w 0x30bc4dd83711e8e 0x20ec4ca883f06d2 0x1ba433b8ffb1e9a 0x4f4069875d0832) (w 0x25f408489a91d86 0xaec01689df0776 0x17f400c89e70ac6 0x177400187b10e3e))) (q (q (w 0x17ac2f785ed0bd2 0x2c7200cc60f0c1a 0x10cc03e8abb0a5e 0xf945f78be50093) (w 0x223c613899506d2 0xb44d480df0832 0xc3d8850f0bfa 0x22e76189df0b6a)) (q (w 0xb4045813d0dd1 0xeec76187fb13a6 0x1834001871f0bfa 0x2e82045c0190c1e) (w 0x279c4e9808b0412 0xc30687fb0bd2 0x24643ff40198032 0x10d44dd408b9026)))) (q (q (q (w 0x38e0868b990153 0x3cb40b380471575 0x215a023c54f0016 0xe4c49d8e1502e2) (w 0x1bfc6868047014e 0x11c1e489c6808f 0x1d7c33386250b1a 0xac413b8ced197a)) (q (w 0x12f423b87810efe 0x393c64d8c770f92 0x298c40a8a2b1f06 0x21dc18480e31116) (w 0x1064517808b1142 0x82436689a904de 0x16a44be89d313de 0x1f4442f87fb0b36))) (q (q (w 0x1c7c1dd86ff0f62 0x265411d89df0dc2 0x11e4728e5713f2 0x3c1c4d4802d1cf9) (w 0x298c5588c770f02 0x2654023895b12a2 0x239428784ef0006 0x3bc44fc89df0dc2)) (q (w 0x1c7c00c8e570776 0x14bc0d640478bfa 0xf947b484331576 0x330c2e0859b12fa) (w 0xda44d48419048a 0x3bc40238e7d005a 0x17f44ef83bb0dc2 0x27e447280030e3e))))) (q (q (q (q (w 0x1bba023c0191cae 0x2aec4dd89e5192e 0x395c4fc871f086a 0x239402d89a90832) (w 0x11c00c850f17ea 0x260424183c88213 0xdcc6f98a2d1376 0x1bfc08489c70866)) (q (w 0xc2400188a1145e 0x8ec371808b10ee 0x26a420c8e5713f2 0x1c7c4728bf500b6) (w 0x1c340238a85132a 0x22e287801909de 0x27bc4458a2b0c55 0x22c4be85ad1a56))) (q (q (w 0x16c4d484191986 0x8ec371871f17ea 0x1c340238a85132a 0x395c4fc850f09de) (w 0x26a2045c01911ca 0x36646da8021158a 0xc3d8871f0b72 0x2a144ca823b0dc6)) (q (w 0x143c277870d008e 0x644728e5713f2 0x860458ef113ce 0x253c418814313dd) (w 0x36643e886ef0f82 0x279c4fc86e30a52 0x1f042aa89ba8213 0x4242d089ef127e)))) (q (q (q (w 0x17544d486670c4a 0x279c010897d0176 0x26540458ef10406 0xc3d8871f150a) (w 0x1c3472b89f911ca 0x14a4287801909de 0x860018e7d008e 0x27744d440478ed2)) (q (w 0x1e543e585f91376 0x38c36689a88117 0x17440458ced095e 0x9dc7b6897d0412) (w 0x1b8c4ef8685055e 0x38c4d440bb8476 0x3c2c2a0897d0bf2 0x277c34284a3095e))) (q (q (w 0x11f40e088048213 0x29142648deb02a2 0x25f44ae81190082 0x1f2404589bb13de) (w 0x1b8c4ef86850f96 0x25844e3413d8476 0x50e4ee8c351352 0x50c0b0cbdb1375)) (q (w 0x26543788a8a8287 0x53c0cd81508447 0x1044ad81191036 0x257401389bb13de) (w 0x369421a89a312fa 0x2aac4d487e5070a 0x277c33e84050832 0x42409e86d0804f)))))))) (q (q (q (q (q (q (q (w 0x338c3b685170cae 0x8ac522833d04ee 0x206c43788c70176 0x2564519827514c6) (w 0x19f442f894f12b6 0x277c37080270476 0x1d0c5cb87fb13a6 0x183427787b10042)) (q (w 0x50a09ecef10c26 0x14bc08486d104ee 0x2ec19e876d0a2e 0x298c44d886f0116) (w 0x277c37080270cfa 0x1a143d88743172e 0x2a22045c5d10412 0x43c09689bb15f6))) (q (q (w 0x1944297894b17b6 0x42627c876c8177 0x38c4428a330176 0x27bc2a086cd1352) (w 0x22c4ad87d10b52 0x9c09e897d0ba2 0x274c3d88ef10d0a 0x2e5c4ef86e10ff6)) (q (w 0x184c30684ef0e86 0x1fec4e982230042 0x183427787430042 0x92c17740278c26) (w 0x1c7472483330442 0x1f7c60e8b9706ba 0x1d0c33e80270f86 0x84309860d09de)))) (q (q (q (w 0x8ec7b6897c804f 0x1bc433389950b96 0x1d9c19e809f10ce 0x70c2818c13002e) (w 0xa1c3f087df09de 0x11e419489ef1fe2 0x2e5c4ef86e10b6a 0x9c4f380210bfa)) (q (w 0x14e446985528117 0x2ac42ac85610a6e 0x11e43e88951144a 0x277c1dd86e10b6a) (w 0x17f404587b1172e 0x9c4f386850042 0x16d400b88888117 0xcc707409f8dc2))) (q (q (w 0x21bc4be83e1056a 0x256c06080d31352 0x8ec3e88a951b92 0x265419e85a10dc6) (w 0x1f044d5877113de 0x27c4ef85290dde 0x1ec43fd89d31e3e 0x279c0458a6d0e86)) (q (w 0x1a1401085fd004e 0x2cdc21f89ba804f 0x2f9c3b6833d1622 0x1ecc3e8895b10de) (w 0x8ec3fd89d30daa 0x1cdc609408b932a 0x404427784571622 0x27bc1048f43127e))))) (q (q (q (q (w 0x166c2dc85a112fa 0x1fec4e989ab0116 0x22e29480270042 0x1c2c3a683310ed9) (w 0x16844be89ef1fe2 0x320205dc5290b72 0x25f439d85d50946 0x3fdc49b80d30e82)) (q (w 0x9ec13f8a211002 0x157c6728db90e46 0xcf44ca823b1b32 0x19b43b3876d0df6) (w 0x2ac44a789210a52 0x1f444a88a25135e 0x3c7c01387b30daa 0x17f4010808b0176))) (q (q (w 0x4f65ee883081c7 0x17244be8f7b13dd 0x11044e941438baa 0x115c11d8c81068a) (w 0x50c09e86fb132a 0x38c39b873b0946 0x253c4a88921144a 0x3c7c04580bb0fa2)) (q (w 0x1ecc34280210bfa 0x14a4013866d0daa 0x10d44e3408b8a9e 0x26a40a1cb4501c7) (w 0x1fec4e9819b8d7a 0x265439b874508ae 0x2ec64087d08387 0x8ec29487fb068a)))) (q (q (q (w 0x36e42d089ee8177 0xcf458882812022 0x70c0cd876d1376 0x265411d86d50f66) (w 0xa0449f89ba8337 0x16844be82b113de 0x175c3e88d8d0066 0x285c40a8a2b12a2)) (q (w 0x2ec4e9819b1116 0x14a433686d50f66 0x2ee37d89950476 0x24843b687370e75) (w 0x66c80888851622 0x3bec7f886668337 0x70e4e98feb0ff6 0x2ec25184b30336))) (q (q (w 0x2ee2a785290df6 0x12cc0e189ab0335 0x8405d813d0946 0x2fd429480270d0a) (w 0x153c04584eb09da 0x26a435e89ba8177 0x28944ca8e73011a 0x27bc4a889ab0a6a)) (q (w 0x17243e88feb12fa 0x2fd405d859b0baa 0x153c04584eb09da 0x1b543d980210bfa) (w 0x10fc323408b804e 0x1cdc3a2866708ae 0x320419e876d19c6 0x1ecc01085ad0fa2)))))) (q (q (q (q (q (w 0x173c294866d0daa 0x279c309860d09de 0x27bc4ca823b0116 0x2ad205dc0270966) (w 0x26ea09ec7450c7e 0x4f20cdc9951f52 0x25f410486670536 0x173c29480210176)) (q (w 0x279c309860d09de 0x38a110c9df0116 0x1db439b882f19d2 0x66c11090111622) (w 0x8ac3e88a350b5a 0x248440b881512a2 0x2214446888b142e 0x17f420c8d2b01a2))) (q (q (w 0x194409e87b10c9e 0x265411d86e30042 0x4f64be80270cda 0x279c6b5808b13bd) (w 0x2654342813d1de2 0x173c084413d92fa 0x25f401085290176 0x309c4358c2a8213)) (q (w 0x1cdc08489df0826 0x265411d89bb08ae 0x88e4be80270f66 0x26a413dc5a31dfd) (w 0x3bc41118a631a56 0x3e4c61389e712b6 0x844ef86fd0826 0x9c3d989950d0a)))) (q (q (q (w 0x2a1c17d429b92fa 0x338c333813d1352 0x2c4427787170e2a 0x184c30682230212) (w 0x279c2e485412022 0xa6c294808b0176 0x115a05dc02112fa 0x404449f8b1112aa)) (q (w 0x12d429485d50442 0x42601380bb0042 0x1944588812d1295 0x27bc3b387690a82) (w 0x26ec22b8dbf0e6e 0x1bf44ef89950042 0x37ca09ec5d10d0a 0x279c09e82218b46))) (q (q (w 0x4244ef86fd1f26 0x26543428021004e 0x2d0434040bb8176 0x168c60986fd0d76) (w 0x847338b111496 0x167c4f741098412 0x2c4f3894b1b46 0x1df464680e70bd6)) (q (w 0x3040d789b30866 0x377429283790fb2 0x75c33389c702d2 0x1a140ed84450872) (w 0x3da401089ab13be 0x2ec1f2801b1376 0x27c4f342238412 0x3bcc4d48c8d0856))))) (q (q (q (q (w 0x277c2d487b5080a 0x327c18c429b93f2 0x10b447180771352 0x1bdc611849f0536) (w 0x16a423884050bfa 0x14941db89df13de 0x1da43698335066e 0x82429780870676)) (q (w 0x4fa14dcb110042 0x14bc14d8a491bbe 0x1fd214dc3b70412 0x199c3b685e90c8e) (w 0x292c4dd42a58042 0x2c4415285250536 0x1d54374429b8412 0x11042d1876d09d6))) (q (q (w 0xcdc588852f1496 0x2d047338a490212 0x6c6f9812f1b36 0x27e2084c2090042) (w 0x6b422b80bb0dd2 0xcec043845d06c2 0x1dc43b68ff10e6e 0x2c4410480210cce)) (q (w 0x43447189a8835b 0x13ba169c9950176 0x279c3068f0f1c96 0x27e437484b116ae) (w 0x28cc50b894f05a6 0x29240878afb1126 0x11c420289bb13be 0x31c432885250412)))) (q (q (q (w 0xcec3b48abb138e 0x4240d6852f010e 0x932169cb110042 0x89c78f824f0866) (w 0x163c00587931c96 0x164471085330252 0x1bc433684b110b6 0x1da461183790fb2)) (q (w 0xcec19b8335138e 0x14bc0438c711576 0x844d581ad0ca2 0x8241f283691ed2) (w 0x27e400d89bb0f6e 0x15042a4810a849f 0x37744a5842d11c6 0x76c0eb82230972))) (q (q (w 0x3da401089ab049e 0x42e4fc820907ca 0xde406083991351 0x88c4e3816911c6) (w 0x42c14d843903ae 0x8241f280211356 0x6c4dd8f69080a 0x282c4f7410b93f2)) (q (w 0x166c2e885cb13ce 0x277c2fe8a250216 0x42e4fc80211356 0x27bc39b84a50e75) (w 0x195c2e5876d16a6 0x844d589df06d2 0x1edc41e89ee8447 0x277c370801b1376))))))) (q (q (q (q (q (q (w 0x27e44a880211356 0xbee58083c4849f 0x1b8400d8b6f1375 0x254401089ab13be) (w 0x18f40d6430b93f2 0x23ec087894b0ca2 0x279c36685411352 0x88c127830b0b6a)) (q (w 0x26ac4ef88931246 0xf9400d89bb0042 0x285c08541ad93f2 0x2a3c34e410b835a) (w 0x10ca0d6c7a70ae2 0x32bc353864904c2 0x75c0b481af035a 0x31c455d833b08ba))) (q (q (w 0x14bc32b8a8b17ca 0xf940858c6d0dee 0x841b48f690036 0x15c4708410b8412) (w 0x42c169829a835b 0x93e0bf81b68447 0x25ea14dc4250765 0x3a8c0de42d3955a)) (q (w 0x19b42598c808617 0x10bc7788c62861f 0xc2c5c0431f8202 0x80c7db81bc865f) (w 0x271a198cef10b86 0xcce1b983710152 0xb4a1acc06f1575 0x1eac73b43938f56)))) (q (q (q (w 0x1bcc6b48dd28777 0x3c450b8eb6879f 0xa345d2800b1126 0x30408783cf04ee) (w 0x8247078f55016a 0x26ec2ea83e504ba 0x38a078c0590922 0x6c4be83cf9a2a)) (q (w 0xf6c21685f28907 0x10a472a83aa8943 0x12fe3fc8440896f 0x30da250c1fb0941) (w 0x1336020885f10d6 0x134e3638287095d 0x1d3c3ef86210da1 0xdc4d444d98f86))) (q (q (w 0x27bc370832489b7 0x27e42e189bb13be 0xdbc00789e70ffa 0x1e8c3c78ed10706) (w 0x25ec47e84951cde 0x279c1c383890016 0xbba1b7c4db001e 0xbbe1c38385066a)) (q (w 0x1c743fb82e51c05 0x1e843fd80210e8a 0x3efc22f879d0f2e 0xe1400789e70ffa) (w 0xb961b784db0706 0xbbc00187450e39 0x183430984ef0ff6 0x136c1b782e50ffa))))) (q (q (q (q (w 0x1e743d0800f13ce 0xbbe28c860685cb 0x33842558ba313bd 0x3ba4638436f93de) (w 0x202c4e388bf06de 0x8a411d822f1396 0x2244ca86e30f56 0x40d445d836e892b)) (q (w 0xdbe08c810f0502 0xacc24a834b13a5 0x464088836f0562 0x1b8c0f6803b021e) (w 0x21bc40d894f1466 0x2d844ac88c712b6 0x2d344e341ed932a 0x8bc4d48cdd1722))) (q (q (w 0xdbe006823f0476 0x43c4ef8c691599 0x125608c89ef0a82 0xac45908fb11009) (w 0x10408881150232 0x2e740f3810089b7 0x2d346608f7f1a0a 0x31145c887ab0566)) (q (w 0x904117836f1352 0x136c114823f0476 0x21bc46384950082 0x256451989211036) (w 0x5045b0894f12b6 0xace4ca87b7076e 0x14e451288d30159 0x20443e88a9712a2)))) (q (q (q (w 0x27c23c86e10c02 0x12c4ef89f90b6a 0x279c07980c11bce 0x12e0738e0701f6) (w 0x2a5c33185351add 0x27c23c86e10bfa 0x1bdc61c40ad8b6a 0xdbe4fc837b1a02)) (q (w 0x7d438589df015a 0x12c58d83570c7e 0x3cc07b80c1072a 0x39c70380fb13ce) (w 0x172c31f8f50815b 0xf8c3fe80ac892b 0xa3c4dd40ad8ff6 0x12a275c7b50f6e))) (q (q (w 0x2b44e983e306d2 0x27c1b7404b89d6 0x12c6f3860513be 0x13ac05689d306d2) (w 0x3dc1ca83e31c0e 0x3ec4f380f301ce 0x2aac16d83f28097 0x26bc3c18a21138e)) (q (w 0x2894642855b1726 0x254423a847b113a 0x1ecc5ab8aaf129e 0x83c12b8b2f0dd2) (w 0x181407b80e70016 0x1b9c3fe89d30182 0x265407d89e70b62 0x742056c0f30096)))))) (q (q (q (q (q (w 0x2b461c41d18dce 0x27e41bd8d0104ae 0x3041ca89df03a2 0x265407b80e70016) (w 0x3ec4f385b10096 0x1e846358cc0815b 0xda449540f78f52 0x348c6a18a6886df)) (q (w 0x1db21bdc67904aa 0xcfc19544f98a5a 0xcae16a827f0e7a 0x3a6a281c2090ccd) (w 0x1d1455b450f8f56 0x7e422880868a5b 0x2c3c14c898483f3 0x415a29ec3d71d3e))) (q (q (w 0x155638687f7088a 0x1dba2acc20b1a8d 0xf02237ca6d08de 0x16b408c87d11472) (w 0x3d4c68d455f8f6e 0xeea2b3c5c31fe2 0x35ec75543bb8202 0x173c185457d8076)) (q (w 0x40418f8ef10d26 0x1cdc0098a6c8617 0x1db435a86ee8b1b 0x1fd433245918ee2) (w 0x7ec4e184708b33 0x37da2cfc3e10856 0xa9433445c18ba6 0x26e04d8b06854b)))) (q (q (q (w 0x28f22f0c4af19e9 0x5142be45eb9622 0x15f64738cea828b 0x15f22cbc1050b2d) (w 0x3d4197457d81b2 0xd42197cef10ba2 0x11ba2f6c471088a 0x30622f9c3690de2)) (q (w 0x4bc5d745f99fe2 0x183e31f870a8c0f 0xd521a9c35314aa 0x30f44124617821e) (w 0x18764568c708c37 0x198c0b38ff10171 0x59e3f08f188173 0x190e226844f010d))) (q (q (w 0x3c64327cb4709dd 0x29b45748ec10c86 0x14bc1b2876e8cb3 0xd9632c86430dfa) (w 0x190e4d28607133d 0x7248078d410369 0xcbc751849f0c7e 0x3bec8228faf0cc6)) (q (w 0x17445c080f51de2 0x1f0c3ef835c8cb7 0x30ec67f8b328ceb 0x8fc37184790b6a) (w 0x27bc2d089868d03 0x285c0e1869192a2 0x277c6ab85d50a52 0x8fc32d89e70d02))))) (q (q (q (q (w 0x70e4fc89d302fa 0xc7e2e8831f1351 0xca43ef828713dd 0x2e2349c5fd1e3e) (w 0x32fa34ac16f07ae 0x2c1441c88710642 0x24c44978ac7055e 0x202439282770bbe)) (q (w 0x1de433786710da2 0x2ac4347866b0f02 0x28cc44e827510de 0x13f44a7895b12a2) (w 0x1ed41948c271d1e 0x1a542e589ef095e 0x6dc037807300be 0x19644e38693037a))) (q (q (w 0x39ec40887c314da 0x3cc3718efb0282 0x277c2da8479085e 0x9dc1ae84ee8643) (w 0xef403a87c31e32 0x6f45198cc906f2 0xd94349894f138e 0x26ec3db858d184e)) (q (w 0x8a44a283ab07ae 0x277c23c85b50642 0x3cc4fc86e31df6 0x18fc2964075885e) (w 0x14a433486671e3e 0x279c4d480750baa 0x265477d81c3063e 0x7f434089de80eb)))) (q (q (q (w 0x301a0e1c6e302fa 0x27bc25784ef0f6a 0x198c7d78ff10392 0x2b94368431f8f86) (w 0x36e44a882771562 0x27bc25787b5184e 0x1f0c536831f0b96 0x3e4c23c85b5004e)) (q (w 0xc7e11d86e313be 0x1754294808b0cd1 0x11340ea431f863e 0x127c0da8087000a) (w 0x3ebc751852f0c7e 0x2e0482286690cc6 0x279c77880f50ba2 0x27e44e98345063e))) (q (q (w 0x1d64ca80751df6 0x14bc31f844d010d 0x160a190c6690cc6 0x1ed4371885d1936) (w 0xd962a78fea86bb 0x364c49689831a65 0x173c32e81f10402 0xc2c6a288f31206)) (q (w 0x10bc08087ab18c6 0xdc4be41f19de2 0x279c0f8852d9352 0x7c603a89d306ca) (w 0xd964ad8c8312a1 0x132c6764583867a 0x12343ca86251a6e 0x15d42bb865f08e6))))))))) (q (q (q (q (q (q (q (w 0x173c2948275154e 0x36e44ef894f04ee 0x1ed42d684cd0fa2 0x2a1c0808c5b13de) (w 0x3c4f38ef11352 0x274c1a2897d006e 0x27e40f8823b0dc6 0x410a03ac99500ea)) (q (w 0x21430741f18baa 0x132e33e84d8810b 0x2ada26cc79b050d 0x177e3a2863f0ca2) (w 0x34cc307c73109dd 0x2fdc3f087df07e2 0x193e55b864e8cb3 0x19763ef8745050d))) (q (q (w 0x6143318f450419 0x197427787e10c1a 0x2ebc2a085c31ea6 0x1cc428a41859fe2) (w 0x193c3a284ef091a 0x73c10681c9012a 0x34ca0e7d0450a52 0x14a4042870b0e9a)) (q (w 0x14563d5899a841b 0x1a4234ac23f13fd 0x26a44f38695142e 0x1a464e989f900ea) (w 0x277c106871f0c55 0x1a544458a2b0386 0x279c0be823f0d02 0x1a444d486e31fe2)))) (q (q (q (w 0x70e4fc89d300ea 0x32f45cb850b1d25 0x1f0c53686ef09ca 0x36ac0cf8328841b) (w 0x1f444a88a2508f2 0x13ba0cfc5a10f6a 0x7242ef80a50a22 0x1c2c0f8808714aa)) (q (w 0x277c2948085130a 0x271c2269053033e 0x1322272c4170816 0x118c1a582ab0a3e) (w 0x3344117880311be 0x23ac06580dd033a 0x22c423c8dab0652 0x25644638ab112b6))) (q (q (w 0x1f444a88a251f0e 0x13942d085350f6a 0x72432f42ab8dc6 0x142e00188e509cb) (w 0x1d344dd83d70c4d 0x189e2d087b50b1a 0x832348c50b1a65 0x9dc187c033061e)) (q (w 0x8ec1a28db9056a 0x14a404286270d22 0x21bc15589df0baa 0x1ed42d087d112b6) (w 0xaae4fc86e313de 0x1cdc536824b08ad 0x20a2313cae9050e 0x164c47284ef025a))))) (q (q (q (q (w 0x3024143879b0fc2 0x4b632e85cb1fe2 0x115c60c870b0961 0x3fc439b874d14da) (w 0x5641d746958b96 0x6442c9812f02aa 0x1e243cd8345063e 0x1a54143812d0f3a)) (q (w 0x30247f885cb0c4e 0x274c03a89f90556 0x3c4be81c313ce 0x18da0aac9d313ce) (w 0x174436886751f7e 0x6420acc4af0f86 0x3ec28781c38496 0x3a8409385148557))) (q (q (w 0x1eac3e384d50556 0x21434842ab81f6 0x27bc2d489df0a52 0x1fa42b3431f825a) (w 0x277c2d489ef1fe2 0xcc0138277041a 0xd146ae8b37055e 0x372c4458815063e)) (q (w 0x1b8c2e8858d021a 0x13564fc89a9047e 0x92c18f8efd138d 0x277c7df90448a1f) (w 0x1d143a68a0120a6 0x83425985d68a2b 0x16a4019827713be 0x28ac5998683055e)))) (q (q (q (w 0xd144458373102a 0x92c2878b99138e 0x26ec30389ef0a2a 0x26a47ec823f09aa) (w 0x274c0aa85d100ea 0x13ba106c9f90dc6 0x149425786fd0996 0xabe3b687690a52)) (q (w 0x1d946df87c31645 0x199c4ef84af09de 0x7d431f80851ea6 0x4b44f782af14aa) (w 0x29c42e889f911ca 0x16341db87ab01f6 0x2142268f8483eb 0x36fc23989df0a52))) (q (q (w 0x27bc2e88aef0966 0x11348298320855f 0x17444fc82af004e 0x56437786c8855f) (w 0x31ec1d9802f0432 0x9c31b834314b6 0x6441bc83c30f86 0x1eac2e882af138e)) (q (w 0x27e411d858d01f6 0x3d4c2774159868a 0x7d40ac8ff10cba 0x1eac07d8a710ba2) (w 0x1d44e98155041a 0x174415589ba82b3 0x1d4106815903eb 0x1c243a0415982aa)))))) (q (q (q (q (q (w 0x12343098574841b 0xaae2e78aa709de 0x73e0e48925039d 0x14bc32781c90cb1) (w 0xabe22883f1010e 0x73c7a98fbd0cbd 0x27ba0e7c5cf0a52 0x26ec1bc8325030a)) (q (w 0x25f417283eb1efe 0x1bbc38f83648643 0x1f446ba87c3172e 0x13344f789df0b5a) (w 0x26ec3db81850b1a 0x25f41a2823b0dc6 0x554296832113f2 0x1b8c03a89d302b2))) (q (q (w 0x277a157c2af13f2 0xabc3a28a01039e 0x55403a818513de 0xad20e7c9f902b2) (w 0x173c294886f061e 0x36e44ef895b04ee 0x1ed42d684cd0fa2 0x1b8c4be818513de)) (q (w 0x73c1a289f90476 0x1d44e9815502b2 0x29b46104075932a 0x1b842da88e882ab) (w 0x1e741434159820a 0x73e7cf83b10e9a 0x13ba143c2931c35 0x1bc45368b231cda)))) (q (q (q (w 0x21459242af8f86 0xc3e2948a6d056b 0x91481443218daa 0x30840b388e486cb) (w 0x1f442d08a010f7a 0xf0e4ef86e102cf 0x1754294850b1e65 0x16841e183eb86be)) (q (w 0x59a1e1c9b513de 0x277c37085a10f6a 0x279c1e1828f07d6 0x81c67c41679fd6) (w 0x21c2588494840f 0x4b4103874d14da 0x59c2e58ff107d6 0x25f44fc807513a6))) (q (q (w 0x59e4e989e7001e 0x1642ea8d5b1ea9 0x29b4378876e8787 0xad629482b4892b) (w 0x3bcc80e832113bd 0xc864dd89a915ba 0x19ac3c587a11e81 0x2ac450086f10d8e)) (q (w 0x1f4417f89510f86 0x12d43708479095e 0x2c92265c9ef0b42 0x72c82985290e9a) (w 0x277c2ea8059182e 0xc841f1804b0996 0x72e4f785a109d6 0x39ec50084af050d))))) (q (q (q (q (w 0x12cc6904287896a 0x277c02c83cd010a 0x27bc4d48245050e 0x14346b9428787ba) (w 0x12bc17f82931d3e 0x132e1ee84b508f2 0x2b7c6d98fad0015 0x277c2ea805913aa)) (q (w 0xa1c22890530996 0x27bc0e587c707ba 0x72e4fc89d300ea 0x1d343f481910d25) (w 0x3e7c1d581cf089a 0xc841f18e070096 0x2fac37084790b6a 0xa3c60485cb1fe2))) (q (q (w 0x22c4f041cf8afe 0x3fc42e581cf13be 0x274c03a89f90396 0x59e7f5816713ce) (w 0x1eac217810111fd 0x30441b8fba8397 0x1eac5e38d51094a 0xaba0e7c5ab0232)) (q (w 0x196c0b342879e32 0x21c2978690855f 0x3162227c44d089e 0xa145408741041a) (w 0x2b1c13b8bb10cda 0x202c4a0844f138e 0x227453183990192 0x256c11a82491466)))) (q (q (q (w 0x28043e88dcb129e 0x1edc4f784af0b52 0x277c370837102fa 0x4b42588a6c8733) (w 0xabc1f5839905e2 0x274c03a89f91352 0x2eba096c1670ba2 0x277a157c7b7144e)) (q (w 0x16a428a82b5856a 0x28cc19082af13de 0x26a416e8371110a 0x59c03a89f9025a) (w 0x392a096c9d3076e 0x1f7c3a887f70042 0x5bc7df90530ca6 0x3ec7048fa50aee))) (q (q (w 0x174403a87ab07c6 0x114456042af82ce 0xada16ec5d101ea 0x2e9c3468a810192) (w 0x9244908a6317f2 0x253c4ad8229046a 0x21d44e387d10a1e 0x12bc18f824b0dc2)) (q (w 0xd7c1f5851513be 0xf74147860705ba 0x17444fc82a31376 0x26a40be81670c86) (w 0x274c03a82af025a 0x25447e982b48193 0x92c4e388ab142e 0x3244dd828f0a2a))))))) (q (q (q (q (q (q (w 0xabc321812d1352 0x3260b3807513f2 0x1eac77881010aed 0x1eac1698f6a825b) (w 0x3244be42af87aa 0x8431f865e8193 0x14a45368b97164a 0x27bc0e78eac856b)) (q (w 0x217c4a78a33030a 0x72c0f287b713be 0xedc17280371352 0x142c6fd41cb8282) (w 0x27e40e585cf0a52 0x274c064816700ea 0xb0473687768397 0xeec1d98e07057a))) (q (q (w 0x253c5198ead084a 0x27bc3db885f1402 0x3bc43d5810118b6 0x50417280371352) (w 0x27e44e981670192 0x10c43b342b780ea 0x1bec29485750e8a 0xadc4ef85cf0556)) (q (w 0x1eac03a8ef10202 0x274c06480371352 0x10c14342ab82ce 0x3ab45748463067a) (w 0x253c4ad8a331162 0x5044ef84af10be 0x3622021c9ef0f6e 0x1f44271895b0066)))) (q (q (q (w 0x14a415a86d50966 0x46402185cf0df6 0x7940c289ef0b5a 0x1edc0e582ab082e) (w 0x5044fc816700ea 0x3b82021c9d30192 0x6163d587c71686 0x6d42748b490635)) (q (w 0x3a8c24f89df05fe 0x15ec2e789ef08e6 0x4b4212812318b6 0x27e47788101085e) (w 0xabc4f8821f0f56 0x27404c86668247 0x4dc7cc897b0fa6 0x3b847f88baf0b86))) (q (q (w 0x1eac0a08259030a 0x48c0e1845113e2 0x26ec7bc82af08a2 0x32401b80431352) (w 0x59c4e980750546 0x1d61b18c0c8087 0x19a40db84d10171 0x174407a832f1702)) (q (w 0x2e677880430406 0xc2c05c83e90bd9 0x2e60218203085a 0x3ec2e887df080d) (w 0x1704366813e8193 0x8242e88e330102 0x57c0ea8b548247 0x1bc0de8b9b01ca))))) (q (q (q (q (w 0x31c4221835108e2 0x10b4101843b088a 0x81c7f882a4826f 0x8242228c710a5e) (w 0x57e3098fae827f 0x10a410483e10bd9 0x154743832882cf 0x19444f780a50b42)) (q (w 0x1a4a02ac5fd1fe2 0x11e42da8e7b0e9e 0x3c7c02a890d13be 0x31c409b835100de) (w 0x2e44f38209088a 0x26a411f86e3076e 0x27e44ca804302ce 0x2fb42cd813e80ab))) (q (q (w 0x11144e38351081e 0x25f40b389a90876 0x27e44ca897d00aa 0x2c4409f40558086) (w 0x1c7c57e40b9888a 0x17443b689df13ce 0x2e4588852f104a 0x111463880bb0b1a)) (q (w 0x265402a804313f2 0x11044dd405592fa 0x15602a80430173 0x4de2cd8f890825) (w 0x11ba09fc5c91f11 0x281a0b3c6d30daa 0x1f444a78a3304ea 0x3fc44f785ad0232)))) (q (q (q (w 0x72e4dd87b70c4a 0x35c0878baf13cd 0x2ac465983bf0482 0x25444f78a33144a) (w 0xde43e88325129e 0x31c44e38089026e 0x72c3db86e30876 0x27e437180431376)) (q (w 0x10c2208055132a 0x214470a84a880ab 0x1dfc29d8c770d1e 0x16242c282790502) (w 0x8ec08c811b1a06 0x2ac4672894f04ea 0x1ed42d687d112a2 0xf9471a40d78dc6))) (q (q (w 0x72e3a68a848237 0x1bc5cd8c410379 0x82c2e8811a840f 0x94289807c8483) (w 0x2d52143cab317a2 0xaae2e58f9f035e 0x19742938b3909dd 0x2944f782c51fe2)) (q (w 0x1bc0b3852f064a 0xdc41f2897d13f2 0x31c402a83df1352 0xabe021846b08da) (w 0x14ac7568ff11e9d 0x2fc444289df1466 0xad64e3897d1156 0x217c7f8813f13bd)))))) (q (q (q (q (q (w 0x285c50e895113de 0xad41578581081e 0x10ec638846d138e 0xf7c4d489f90f6e) (w 0x10c02a83e512fa 0xade69c89c6855f 0xaaa157c2af1375 0xad42cd811b1fe2)) (q (w 0x325421689a9203a 0x82c221843b1376 0x10142228ab302ce 0x279a15acc710ab2) (w 0xf0c12089df1eba 0x26ec4f78a1d12fa 0x25941aa42418416 0x291a15ec5cb1f3e))) (q (q (w 0x3fc415e897d026e 0x26ec3db89a90482 0x2acc0b384430876 0x31c42ac8405088a) (w 0x10c02a82af056a 0xa1c3b642c193f2 0x31c410587f50caa 0xa1e21484451566)) (q (w 0x1994012851100f9 0xa1c297820b163a 0x27bc192897d0236 0x10ec4e383790416) (w 0x111455981671376 0x31c42ac8429056a 0x17f400b89e6804b 0x198c09189df1126)))) (q (q (q (w 0x172c5f5890d078a 0x26ec3db89f900a6 0x22d200bc4290416 0x27e44ef818b11a6) (w 0x46e4be89e701a6 0x2ebc4f385e7027e 0x28941df810f0222 0x1f444a789511466)) (q (w 0x3fc400b897d026e 0xb0421480251812 0x15641bc8167056a 0x111463889c71566) (w 0x1544dd87b70876 0x110415789f90086 0x9677780178086 0x30c42238b131821))) (q (q (w 0x136c0a84043895a 0x3c4202ac6e30082 0x16c406f86051cbe 0x4de0798e9a8247) (w 0x283209fc04d0015 0x7340b2416795ee 0x23c32641cd83ae 0x207c48280450c66)) (q (w 0x23e08783ee808b 0xa1e034851909fd 0x37414382d907e5 0x14e444e88ed16ce) (w 0x247448c877b0a6e 0x19b45498ae1122a 0x1e12143c4790c0a 0xabe29b88eb0fba))))) (q (q (q (q (w 0xad61b486fb02cd 0x9402c83e50036 0x265442089ba8583 0x1f44599895b0602) (w 0x9143d986d510ba 0x4341808c76858b 0x21944428915166e 0xa04604854116be)) (q (w 0x26ec4ca89e713de 0xb142cd85b10b4a 0x1b5433682451bc6 0x110400b89f91352) (w 0x2652086c0250582 0x2c4427c42c18582 0x31c2162c44518e2 0x2d7a169c4450bd6))) (q (q (w 0xde460482dd8a82 0x16944e389e713de 0x217448a859b0b62 0x8ec36a866d1f06) (w 0x148c27742ff8502 0xbfc38f82c4863f 0xb044b080b90b1a 0x434012801713f2)) (q (w 0xa0c10b891e821b 0x234c51082d91e72 0x1c8418180cb01ba 0x11e415782870e46) (w 0x1ecc36a866d0c0a 0x85e1bc84110b76 0x2eec2028ef31375 0x26ea141c5bb0036)))) (q (q (q (w 0x277c2dd82831b5a 0x26544d4801b0daa 0x21bc59a80b88507 0x34dc4a7895b1242) (w 0x1ecc4ef85bb130e 0x27e44d482830476 0xa0e0868025002e 0x190464685090c3d)) (q (w 0x30242e384531d2a 0xa1e01283e1002e 0x8a41638f5b027d 0x2484346885d04ee) (w 0x1ea157c5bb0cda 0xb1c28882a10106 0x15ec005804d0062 0x1a2c11484731eb6))) (w 0x19b415789151616 0x1b544dd8217150e 0xc607d8e0913f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,513166082437292778762465653930821398372387),(1,130306959982688),(4,1076490617901981792),(7,5704785945),(9,60480052191273),(10,38085258972453684080091166),(11,15301853280),(12,130306960744544),(13,106115154387097),(14,257522057164194992526507319301),(16,15906611296),(18,15302393982),(19,995351599520677933),(22,71637009173873398717079648),(23,108312969625746),(24,93804457076718766487922030141329394758449577603700747399422386205),(27,4362510361),(28,22064925534484117701410825),(33,71939646524711668490117222),(34,293361379059961811513095010066685330519874565375598596),(35,1071984269495500896),(36,33899228865564602278883924312404107293),(37,815244451555483693),(39,65289410679057909309022236),(42,3657725153406485180094134642357007133549207568),(43,70125113921492577529503783),(45,71637009232424592725155936),(49,73751596286481078164856964),(53,3726625148993857298457),(54,79724056453148),(55,79724055724060),(56,217903743264660562530653118484),(57,77524495597596),(58,477901681393104256815192014892),(59,918813498284212253),(60,918813498284212269),(62,918811848412078109),(63,2361403943108284235792),(66,905310946544566368),(69,8154366159636503633965),(70,3800412115392084123673),(71,9076798001594171465751),(72,589409937000352311808978711283472214949905),(73,129660873150806793201623057),(77,900817243528798345),(79,35667038335312349844840477),(81,7416460415725697441888),(84,12953542710),(86,7379512865139014246445),(89,15237393441090730926099),(90,7969822190145161552008),(91,9003002016999425663123),(92,12953042998),(93,8154330167673459834925),(94,8560320677880999845932),(98,1387141674135920659),(100,9261224891238895829088),(107,30528845324998651228266521),(109,14648101936199520034845),(113,12953509946),(114,84122639949852),(117,99515802738716),(118,117107988783132),(120,4706086065340823882561690524188725),(121,99516071190556),(122,117108257234972),(123,1044961021121700019),(126,1031424931324518553),(127,117107988668444),(128,117110136283164),(130,974901),(131,68916151172327463509745709),(132,4482947377491132819182796351414368),(133,995401631863611488),(134,8412620605257753092141),(137,84628054391811776824156179),(139,11806208974138395402272),(141,310372747230642469118655440029129864618002),(142,1396163716932059167),(143,16321753078515690612342788),(144,14462634679850527547410),(145,3837359663228242919453),(146,70729687520766035332595859),(149,900820541056557159),(150,7969952822024024621084),(152,9113515829011533693075),(155,9002857885317668741148),(156,16845996158),(157,609131183648982553635815882901),(158,36724244032038231895088018309325299808),(159,761197407736316041),(161,11364063644742037381161),(162,421969742210547953280762540967829635670020),(163,238047958835238),(164,586852495436588439004552945705),(165,148568824826174063128862687240),(170,1062942429248536620),(171,2743285699111548520257579277003388536124285077),(172,30528771529025053746700308),(173,60453412270721807450022025),(175,972894631259013216),(176,12953190454),(179,70124486759219517795139687),(181,534850550051423518200377278596),(182,959372835649953836),(189,87421577486364),(190,4362575925),(191,102814740275228),(192,120406926319644),(193,120409073868828),(194,529902718866360812090367869054),(195,986391685037711405),(196,1031430430157873305),(197,4624884611591830072173177302851613),(198,981886983952621597),(199,176616994671336776666936687901183828524805379934486556),(200,864795044786577437),(202,102761941677051503249170459),(205,6715371504199302348853),(207,31435797944143149596647453),(208,386578382959300113187698798991781612724244),(209,56221765911540056162213929),(210,534854479650705150191821070483),(211,8449509606301105332326),(212,102266796384383),(213,70124486732194070666453036),(214,995407681258299541),(215,121508719665180),(216,990910676015915104),(217,6936696432327499284508),(218,8117288053044910587932),(219,8117414157133414563868),(220,8117414157133414498332),(221,1031441426146467993),(222,8117414157133011845148),(224,103374594954741094015049759),(225,7084401005247810871325),(226,100615448084504),(228,122610244370528),(229,7416460408577932116064),(230,828749752879448200),(231,35394488646554642525681780549851807769),(232,30528623955072463063556116),(234,122608030015634),(239,84628054247696038992486420),(244,69218862355207165412843616),(246,2375275755993952124310053484815235127613464580),(247,29016581061176261829951504),(248,990902429678772320),(249,534855083855360537176006926472),(250,527420491853323974008933629981),(251,106113677910112),(252,6752233497389389824028),(253,106113677860892),(254,4077180324432435598404958967734317),(255,106113677795356),(256,88520417607708),(257,106113677393948),(259,552187755378171936425761931292),(260,106113677860960),(261,106113677795424),(262,1648386740299612203),(264,1067474621144481888),(265,1324114368425951271),(266,8449568168489088360492),(267,2089338282383645101424596698374173),(269,73753145997634154232348774),(270,8117540276066869051488),(271,959367338091946117),(272,8707908144019612573792),(273,547234786737964196858424402016),(274,9224480056517621768355),(277,89464347776934416151158801),(288,2386442464805975360710536459519041279405498397),(293,12550856830),(294,92919806844972),(295,66497856896837420582068252),(297,99516876611628),(298,125905155678252),(300,99517145063468),(301,73752924506099231457878118),(302,8449514115398290841644),(306,65289853477492267045396524),(307,125906229436460),(308,125905155432492),(310,6641584561993418833965),(311,1026919682362613805),(312,8412471993069535789101),(313,7121289985950198472732),(314,3383639),(317,8707908144019612803168),(321,8412526029665578311725),(323,37887359125357797819178276083316277277),(324,99516675170332),(326,92919941062758),(327,100616656592982),(328,96218610196582),(329,100616656707686),(330,96218475946086),(331,100616522457190),(332,100617059360870),(333,73751374894025347125379100),(334,74355690229874573739974759),(335,819750800968704103),(336,819750800901554279),(338,65289890402499013377245280),(339,402911604487639949898563575517626958413828),(340,31737512881189049751379993),(341,4503227303356097709964104192229404),(342,38386530984999625062400029),(345,35394103090108855724064149988968685584),(346,60755643707609966252720231),(347,102266661478445),(349,105563317854293),(350,35726734780940902424195636068474085429),(351,7859137233649222844564),(353,576942928943622281823312289932),(358,8449424030210529992807),(359,60755311630180694562226272),(361,869298094524801150),(363,126941712551537639015440429),(366,562187348295793580789377449806174127276070),(368,96218744381484),(369,102816082649132),(370,12013019161),(371,102815814148140),(372,129205167022124),(373,71032730632417732812112035),(374,5071186779642752109867098759782503),(375,128452095013248739093880861),(376,968391031161602144),(377,1053944579064422445),(379,574467049492303872373780381740),(381,16473015409773344573355809121082886160958050092347780621590578),(385,17614360282431007803802349858273337364),(386,12913288357932669026327),(387,1697904891965882393),(388,742796666782169733297973993489),(389,564565040150818895572272250908),(390,6493974569610130817120),(391,7416352310089361440864),(392,13909092758696585568276),(393,130304812621868),(394,6936768498718703976492),(395,8707709976289287110700),(396,8707655929794820931628),(397,824258248953741414),(398,8707709976288884260908),(399,128657491894473),(402,468422193693736985),(403,1031424932129874068),(405,130870905910181530754719785),(406,1414163272302936090),(407,564565040593572278542518714396),(408,4624921768232153031584759398793244),(409,12952444979),(416,1022569605905550898165438816306),(417,8117526766917120106592),(420,4706086072897311371058759033307300),(423,4705974641064590297249124884848677),(424,106114751643692),(425,7416388338886380355628),(428,869297541882413084),(429,106114751733804),(430,32522225005060304586645797402168574739234286673924),(431,11879653420),(432,869297544768520236),(433,12953460780),(434,93091014735465544235196441),(437,1414184712846925850),(439,8449514115399096279193),(443,9261296970277437530260),(445,41543364945227193804792254998085148716),(447,4203851100482221824176357747898525441899913237),(448,28683330100590361112347419116522316636333254246404),(453,74357940935341590908985527),(454,75566940623002805772673187),(455,4990076945549871640387038838448275),(456,611611296406903128170872504416),(457,7859159753297432486037),(465,468422193962213401),(469,846777897163456660),(474,69217792367483099657945190),(476,108202698242185890940477463),(484,6368978704955548536533258097369104),(485,74357719601438150637248614),(486,905332388095271008),(487,11364063644742037250073),(502,1697913688058929193),(504,12282224766),(507,12282224705),(508,130857253314761),(509,11585104749883421966362),(510,71939794157208304476209255),(513,58337460013468884593803292),(516,1032472521720003615055436611609),(521,13422501913),(522,1031424932129742981),(525,14610109570293113913372),(527,106115557187628),(528,106115557187612),(529,8707705475438841454636),(530,103916399665180),(531,869294244153565228),(532,106115557138476),(533,106115557138460),(534,106115556016156),(535,103915995889692),(537,851282596234371101),(541,12953542782),(544,12953510014),(545,12953444478),(546,12953313406),(548,129204898570342),(549,135805055344684),(550,12550791294),(552,12282355838),(554,1396176911071617071),(555,100066833317991),(556,609140252142318295131740078227),(557,1031430430090764457),(558,837769597927276671),(560,4706086072897495897044092261384356),(576,102762089264516544027893765),(577,11364063644749822074909),(579,484580203336479633740105084101842656444420),(582,1053962173867958469),(583,4706086069572359507212711395901536),(584,8449433037409784758374),(586,936845490858737766),(592,869295343664463900),(600,13423403111),(601,14362927207),(603,7121271974299058716716),(604,65289927228429318027944084),(605,1044956624216236208),(607,12953509985),(608,106115556130860),(611,11363649242107526488089),(614,35667038249723614080606233),(615,959382731657486380),(617,5071211539351892587326175722651744),(620,1071974922975166560),(621,3657725124163469272825985438473251806911848464),(623,1044961022799683789),(624,8449568162991865798759),(626,8117553799511812325472),(627,427414925729758033086172967957571888758813),(632,11363464595622852796441),(635,12544182333624451440660),(637,26599578012717786016718868),(639,126941195970631135958433804),(640,9003083092240293970125),(641,8191327260608715497568),(654,49183403438341793131292977990675447833),(656,1053962173599522912),(658,14027432032),(660,14027399264),(663,14026940512),(664,941364485729419361),(670,4989970469709138336548312931524710),(671,27204004159657835187290116),(677,75566940623001157109194899),(678,1031441426146467884),(681,107598235323379625314517013),(682,5071211539049771790376663627317345),(683,217895582830901704302031716372),(687,3837314610739093487641),(689,954873082366599253),(690,69219120699707185345888404),(697,604186376438783949220636958920),(698,990910679573102740),(702,3394592769463074332697),(704,1387210943368503321),(705,513186687905433532412139160518914444959780),(707,1058471820808724524),(710,131400095686697),(712,8707800062026131628073),(714,1031449123533430937),(715,3837305606288819126297),(716,8818534573511134920800),(718,12544222867120810532893),(719,869294244153507868),(721,8707908144020015472736),(723,84628386433234242399084569),(727,3726679198787327926308),(731,84627943648301887720202260),(734,84628386370166254490329113),(737,119311441764448),(740,119311441666144),(741,119311441272928),(743,119311307448416),(744,119311307055200),(746,119310501748832),(749,604181237950558181843465830497),(751,8670974138864884252716),(752,4990047234988744256248665376858214),(753,8117540287061851127940),(755,1022641234502095135462077472793),(760,9076897086833958805682),(761,869287645271605344),(763,127556637810790),(764,65289927250955012343316576),(767,1044961021390094432),(769,14228324417),(773,237712598388855278441920086020),(774,121510733455456),(775,130307833151532),(776,3837305605739063255065),(777,121510330736736),(778,1387144423049437220),(779,65288783422201559945838615),(780,8117540287063797440674),(781,564561413557841008172823945312),(782,8781555508725532311654),(783,995415378107310109),(784,619041959436878880845826687143),(785,1099004218328064201),(787,968376735497175136),(789,881478295150072605618696093732),(791,8117553798958835507296),(794,122610245099616),(796,122610244640864),(797,125908041408556),(798,122609976205408),(800,122610245099646),(802,1004422578033639521),(803,1004422578033639551),(804,125907236102188),(808,122610379268192),(811,121510599204960),(814,129207045701728),(815,999920078052524128),(816,4624884616428787774266902621749293),(817,999920078052130912),(818,999920077515260000),(819,999917878492004448),(820,990910679237263456),(825,7933005281335363149977),(827,15369789542),(830,15772442726),(831,9113560869956146217056),(832,3726625148993857298473),(833,89464348029142593159110664),(835,102762568938416952952135700),(838,13208332681419566948390),(848,8449509609049883983916),(851,1062977070777794724),(852,14094316844858177667182),(853,1071984266475348105),(854,1031442519617773607),(855,8449437547608025669768),(859,69218973125745250625986708),(860,8449568162992671047782),(861,131407277252710),(862,869295345543938076),(867,9076870068534930620518),(868,9076870068534930358374),(869,1071984267951915110),(871,7416419872882415575084),(875,206715098947657),(882,51509978307092269850572739081467461636),(884,15638241382),(885,9003042542797995417702),(886,128108473950310),(887,15638012006),(888,15637749862),(894,1049464070926041191),(897,52174673558427725714595725385543155735),(899,1031444725486919776),(909,609140252474319156062939545763),(916,15906725932),(919,8449478081104519176294),(920,15906480172),(921,8560320691627646812204),(922,130307430506541),(925,1612349146651205702),(929,16040943718),(930,16040943742),(933,16040452198),(934,16040452222),(935,131407411134566),(937,131403384602726),(938,1076488965479981159),(949,39549320097733549837842482221934747745),(972,534854781291855219797137703048),(982,8449455562006669238405),(991,31132533345454080179601433),(992,8412683682045311631456),(993,16576921702),(994,767581161927278360864053469188),(995,16577388670),(996,16577650790),(997,16577388646),(1003,841837614647162787488694763540),(1005,5071211541165059937815837818896562),(1007,16846250110),(1008,16846119038),(1009,31434764804860238193000473),(1015,30528070440149266311970841),(1016,7859155248047396642860),(1017,16577716350),(1019,1126035162746568830),(1024,216056316706820),(1025,218255339962372),(1027,126033025614159698469126149),(1029,224852409729028),(1030,224853215133712),(1031,217706389553168),(1032,31435797948646748888268820),(1034,3481897),(1035,3514653),(1036,3542139695506580029456),(1037,3547417),(1040,767539448599723605717449572356),(1041,47189459978138878384724701075998933008),(1042,990902431893364832),(1043,215507366297616),(1045,869297544768987180),(1046,126034501605920164077404172),(1049,14499546213186808733714),(1051,15237406969484752117785),(1057,3514649),(1058,8449478081654275063852),(1059,7971828803990444490275611287429138),(1061,427409608209262990929310593521936714842128),(1062,1031423831812890668),(1063,1062952877159620652),(1064,1769974583719051309),(1065,3547421),(1066,25692736069540179337207812),(1070,486445391383560228),(1071,1693418337855938585),(1076,579426063204390110540220653664),(1079,3547433),(1084,3481901),(1085,3547437),(1086,1693418338057461785),(1087,14610042008051426533401),(1088,1062975419631140960),(1089,3350833),(1091,1099007517064077481),(1096,129207985897574),(1098,3449143),(1102,3383611),(1103,3416379),(1105,40546261367083156262927631633467203680),(1106,3547451),(1107,869295895300276268),(1108,950371684984594581),(1109,1387164214527172653),(1110,1071967224045117542),(1112,3547457),(1114,3837377677628094578708),(1115,3219781),(1118,38883833847283970555225795140625956908),(1120,905316444572622988),(1122,180877582467160),(1123,3514697),(1125,1062977070777671843),(1126,110513872101545),(1127,89464347790447414392070149),(1128,3481959),(1130,3514711),(1132,8215217717723365528774725096161300),(1133,1044961020786016300),(1136,29017208385583305726230532),(1137,869294244153262124),(1138,15906586668),(1142,3514709),(1145,9002857884216949112876),(1147,604183654732200671040645521453),(1148,8671001156069300281388),(1149,170427993726998),(1152,84628054382809525573066757),(1156,4828678943751653043220439213687511945685704724),(1157,4320608862524291282464005604655240),(1159,3837359664329901973529),(1160,3514721),(1161,9003042552144851132460),(1163,1099008066819752038),(1165,89464311009550906924777497),(1168,3383655),(1171,8707894651364685938852),(1172,84628054382817221684649992),(1173,8449514108801690968217),(1178,218256615301124),(1182,8449599694789079015520),(1183,7933005281335362920544),(1185,7416383839136856023180),(1186,1130506872711053460),(1188,75566940582470409327886514),(1190,109961364119641),(1193,3449209),(1198,117661167190105),(1199,8191345281055680061594),(1200,106115422920857),(1201,3383679),(1203,11622020790667822612574),(1207,11585127268431583174698),(1209,105563317854232),(1212,51511966255614090670908775577913057330),(1213,117110136389781),(1215,6715348961458999623708),(1216,777464730242955100531137314820),(1219,1693408991134523433),(1225,109962437927015),(1227,22065110055974098377670681),(1228,8781713139110066520108),(1230,94905362578485730045304845),(1231,12215287927),(1232,64382421166437909583265888),(1237,1062960025931423840),(1238,2693490376279687766041),(1240,4807510502129056086436566025969830),(1244,7896035226495378194534),(1247,138003340689534),(1248,257522056795314166893839196185),(1249,12953460862),(1250,1031425481080111148),(1252,11437445226701668032534),(1255,1062978718166024294),(1256,39715473597214220588024473990514655328),(1258,7969808684294551576709),(1260,102266795630643),(1261,1031441426146468003),(1262,11363464595622852927529),(1265,8117553798962057125984),(1268,73752592536779442850381972),(1269,9224480048271284674723),(1270,14362271847),(1272,959382731389051049),(1274,869298094457823392),(1277,8449568162991462678572),(1278,609131789255712101706524459154),(1281,3726638649896664899604),(1282,117657945514073),(1284,1031445266718949448),(1286,574459795531526292528778248295),(1287,26297272793359132100304921),(1289,8560320691627378516121),(1290,11363577188362316300317),(1291,3416373),(1292,7121258457454271889452),(1293,9076897086833690108051),(1294,3210003715043230982169),(1295,69218973125754596944683156),(1296,3911115109376611991556),(1297,65289853472986468395065491),(1298,3416405),(1300,1387141674270367764),(1301,3481957),(1302,267426484283500700389649825833),(1305,3383607),(1306,206715098832921),(1307,12618036868861838114889),(1311,108202919603130170765549609),(1312,1099004214502015020),(1313,1044961022799421484),(1314,10920801276951391404057),(1316,534850550051423522048869318800),(1317,547234786885538149449778536544),(1318,100067035111527),(1319,11363649245956354228269),(1321,70125409069397757016703121),(1323,1067481769380061280),(1324,15237560108916392214578),(1325,9003002018649833939091),(1326,732891635790272556924393431063),(1327,10330505466592283009044),(1328,4624931672357409889326385618821216),(1329,3547445),(1330,9003002018100078477408),(1331,65289927250954464466985112),(1333,314467297569306890674326806566),(1334,16040050790),(1335,41542837540674451530038806990527070304),(1336,9002997513396912554080),(1337,1108011414159958118),(1338,959370087072440467),(1339,9076770979996407218326),(1340,619044377030187124733630783666),(1341,609131183648982553635815882898),(1342,73752924555641026247819410),(1343,9076770979995400216723),(1344,495452590436966473),(1346,1071967225186164832),(1347,16443154516),(1349,1071986469257093289),(1350,12544222866020157857812),(1352,1603338098971279396),(1353,13134568225872584286281),(1354,468424944620576788),(1355,35667148997762394196836372),(1356,604184865318429938479321849900),(1358,9002880406064584663187),(1359,9002857885867424555155),(1360,465521676315952694070445441068),(1361,12544177830023884120084),(1362,1531271707766587412),(1363,9002997515050206527584),(1364,1031427681110368419),(1365,102258675392541),(1367,35667149038294789903327252),(1368,3416421),(1369,106114751733918),(1373,12953542800),(1374,1099009166331715686),(1375,170427993727014),(1376,65288746551240207293907040),(1377,1387138925356941332),(1378,35667148984234000980934681),(1380,8560320691627378516131),(1381,8449568162993476640921),(1383,99135939067030405934293000),(1384,1031423831812808851),(1385,9002880403315805683756),(1386,15237582615918338859061),(1387,959372835784400924),(1388,85837312243827926678839308),(1389,7221003337553774560498457678463020),(1390,98960409075757),(1393,8560118009301034098824),(1395,75564800543957035869487248),(1397,7646725942633622651467742987976725),(1398,7971828866552503242797710313955362),(1400,8449455562006669197356),(1401,589386341256043423616385643722413902561284),(1402,8707908163813708046537),(1405,1396185707433091094),(1407,11585127268431583133738),(1409,4827787950300406179649483396931681),(1410,1540282755446382614),(1412,35666890729827963559452697),(1413,1603340847884836900),(1414,1022569908321459731210048946198),(1415,6752323570481449033864),(1416,12953460894),(1418,8449581680390569140357),(1419,8707921674611717644457),(1420,1099007517265797316),(1421,11879653534),(1423,3984951630217771130905),(1425,1108014716520284262),(1427,8560320698775009304709),(1428,1031441426146426982),(1429,8449581680390569566304),(1430,125905424130092),(1433,3837319117087701352484),(1437,1693410641006108727),(1438,1396172513025081385),(1439,1031442525658071142),(1442,1387141124380270633),(1445,869297544769216608),(1446,11437512782895236112425),(1447,574473397053909695618212077732),(1448,1062963874758991916),(1449,1062963874222121062),(1450,8191345279403995955228),(1451,206715098931273),(1452,124824727087445609443172371),(1453,1004398384079945824),(1454,84628017435285878737109000),(1455,562187348295793579882683085095202246246438),(1456,13872483023717459632153),(1457,250090185208498722006635028500),(1458,3837319117087701278755),(1460,102762421346442267177951261),(1462,1062975421309165769),(1464,968375087236694163),(1465,9003042556543501631629),(1466,869294245227429932),(1467,8449478083853298319529),(1468,226507315019864),(1469,170981977817176),(1470,64987511238522682488291475),(1472,7969952814325564178460),(1473,9003002018100078125084),(1474,1396163716932059161),(1475,9002970490149880463388),(1477,8449455549359735218220),(1478,126033911292098154030465044),(1479,11363649243207575085076),(1480,16624427273292065200537604),(1481,12544339963460102823956),(1483,1071986467175972960),(1484,11364032074464669016093),(1487,7932901677101242024083),(1492,217895582757101217208311382024),(1494,105557210341421),(1497,227807566732857313112256561172),(1498,869295345543938092),(1499,941364485729394785),(1500,905329639316308121),(1501,869298093518168092),(1503,213857293451268),(1504,1062977068361703526),(1505,905329640255856742),(1506,134701919838310),(1510,10921215660898096848934),(1511,103367511405016791560798230),(1513,463922444504809545),(1514,64987179224166896868991112),(1517,12953510032),(1518,8560284664479895593158),(1519,9076793500193768792262),(1521,1044956624216260784),(1522,70126146975193350909665413),(1523,131407344033895),(1524,99516675203221),(1526,3726638652645578285097),(1527,7121289985950198472800),(1528,3726571098101277630489),(1530,995415378645057565),(1531,1126030763625996414),(1532,6789226074625289781350),(1534,1396172513025105961),(1535,869298094726381664),(1536,1396207701625069618),(1538,8781681621609257156710),(1540,16577650814),(1541,38387305910397901178519568),(1543,7121285487299111747736),(1546,1071986469458567338),(1549,1053954471447281760),(1551,7674714813513627435144),(1552,1071986465028489260),(1553,30575935737406906750176990916942798944),(1554,905329638778912864),(1555,1693418336983523369),(1556,8449410519962276364451),(1557,89464311009554755215458329),(1558,812119194395164532798566768648),(1561,106115154321561),(1562,1396185707433091110),(1564,604184865318429938479321612420),(1565,1693400194034868265),(1569,314463369556517323107945578504),(1571,11363649242107861999621),(1572,126033652970105136648265733),(1573,767561209928672056132652630020),(1574,8781713156154846675041),(1575,8117553799512282366048),(1576,11363577187812694728733),(1577,99517815996548),(1578,9002857885867424636972),(1579,11363577188362316300313),(1581,9003002018100078084192),(1582,89464348029135995418124293),(1583,89464348038156389416509448),(1584,84628386437713650757304337),(1586,1126020867820241055),(1587,31133086752279891898900521),(1588,59489241091243754153706641080367521817),(1590,1062975420101042345),(1591,13909259411126936436756),(1592,12953190526),(1593,74357498213481072429416550),(1594,4828446213876116401538299106672057831812964360),(1595,107598382910851810972770345),(1596,1031441426145919020),(1598,7221379648655221950059385349939220),(1599,477901980746452708171297759273),(1602,12544222869320035377172),(1603,12953510065),(1604,6936804533562298638380),(1605,36876591398275828505264178),(1607,9002880406064719110292),(1608,7099685189522523655457626275430420),(1609,11363442076524398977029),(1610,7121271974300937355292),(1611,32644797613770723289374765),(1612,125906228920364),(1614,11363577188362718978073),(1616,84628054184644544429195281),(1617,767592042776271838820677640217),(1620,10920940892388331905032),(1621,1071984266945257574),(1622,9003074083389556687011),(1623,954878033189175392),(1624,1783461189653897241),(1625,767558489697981452629196275716),(1627,869298094525046944),(1628,869298094457921696),(1629,7969961824275611672678),(1630,1108014716520022118),(1632,12148170884),(1635,130857723297937),(1636,1396172513293557801),(1637,1032473428561955796012945842181),(1638,8707921676258501705872),(1639,69218936178212807294337126),(1640,7220795340956863731536012347850756),(1641,124826092412243085021896759),(1643,11437512782895235981337),(1644,7969898771131109802080),(1646,959369537114906668),(1647,126035018231857714397929491),(1650,13134563722822712401961),(1651,869287647083831422),(1653,12544200349122673451028),(1655,3468379745757912514585),(1656,9076829517442761146470),(1659,7859182270745813352492),(1661,51513588684945883987831368965108867097),(1662,1022435876964696212),(1664,125909316288644),(1666,4949358608175768597010310904315948),(1667,39715433032384131882314864019211755623),(1669,12282388612),(1671,7933059328928937877606),(1672,71637488919836350890975380),(1673,125906229436562),(1674,1387141124380139545),(1675,84628054184646193965113349),(1676,7121271974300803137580),(1677,604183656060523896177241456840),(1681,8707894651364685422636),(1682,828762947690086502),(1683,7261360160768445546277880891457540),(1684,8449568162992670687328),(1685,11363433064927097757721),(1686,8449478083853298245780),(1687,75566940623002805772705955),(1689,1071986467646193708),(1691,4353895527688316682276),(1692,98960140623917),(1694,3136216738748392742934),(1701,604186074354943536047022768328),(1705,604179726793211598816805068946),(1708,103367511432038939215175750),(1711,1099007517063979172),(1712,609131789255712101706524459157),(1713,9002984002601856040981),(1715,846772948220084268),(1718,783719254499467401),(1720,1031449121452834983),(1722,292184982358124542765692166180),(1726,31435871731112846156939289),(1727,1031427680908894356),(1728,128657693253660),(1729,29319144620534637137338409),(1730,11363433064927097757716),(1731,7896107283539995852903),(1734,1693418338057363481),(1740,3984960646214125461545),(1743,103366958029716727928602697),(1744,819752450236145826),(1745,869294245227552870),(1747,574473396648049796948838629472),(1748,107598382910851808959569961),(1754,3984965149813752881188),(1756,35667148997742050480013348),(1757,968391031162069145),(1759,3800484190580187258921),(1760,7221379650771543236786418746949652),(1761,11363649242107258019859),(1762,4787228078621724427730910991917100),(1764,3837337146331765317661),(1765,3837319117087835594788),(1766,94905178111042244170719258),(1768,16845996219),(1770,125905424130194),(1771,75566866754954021261688934),(1772,8560118005452542083217),(1776,7969862727489610219665),(1777,12214247475),(1778,7416419880579332604062),(1779,7416419876731041906841),(1782,534855083523274103454310801556),(1783,11437553330685313736729),(1785,106115490046105),(1786,1058473469204021350),(1788,119997251173940307905888301),(1790,1387141124380196893),(1791,8449545644995675234437),(1792,2089338282383681990406944527196185),(1794,604183655912936430039030988932),(1795,99517145063570),(1796,7859263336088862007444),(1798,527426234952074045781106040964),(1802,32040260867454665727688722),(1803,812120101421584147895967424520),(1804,7121285486198861332524),(1806,102762421346442267177754649),(1807,604184865318240770800217137285),(1809,7121204404911619604625),(1810,574464631308560197744541761668),(1811,102762421305909871135760404),(1812,70125113998062017867710609),(1814,8449568155845845475372),(1815,3800421132487614603289),(1816,107598235323386771469148165),(1819,8449581680390569533588),(1821,8707921676259642646630),(1826,8707894644217054699668),(1828,1126029664987136175),(1829,135805525647535),(1830,1031445275377049801),(1834,99516876472364),(1835,15906676954),(1838,1099007517265797284),(1840,544759813796547567840174211168),(1842,107606942218116409842016276),(1843,534850550051491080441796223129),(1845,1062977068898721937),(1846,130857454641328),(1847,8449599694786998206597),(1850,762603709034301523601597472788),(1852,28412966877251568434323481),(1853,463926292661215268),(1854,1572991),(1856,446491011316805195399534578862154670743560),(1858,1053968221517553861),(1860,1031430429688012966),(1863,4353918045686252249124),(1864,93695551297138414181285892),(1865,1067481769849749549),(1867,1115663763749165848855449471942660),(1868,1099004214166470700),(1869,9002857885317668741268),(1870,60755311598652749063069798),(1872,9002835366218879410324),(1873,125357748953229),(1874,117112149655684),(1878,1396233544712519735),(1879,777464730242932582533000462340),(1880,9002880402215488741524),(1881,1842001386934575125),(1882,1031448573777617060),(1883,11363442076524667445268),(1884,11585037196439035748397),(1886,128657692196892),(1887,8449599696438547783828),(1888,129205166456876),(1889,15906676780),(1890,121510733455388),(1892,756693258285949060),(1893,9002880403315805683860),(1895,584377824357790933357278576736),(1896,9003002018649834406021),(1897,1026932878649893001),(1898,8117526769666704064608),(1899,9002839869819446394901),(1903,12214788199),(1905,1062975420436652134),(1906,819750800968704165),(1907,12544222869319833788445),(1908,4685936913866316767273),(1909,54503702640835042062978554688285376516),(1910,4848070355068280757613172922318951),(1911,1572961),(1912,121510329843740),(1913,30528623901022121380716589),(1914,75566940623001156840759443),(1915,8560320698775345209508),(1916,73752592536779440232890396),(1917,88520954478620),(1919,869298094457921632),(1920,1491063),(1921,15237582595026074394666),(1925,4353791929502516191257),(1927,9076798001594171441248),(1928,206715166064693),(1929,103367511405016790553763859),(1930,1765480330611736622),(1932,1126020311822418016),(1933,1387210944174006292),(1934,936845491261218917),(1935,128657692295196),(1937,11363487112520941248532),(1938,8449437547608159715474),(1941,70125815077932806009831520),(1942,729667262273962068),(1943,12618036868861838139465),(1944,113945095817803035383988232),(1948,13134545706773861965860),(1949,1031442526463664276),(1950,102258943959085),(1953,8080642292567367745632),(1956,11437553339481406758953),(1963,30528771542542449228791813),(1964,13134581738870489555012),(1967,9003015531098185310404),(1972,869298093518168160),(1974,10920801280799883427865),(1975,1071986465498603616),(1978,12953542753),(1979,116561655931021),(1982,4787230567197184505073083910135904),(1984,1531274456680013844),(1988,8191327256760424734816),(1990,1108014716318695526),(1991,31132976130364993710759965),(1992,11363577188362450542617),(1994,106115154321504),(1997,1387155418501259283),(1998,69218382699329952165290086),(2001,114911918612576),(2002,4949472509238775234862699766775945),(2003,1391668913397735465),(2005,8449599696438547390597),(2007,990910679035936864),(2015,128657693253728),(2016,75869098178331381450965140),(2018,14610298713230186733602),(2020,84628054391811776958373896),(2021,68916704772859192939429984),(2022,8449581680389965389993),(2023,905329640255725705),(2027,981896881502994476),(2028,98960409075741),(2029,71335036009419418331635880),(2031,13422501973),(2033,11585127268431583092771),(2034,574473397570472579474476269700),(2036,106114550341728),(2037,14228652184),(2039,1004420926081728608),(2040,122609975935072),(2041,121509792972828),(2042,15237474508084322050083),(2045,13422633001),(2046,125908377215072),(2047,13134550210373220933668),(2050,32039338390617948640468996),(2051,869298094457823328),(2053,999917878290677856),(2054,93697101039816138354270212),(2056,7969961828124573556832),(2059,999913477223743581),(2060,584362711161498060632718368812),(2061,1004423125104984160),(2066,8449626716386238996644),(2067,1103474828042698854),(2072,8449577176790941769861),(2074,118788399289918011688034308),(2075,8449478073406595055712),(2079,70125888882923499357519968),(2082,990909029500059744),(2083,67103500519891230627397728),(2084,131406270922854),(2087,26599061526401721494249513),(2089,95668317397088),(2090,103065279977135281921474582),(2094,64382421166437909448949856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec42882851e29 0x19b449083410d1a 0xc45bc8721094a 0x3ec758828713de) (w 0x85c1bc89e7150e 0x277c2dd89bb138e 0x5c2cf896106d2 0xa0c1f0810d0962)) (q (w 0x6c3d989f90daa 0xb72018c995004a 0x1ee4a78c090b8e 0xde461389ef13ce) (w 0x26ec1408dbf042e 0x167c4b089c70882 0x1b643d989df0b76 0x5c08682830062))) (q (q (w 0xc64fc866d004a 0xe02086c0d11d6d 0x6845c9806505ae 0x2b64069847f0bce) (w 0x22744a981e70c0a 0x28944ad8853129e 0x112032c41112a2 0x179c0a9848510a2)) (q (w 0x38742d380d3151a 0x271a0d0c1e70c0a 0x298c45582178876 0x25f443e828392b6) (w 0x27e44d487b30daa 0xa1e0188025002e 0x11c40ffc1ff18e1 0x54a160c42b055f)))) (q (q (q (w 0xcc26b84d11ac6 0x1da43b8874d141a 0xde474842c58df6 0xb041b38c7085af) (w 0x192160c99507be 0x1584033885d0466 0x18140698ad90342 0x256c429881b0822)) (q (w 0x25644888951144a 0x1f444a78a3319ae 0x1963d985bf0daa 0x1440a98cc11dad) (w 0x14637d82d10066 0x28cc16b808918e1 0x253c42e82470343 0x16fc3d986d50fa2))) (q (q (w 0xb142a28e06848f 0x6844a7405180a2 0x742df87b30fa2 0x1444ef86d50cda) (w 0x2a1c4f382470e3e 0x1f444ad881b00ca 0xda41ef81e7076e 0x1b544be85bf132a)) (q (w 0x26ec10b82c10f66 0xc401280170882 0x271a028c9f9050e 0x28cc00a843b19ae) (w 0x36646dc894f0e42 0x1b544be85bf16c2 0xa04009823b0f66 0xc402884411376))))) (q (q (q (q (w 0x56012801713f2 0x37843fb858b0c89 0x4e439a84451c46 0x39b430e87690a62) (w 0x1bc45368369092a 0x543e18025002e 0x14673c89ee8063 0x1114588861d13bd)) (q (w 0x686370806594da 0x91e12285af00c9 0x26344eb80f50061 0xa1e4e1861c8063) (w 0x944fc86e10062 0x2652160c01514da 0xc2162c4051776 0x2c44599861d0b76))) (q (q (w 0x91422084451bc6 0x5412382c114da 0x9416289f9002e 0x16fc15b8b328063) (w 0x6844be83330876 0x540128017048a 0xa1a018c03113f2 0xa0c613424794da)) (q (w 0x41412389df0b76 0x5401280170062 0xda430e403193f2 0xa0e536899513be) (w 0xccc37085bb1665 0x106412282878506 0x54012801713f2 0x10c4f742b78062)))) (q (q (q (w 0x16fc2d286ef12fa 0xdcc6c18b3313be 0x279c536843b138e 0x106415b86e30246) (w 0x9400b82450062 0xc64d489f9002a 0x97c1d48ef50015 0x19f423882d1095e)) (q (w 0x4e4050809d1646 0x39b43b78e9318e2 0x1bc41b4861d0ed2 0x543e18da314da) (w 0x2654018802507be 0x1bbc2c1861c8087 0x5c2d881070fa2 0x1b8c11d82a30f86))) (q (q (w 0x54536802513f2 0xf22050c0430f6e 0xc246728c770ef2 0x227443d8ab105de) (w 0x253c4ad895112ae 0x91c4ef85bb184e 0x2aac4fc86e30476 0xde402187b70b3e)) (q (w 0x5c01884411376 0x54012843b138e 0x1bbc7358c7084bf 0xb06302809e856f) (w 0x119c485809d0ed9 0xb4c2228c7108d2 0xb0454389e711ee 0x1c7c15b89df015a)))))) (q (q (q (q (q (w 0x11044dd87b704be 0x5c4fc83e10b3e 0x29b402182a30062 0x2e2018c015004a) (w 0x2d82050c0250142 0x10244a884411e02 0x28438f82b713be 0x25f44fc823b002e)) (q (w 0x10c00a80250062 0xd1c5198cb28143 0x1984266894f08fa 0x11044dd87b710be) (w 0x16fc3718db50546 0xc44be824713be 0x27e400b80430476 0xefa056c015004a))) (q (q (w 0x253c1a38a330566 0x1edc1bc885f099a 0x1b8c15184411376 0x1c7c15b89df0b7e) (w 0x25f405089e7015a 0x5c21d89c70062 0x27e40218015004a 0xd44037818e802b)) (q (w 0x10b421d844518e2 0x9ca018c015004a 0x1872021c42d06b6 0xfb4050ca6d06c6) (w 0x3c442d789bb13be 0x265411f84a10dc6 0x31c2056c5b10086 0x924519818fa01a)))) (q (q (q (w 0x1b543e88ac5129e 0xdc44f3897d020a 0x2c7a12fc9a91376 0x97c14181550e3e) (w 0x26541ad82af07b2 0x25f44f385b1085a 0x24d420d425f9352 0x2b14242827386e6)) (q (w 0x1b8c11f89c10b2e 0x117c056897d04be 0x279c2d889a9020a 0x54012801713f2) (w 0x37c7d38b8e815b 0x1e041ba848684bf 0x39d41cd8d170b7a 0x298c40d8ab11b86))) (q (q (w 0x379a15bc95b12a2 0x11e45c689df0452 0x1b543e88aaf12a2 0x16c430280df020a) (w 0x56414142c1932a 0xb46207821682b3 0xd6c1f282c102b2 0x26a430280df132a)) (q (w 0x1b8c11f812282b3 0x5664d481590583 0x54c0ef8ee70089 0x206c512891115da) (w 0x256423c823514c6 0x2abc562895b12a2 0x79c06f81050fa2 0x18141b88f570afa))))) (q (q (q (q (w 0x1b540d041538b66 0x298c241415382a6 0xb6636a8bc28343 0x256c5b4887d13be) (w 0x54c4dd81a111de 0x41401289f9132a 0x5644be82c1002e 0x27e405689a913ce)) (q (w 0x2b600a8025002e 0x6f476288e50061 0x7ec2168c7100de 0x5405680f50086) (w 0x1d3c3644031804a 0x63a0a9c7c30cfa 0x28cc4ad8a63188e 0xf644dd8371129e))) (q (q (w 0x25f4082887d055e 0x26a4216835b0daa 0x3b1410387f682b3 0x23940ff81390a62) (w 0x55421d84b50a0a 0x10b41418a6d092a 0x5643e1899506b6 0x2654018801713f2)) (q (w 0x5560128015015a 0x1a0c0df8b4d0289 0x10ec19e8351138e 0xfa42168105055e) (w 0x16fc1db8a031926 0x253c51986e30546 0x256c5318dc310de 0x26a44be810516c2)))) (q (q (q (w 0x2844ef41458172 0xc40a2815482b3 0x27e400a8025002e 0x266437d8eec8063) (w 0x1c7c4ef80591772 0xa1c36a8b0b1676 0x222c50b8a2b12a2 0x20ac4e3840f1bfa)) (q (w 0x26ec1f2835b08be 0x5400b89950036 0x26a4012803113f2 0xd6c67382c6828b) (w 0x253c5198c0107ca 0x1b5436789df1676 0x6c4dd8371020a 0x26544be83e50452))) (q (q (w 0x11141a741559352 0x25f40aa83e50de2 0x25f40a289a9132a 0x9400a89f9002e) (w 0x217c36a8282828b 0x414012801710fa 0x5560a289f91352 0x256c531843b0b01)) (q (w 0x26a4012814502aa 0x22145cc41458062 0x30242a0843b16be 0x174c4c385a513de) (w 0x25f437189df07da 0x556140866d06e2 0x36fc59d807b13dd 0x1b8c336828102aa))))))) (q (q (q (q (q (q (w 0x2cca03dc37112fa 0x1ec0ac85bb05a2 0x26a411f86e306e2 0x55625f89ba80f7) (w 0xadc5b0407b80f6 0x1ec2df81e701a2 0xc40a286e3047e 0x2b42a789a9020a)) (q (w 0x54012801713f2 0x286438988bc8063 0x31c442780950132 0xf7c21484710876) (w 0x944ca825906b6 0xb4a03dc0150062 0x2564be83e10852 0xf842148c5500c5))) (q (q (w 0x2540184063884e 0x1b9204ac025002a 0x8bc4948e171722 0x2d3423c84090082) (w 0x31a405040999996 0x1b8c04c89df060e 0x248451989510b7e 0x256c437881b129e)) (q (w 0x1edc5b08959118e 0x359c550409986f2 0x1ce72a800b00e6 0x1fc264847d03d9) (w 0x34141148f6d0a3a 0x277c02080730712 0x1b8c151845f0142 0x256c43785bf0282)))) (q (q (q (w 0x335c5a68959118e 0x1edc5b0894f1466 0x279c08088f306c6 0x271c04c8a870852) (w 0xb5a039c9bb0876 0x1cc1408c5d03da 0xa8c04c89e70202 0x253c51985bf0dc6)) (q (w 0x1edc5b0895b10de 0x1ce21d89c71376 0xa8c0f682b30dc9 0x253c51985bf0dc6) (w 0x1ca03fc7b716c2 0x3804050409987a6 0x1b8c584890f13be 0xacc0a640a18f6e))) (q (q (w 0x16fc37182a318c2 0x1edc5b0895b1036 0x30c03f8216815b 0x2844f380ad0182) (w 0x206c04c81e71a2e 0x26ec3db8b6112b6 0x1ca03fc5bf07a6 0x30425b4073876e)) (q (w 0x2844f38a75015a 0x1fc214807303ce 0xc403d80950172 0x54012801713f2) (w 0x10b41b182ae802b 0x961ef8994802f 0xc676285f5036d 0x1ce68d863d204d))))) (q (q (q (q (w 0x1ee6f984350865 0x265203fce7d0029 0x1fe400a40958036 0xfd42f287028133) (w 0x2b54519889d11f6 0x271c44287230fb2 0xb142108a4f192e 0x378c4dd89951776)) (q (w 0x27e4336807f012a 0x14bc03940a1802a 0x3ebc33189ef13ce 0x166c2d485b50cd2) (w 0xb1416789df1de6 0xda41f2810b1376 0x3bec4e98995012a 0x1fec4fc80a10132))) (q (q (w 0x28cc3e24073802a 0x34dc4e3894f08fa 0x277c2098bf110be 0x2b144f38ef1208a) (w 0x80c36a824506e2 0x23345f889de8143 0x26ec8038421138e 0x25f44e989950142)) (q (w 0x1fec3d889f90132 0x27ba050c073002a 0x1a1c3e08a590a6a 0x1b8447689df0fae) (w 0xd945628885111a 0x9143d885b901b2 0x543fd89d313f2 0x30419889ee815b)))) (q (q (q (w 0x28cc5318ac3170a 0x217c202894f12b6 0x3b544ef86e10fc6 0x9143d880ad13ce) (w 0x543fd89d30666 0x277a056c9f9004e 0x401c5e184050fde 0x265419980ad1376)) (q (w 0x28404c897d13a6 0x1fec4fc824500e6 0x1b40054073802a 0x9dc3358abb044e) (w 0x1a3c200817f07fe 0x6f44e381b71b72 0x34e406083011562 0x7447478951080a))) (q (q (w 0x16d423c8c3b0d02 0xa8c05d86e3048a 0x6d400281d48143 0x3ebc2108ea3093e) (w 0x3d41978b810cc6 0x277c05089e70ba2 0x1ec44fc80bb104a 0x3bec151826f002a)) (q (w 0x1fec039809913a6 0xccc56240a1802a 0x303c5ff40ad92fa 0x2e64d689c70842) (w 0x2b44f3904513be 0x1b8c15182450176 0x274c050897d0406 0x27e43fd80730132)))))) (q (q (q (q (q (w 0x1ce4d480150f62 0x2aec21b82bd0481 0xf944dd84330872 0x28620c801b1ed2) (w 0x3e413b82eb0015 0x12f42ba82b101d2 0x1c7c724414588e6 0x1e240438145145a)) (q (w 0x18f4277878b0f1e 0x27bc40a862f1a36 0x2fb44ee85a91116 0x9bc12289bb06e2) (w 0x14bc331815f0dc6 0x1a044f385d10cd2 0x265420c882513be 0x2f6c4fc80bb0412))) (q (q (w 0x279c2e886690a5e 0x265441289df0d02 0x82420c89f90176 0x274c03989f90142) (w 0x28604c80150ff6 0x18944f78e791375 0x40fc3e08bc313ce 0x1c7c0108b0b1daa)) (q (w 0x14a44fc89ab0df6 0x3fa421e819a828b 0x166c4f386691daa 0x2ec37189871b1a) (w 0x277c2948145132a 0x222c5158419048a 0x131c50b895110be 0x25f44fc80150f62)))) (q (q (q (w 0x26400a87fb13a6 0x1ce4d480a100e6 0xec2050c7d919a5 0x8a47258c1502ae) (w 0x11e45498a910e3e 0x51619b83350676 0x247451988c705f5 0x1e24724414d922a)) (q (w 0x2a4c0a2871f0f16 0x18f46608087029a 0x275428b852f09de 0x18bc3348faf0cc6) (w 0x3da41f082090b96 0x6c4dd837906d2 0x16d43708961138e 0x209425889df08f2))) (q (q (w 0x14d464541458216 0xde4336814513de 0x25844e3801b1376 0x20944ef85b50dc2) (w 0x15245be41458216 0x3304005818d01ce 0x18bc33189d50c7a 0x1e54591414d8b96)) (q (w 0x33040058125017e 0x14945f481cd009a 0x76c0eb81d30cca 0x53425785f708ba) (w 0x20940a286f11b46 0x3da4085801b0856 0xf8410487b113f2 0x544b089c70fb2))))) (q (q (q (q (w 0x5160d88a48824b 0x25f44f781c50b96 0x3cbc3f58a3e829b 0x245413a8921029a) (w 0x19b47748f391376 0x16d44fc8995002a 0x2ac4668415793be 0x254406e80cb0c02)) (q (w 0x1f44408809f0e46 0x8ec00a87b1020e 0x11e42da89950dc6 0x2c1204fc9f913be) (w 0xf444b5810f11aa 0x1db439b86bb0fda 0x189432387351d9e 0x14bc1b6857f0cca))) (q (q (w 0x1f2c5ed814d0102 0x55c04f89bb0706 0x265420188250476 0x1ec44fc81250176) (w 0x271c3ec83e10412 0x274c039897d12c2 0x27e00a80990ff6 0x32e07d8e091f49)) (q (w 0x2ec4128ed30685 0x3ec0af816f0196 0x27c54389e70ba2 0x27e44be820907c2) (w 0x543fd89d300e6 0x1aa432f409f8132 0x2a1404585c90e6e 0x296429b811b0a52)))) (q (q (q (w 0x253c4f7896316b2 0x1ec41bc8d8d064a 0x153c00a87d90282 0x27e436a866d0b72) (w 0x1cdc4b3832c8117 0x8cc17e83fd200a 0x2a4438f87230e42 0x543ec87b10d16)) (q (w 0x32e4fc86d50cda 0x23b475787831c4d 0x27e448a891d113a 0x405c18140dd802a) (w 0x1a2c06587210c4a 0x204105852f01ba 0x11e436a866d0112 0x277c00e8bdb13f2))) (q (q (w 0x1b5404589bb119a 0x271c55589f90cda 0x27c06985b91696 0x1cc1ef8369192a) (w 0x26400a87fb13a6 0x19940ed845c8117 0x26ac5e180090e96 0x2d2c2948c25150a)) (q (w 0xbf4781400987be 0x3634408818b129e 0x16e40a080150f62 0x277c23c86e101a6) (w 0x4d42ec40cb93f2 0x26c470380211f5e 0xc6c5fc84690b46 0x26ec77f82930892)))))))) (q (q (q (q (q (q (q (w 0x22c37880090196 0x271c04f81410a9e 0x2d2c1b48c951556 0x543fd89d307be) (w 0x191a045c09900e6 0x197c24681f714ca 0x173c39a870d208a 0x14a454289ab00b6)) (q (w 0x16e04c8073002a 0x37342f281110a7d 0x22740508afb1fc6 0x1f44192894f1466) (w 0x2863ec87b106f2 0x57c145871b09dd 0x18d41058e070016 0x1f347878bdb1446))) (q (q (w 0x87c1c183df0b86 0x1d541fe40cb93e2 0x37600a84ed0e6a 0x168c03e82c3057d) (w 0x199401686130ada 0x14bc15280dd0c8e 0x545ed843f087a 0x3bfc1ef8369192a)) (q (w 0x3e54039821f0132 0x7405089bb0196 0x27e433686d50962 0xda464a8aab138e) (w 0x27c20983df1696 0x2a1c4f3805b13be 0x1fec4e980730116 0x186200ec099002a)))) (q (q (q (w 0xc944f785c30a82 0x271c04f8379004e 0x277c37083df1696 0x22c54389e700b6) (w 0x274c00e8da313f2 0x1cc04c80150ff6 0x295c1d388a2804f 0x11245fc800b0b46)) (q (w 0x26ec77f821f13e2 0x743788da3004e 0xda40458a8713ce 0x1fec4e9807307be) (w 0x288200ec099002a 0x1f6400085e719be 0x1c8c21a86bd138e 0x19b4046885d1376))) (q (q (w 0x8ec3fd89d300e6 0x16e46658a25129e 0x36344a88ab119ca 0x1b8c04f80150f62) (w 0x26400e899513f2 0x26ec38f827a8003 0x189429a80d706ba 0x1f04377903f13de)) (q (w 0x2ec03984b50a52 0x9d411d87fb13a6 0x25446658ab1129e 0x1b8c00a87b11b1a) (w 0x27e404c801d132a 0x6000809f0b72 0x147c338884711b9 0x1a3c06385530e46))))) (q (q (q (q (w 0x11e40e88e8f0992 0x8ac00089df0082 0x21bc5128ab1118e 0x36344ad895112b2) (w 0x27c00a87b10b72 0x744ca86e30476 0x522000c9f90132 0x1cdc4f7876d0c6a)) (q (w 0x5041db801301ae 0x9e31289f90dc6 0x2c44013843d1375 0x411432f81f71fd2) (w 0x27e405d85290b9e 0x279c04f801d132a 0x543fd89d30002 0x2a044f740278132))) (q (q (w 0xcf43b48a650e6e 0x34dc266871f08e6 0x104c4ef86fd10ba 0x2ec3d8866d004e) (w 0x744ca823b013e 0x44f38a8713f2 0x26400a87fb13a6 0x3ffc416402780e6)) (q (w 0x6640ce885108ee 0x209c0f786291816 0x3a044f781c101ae 0x15426d81dd029e) (w 0xcfc020823b0ff6 0x9d451984cd068e 0x256c437881b129e 0x2ac46728959118e)))) (q (q (q (w 0x543d887d112a2 0x9c202ac9f90dc6 0x26e453d8ecb000a 0x1f2c2348e810276) (w 0x26ec1c183d31dfe 0x231c158827700aa 0x1044ad895910de 0x3b5420989df0fa2)) (q (w 0x454389e7004e 0x2ec4ca823b0dc6 0x1cc04f8141003a 0x27e404c87fb13a6) (w 0x3252000c0150f62 0x411200ec3df06d2 0x3f6a013c2031de2 0x14940fb8fe91622))) (q (q (w 0x170c2b98d1b1f5e 0x2b142dc8db480ab 0x1ce16f83fa80b7 0x10a45ba83df0725) (w 0x379431c865e8117 0x26ac17b802111ca 0x277c29485cf0df6 0x160450b895110be)) (q (w 0x401c1ec8e19085a 0x26a400a87b113f2 0x13ea04fc0010116 0x77431a89ef0b5a) (w 0x8447286690cbe 0x9c2e789ab01a2 0x404589a90a52 0x1602050c09f1376)))))) (q (q (q (q (q (w 0xdc44fc8c470f8a 0x19a41c88d608177 0x80c198815f0cc6 0x170c25880bb1de2) (w 0x13c421640bb8a82 0xc944f740c7880a 0x1b841b880bb0197 0x298c063894f1466)) (q (w 0x1ec44ef885f12b6 0x26a44be89bb002a 0x13ba05dc00113f2 0x149479540c794c2) (w 0x239471d40d78c26 0x170c06b8a61018e 0x2ec06586f10002 0xdc405089df0dc2))) (q (q (w 0x27e44be809f1376 0x22e000808b1352 0x934164875f0631 0x127c2ba80e90016) (w 0xcdc19a8c2300ee 0x20940ed852f010e 0x10c0af86630cd2 0x8241f2801b0216)) (q (w 0x26541b1808b0ba2 0x400a87fb13a6 0x1ca43a18c208117 0xf94104861a813f) (w 0x5cc41981208143 0x23ec1fa80b102ee 0xde4519889d14b2 0x117419d8d328163)))) (q (q (q (w 0x400a81db0ca2 0x10b477d832e8177 0x1cc403b40c78002 0x94c1708315062e) (w 0x41142f18fe90416 0x173c132802706c6 0x3fc00540cb8852 0xd640de40d781da)) (q (w 0x3a409389a081bb 0x2c1b9897e820f 0x3fc0768a030736 0x27e411f80010182) (w 0x16042608bfe81db 0x298c11f80011bfa 0x27e43718f1112b6 0x27bc6f789c681ff))) (q (q (w 0x80c076833101ba 0x3fc778842d1376 0xe54000801507d2 0x298c4a78a330546) (w 0x25f42098f1112b6 0x3764fc808b0dc6 0x38c4191893510fd 0x47b68a4514be)) (q (w 0x1e044ad886f1036 0x1b8c4a88ab1047e 0x256c531839b13f2 0x2f6a076c9f9047e) (w 0x10b410181bd00de 0x3b406080d11de2 0x104c78880dd13be 0x27e404586e30002))))) (q (q (q (q (w 0x66c3e040dd92fa 0x271c20789f913de 0xfa407f83610b5a 0x37404582a3072a) (w 0xd32076c97d0002 0x220c0a5868303c6 0x137445f810f0066 0x9fc25184a714ee)) (q (w 0x1db439b86b30e76 0x19b4548871f08e6 0x27bc3e087cd0c56 0x20545158b330b5a) (w 0x222c1b9840f1242 0x10d45cc89c7110a 0x1ec422f80d101da 0x22c11f86e3002a))) (q (q (w 0x173c25a897d13f2 0x374000852906c6 0x3952013c0dd004e 0x1eac67b8ad301de) (w 0x10a4101830a81bb 0x108c00540ed8002 0x8a402a87f1005a 0x53c5ae84db13de)) (q (w 0x1eac37182a31942 0x21bc40d804101da 0x309c4ac88c712b6 0x1ec420989f90116) (w 0x3744dd8cdd002a 0x54207fc00106c6 0x9e408c880310fe 0x3db452289ef0646)))) (q (q (q (w 0xecc70282290b86 0x3fc06080c3019e 0x133c1c28cdd1376 0x406e84290f56) (w 0x21bc40d804101da 0x22c4ef8c2712b6 0x30e00a87b10826 0x1542c9802d0175)) (q (w 0x1f2408785c30a82 0x37bc7a48afb13de 0x1eac15189bb138e 0x309c4a78a3301ba) (w 0x1ec4209808b13be 0x9c4d480c3002a 0x164202ac97d0002 0xd8c06585290042))) (q (q (w 0x26a406e89bb00aa 0x9e013808b0002 0x210c1fa819302a1 0x2e144498899113e) (w 0x1042d581191886 0x5b44d4405586f2 0x183409e8fd68187 0x27e455d852f0cd2)) (q (w 0x17440af808b0546 0x32e00080270412 0x128c6d484f50985 0x29dc70a803909ce) (w 0x5dc0b987c90cde 0x27bc058810f02ea 0x9e413e88fb07ea 0x22744638a2b0b52))))))) (q (q (q (q (q (q (w 0x372c0cd8a6b1466 0x103c442888d1116 0x32c4e38b990fb2 0xa8c2a789bb06e2) (w 0x543d885d10282 0x30c4fc823f0dc6 0x277c000808b004e 0x399c111821c8073)) (q (w 0x22c151803907b6 0xe601382090ba2 0x1cdc22b83db1495 0x84277876d139e) (w 0xe441285290c1a 0xa8c000836302be 0x9c10485d10116 0x3bc441280c68073))) (q (q (w 0x9e03f80270072 0x1eac2f1810313d1 0x2b9c0bf800a8073 0x2c615d89e68117) (w 0xf9455d861711f5 0x271c4f785cb132a 0x298c4a78a3318a2 0x20944ef40c392b6)) (q (w 0x32e4fc86e1018f 0x16d45b180c30fa1 0x42c20289df0196 0xd8c4ca8bef0142) (w 0x26a404a80df1376 0x543d889f90002 0x22d4063409580fe 0x1b8c03f80df047e)))) (q (q (q (w 0x3f2c4f740a193f2 0x30e01389f904be 0x30c4dd893f13dd 0x22d42fe89df1b92) (w 0x26a406f823f0142 0x27e404a86e300fe 0x25603f800111c6 0x3d644838c910fd9)) (q (w 0x26ec510880303be 0x258c40d8a251562 0x92411a877b0a72 0x253c4ad8951200e) (w 0x22d4202819f152e 0x1b8423c885f132a 0x18244d489df00d6 0x543d889f90c02))) (q (q (w 0x25f406985b900fe 0x31bc42f406b812a 0x1ac4ef80a188f2 0x16e400a87b113f2) (w 0x1ae04a897d01a6 0x2cc52c87d51441 0x37040cb85510d12 0x298c5128ab11f22)) (q (w 0x256c4a88249046a 0x27e46c6805b129e 0x34c2dc80150f62 0x16e1b886090c02) (w 0x40fc4f7862519dd 0xdc402d86d50f82 0x25f44fc90071376 0x1c7c37d85fd012a))))) (q (q (q (q (w 0x1fc000852916a2 0x40fc460901a80b7 0x184436a8f1d184a 0x239402d84c10626) (w 0x14a44ca8b510df6 0x27e42fe89a906c6 0x1fc04a806b12fa 0xb644dd405b8002)) (q (w 0x278c4f7857d152a 0x26545a8802111ca 0x1ac02d89a90a52 0x34c03f800113f2) (w 0x160202dc09512fa 0x1fc4d48a030152 0x256c53180d30b72 0x16c4fc86e31b1a))) (q (q (w 0x2544be80150f62 0x1c7c42788a680b7 0x8a44ca818b07be 0x27e44ef86e1116a) (w 0x16c21480150f62 0x34c2dc807f0002 0x2a12035c09512fa 0x26541ef8d190676)) (q (w 0x1fc000805b00d6 0x2862dc80a080d7 0x2b3c117853911c1 0x31f47328e270992) (w 0x2ac44ef84790082 0x32844ac88c71996 0x2544512895b1036 0x1b8c00a87b10fa2)))) (q (q (q (w 0x34c2dc89f900d6 0x115a054c09512fa 0x1dc43b686ef0e6e 0x4641be88208167) (w 0x30e4a78a33060e 0x30c01089e313dd 0x26ec0ef80b311ca 0x2a41b18bb50a52)) (q (w 0x254440d8ccb1942 0x16e406987d112b6 0x543d8800112fa 0xa8c02d809500fe) (w 0x16e4fc806b0dc6 0x16c035c02713cd 0x16c00e899480b7 0x7600a87fb13a6))) (q (q (w 0x92429b85390c15 0x11e445a8a97046a 0x13f44d589df0dc2 0x18e422e40958e3e) (w 0x26ac332833b11ca 0x2c7c4ef8529150a 0x1ec44fc85fd012a 0x16e410189f5002a)) (q (w 0xd8c5f7897d01b2 0x2a6000805b085a 0x1bec3348f4317c5 0x27bc4ef85c90a52) (w 0x28606c857d0142 0x2aec4ef806f1181 0x28404a80a9163e 0x25f44dd85b901b2)))))) (q (q (q (q (q (w 0xd8c4ca8bef13ea 0x543d889f91352 0x80c000842d003a 0x543fd89d300b6) (w 0x6cc0bf84b6803b 0x26a41ac83e101e6 0x9cc2cb4095885a 0x42dc8ccb158a)) (q (w 0x8fc37180150f62 0x30b44ef40a193f2 0x3f2c45d803b0956 0x3ab481a8c4b0746) (w 0x26a465c89bb0346 0x10b43fd89c70142 0x28cc02d82030002 0x231c4a88ccb129e))) (q (q (w 0x543d887d112b2 0x1b8c4be85b9004e 0x6ca013c9f9003a 0x2b6c17384010512) (w 0x26ec0448cb30f02 0x10d41ac89a91576 0x332c01380a106c6 0x253c4a88a331562)) (q (w 0x1fec4be85b90fa2 0x7437180150f62 0x80c000842d13f2 0x19bc039402780b6) (w 0x2d34347817110e6 0x227455881b71006 0x334070837f1466 0x22d44a789510182)))) (q (q (q (w 0x277c23c8c3b0d02 0x80c37187b1104a 0x5425089bb0fb2 0x26a411f805b085a) (w 0x74013800111c6 0x2bac45a401593f2 0x277c2da84791876 0x2ec7be85030a52)) (q (w 0x542fe8f1f0042 0x238c25089a9047e 0x16c00089c706c6 0x27e400e86e30546) (w 0x3b0478f4015804e 0x277c0b18e7b0cd2 0x8fc2978943183e 0x2ffc04a83591576))) (q (q (w 0x27e4013801506c6 0x80c000842d003a 0x264035807f00b6 0x562838bb68003) (w 0x4bc0d28d251aa5 0x6c1ed85c71a1e 0x9e3428000803b 0x4080842b1a59)) (q (w 0x12bc3208ef680b7 0x20c1b688ad1dca 0x4e436486c70fee 0x137c3e18a6d18e2) (w 0x1ae00086770dd2 0x3b0c1b189d10ed1 0x1ce0008ffd0dd2 0x306a03fca6d0d8d))))) (q (q (q (q (w 0x19dc37484df1646 0x204ac0010f86 0x3af473740999932 0x23cc578800b0b0e) (w 0x38b43d3854f0202 0x32644d440a18002 0x39bc66040a98002 0x1a6c5e040b38002)) (q (w 0x2dc37481a9010e 0x9ac005817f02f6 0x80c0db80b30766 0x35fc3d387f91de2) (w 0x1ac000842b0202 0x6b430c405b80b6 0xec4230828d0ad6 0x33045948e250932))) (q (q (w 0x2c9c13083df0d46 0x433b87a70dda 0x1563ec8054816f 0xecc202841d138e) (w 0x1e9c62d80b313de 0x1ba472e40b38002 0x184c27780bb8002 0x26ec3d380b30c1a)) (q (w 0x277c0a080b7132a 0x201a059c0011a52 0x230c579823900ce 0x3cac28b84c91192) (w 0x1a8c01084730ade 0x19dc3d386e9122e 0x30e00080c10082 0x2ca063caf312b5)))) (q (q (q (w 0x3fec02d89bb0186 0x34a44ef8413132a 0x40a080b70ff2 0x13bc33f8df48167) (w 0x19dc6e881870f4a 0x32f2061c0010dd2 0xb42778bc11dca 0x1f242e18c5b154e)) (q (w 0x2c0778d290f4e 0x19dc26f826b04ae 0x152065c0010dd2 0x30a02ac9c71556) (w 0x32c4f78055083a 0x2c75286e909be 0x2cc13582571982 0x1e9c3fc8d2913be))) (q (q (w 0x265402d89bb0cee 0x1560008141016e 0x72430685430fb5 0x16e00087a70fc2) (w 0x2a405b805500d5 0x1ae202ac9a90282 0x375c3d284af0a8a 0x29b426f81390d8e)) (q (w 0x1f0c33b87a70dd2 0x2ce73e80a98002 0x26a402a89d305ca 0x4a414883b480ab) (w 0x12e40b48ded1566 0x171c1f280f503f6 0xa3467840b78002 0x2dc3ca8ea5095e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb459387a7170e 0x30e00081bb0cee 0x10ca03fc4af00fd 0x1b22065c2d30876) (w 0x29b474c84df0ed6 0x19dc3d386e91d86 0xec2066c0010f86 0xf8c1308ad118a6)) (q (w 0x19dc3d386ed164e 0x11a067c00101f6 0x3efc6fa87431b42 0x3bdc13582570bc6) (w 0x174406786770dd2 0x3ec3d38a711a52 0x40c400540cf8002 0x1e8c1c48387095e))) (q (q (w 0x29b40548a130d8e 0x43e186770dd2 0x26a44be80cf0ff2 0xf6412d405580aa) (w 0xe2a067c0011786 0x37600087a70a86 0x3b600087a70bb5 0x3b8c2e98b191a21)) (q (w 0x437487a70926 0x4463a582f281ff 0x208dc7a70001 0x124c00041218df2) (w 0x4d63d48000824b 0x209ec2610001 0x1bdc00040bd817a 0x52e76180008293)))) (q (q (q (w 0x20a6ca430001 0x19ec00041578cf2 0x57e353800082b3 0x20b1c6a50001) (w 0x1a74000416d8d3e 0x5c624d800082df 0x20b9c6970001 0x1cb400041758d36)) (q (w 0x62e013848a82ef 0x2013c0270911 0x1bd40004193892e 0x66612b8000832f) (w 0x20cdc26b0001 0x944000419d84c6 0x68e3518000833f 0x20d2c7270001))) (q (q (w 0x2c9c00041ad938a 0x6fe5bb80008363 0x20e0c9270001 0x236c00041c59292) (w 0x7466518000839b 0x20ebc6230001 0x2bd400041df9a5a 0x7b654c800083c7)) (q (w 0x20f7ce1f0001 0x37fc00041f79baa 0x7fe554800083f7 0x2103cb730001) (w 0x2c5c000420b9cae 0x87e7448000843b 0x2111ce4d0001 0x2c54000422b9d0a))))) (q (q (q (q (w 0x8ce61c8000845f 0x211ace450001 0x232c0004239943e 0x8fe68980008477) (w 0x2120cb8b0001 0x3eac00042458692 0x9366a580008493 0x2128cfcd0001)) (q (w 0x192400042538a9a 0x966656800084af 0x212fc3f90001 0x18ec000426194f2) (w 0x996357800084c7 0x2135c3270001 0x245c000426f86ee 0x9ce350800084e3))) (q (q (w 0x213cc9130001 0x1ba4000427b9852 0x9fe63c800084fb 0x2143cb3f0001) (w 0x333c000428b9d7e 0xa465948000851b 0x210ac2150001 0x19dc00042af969e)) (q (w 0xace60280008563 0x215bc72f0001 0x2db400042bb9d6a 0xafe20a8000857b) (w 0x2160c7ad0001 0x2c6400042c39f3a 0xb1e2708000858b 0x2167cbe50001)))) (q (q (q (w 0x124400042d1909a 0x86e10d800085b3 0x216ecad10001 0x221c00042df8aca) (w 0xb9e448800085c3 0x2175cef70001 0x1c1c00042efa04a 0xbee81b800085ef)) (q (w 0x2166c2cd0001 0x1ab400042fd8a02 0xc06771800085ff 0x2181c92b0001) (w 0x29f4000430793b6 0x3f607e80008617 0x2189cd2f0001 0x29040004315871a))) (q (q (w 0xc8637580008637 0x212dc25b0001 0x211400043239c6e 0xca649e8000864f) (w 0x2197ca090001 0x3444000433191f2 0x95612a80008667 0x219ac7330001)) (q (w 0x348c0004337957a 0xd064408000867b 0x21a1c44b0001 0x624000426784ce) (w 0xd1e57880008313 0x21a4c5950001 0x2cb4000425d84ba 0xd3e35b8000869b)))))) (q (q (q (q (q (w 0x2134c2690001 0x27ec000435193d6 0xd66565800086ab 0x21aecf3b0001) (w 0x17fc000436188c2 0x6ee0dd800086cb 0x21b3ca730001 0x35fc00043759e4a)) (q (w 0xdf674c800086ef 0x21bfc45b0001 0x31b4000438b9abe 0xe465648000871b) (w 0x21c9cda70001 0x3e3400041a7834e 0xea624780008733 0x21dacffd0001))) (q (q (w 0x2cac00043bb8b0e 0xf0e26f8000877f 0x20f4c1e90001 0xdec00040f181e2) (w 0xf167f2800086f7 0x207bc0f70001 0xdbc00043c99a02 0x66b8800086df)) (q (w 0x3a940778fc10a95 0xe44190820b0016 0xac408d81250602 0x2dc4639439184fa) (w 0xc321e8c7cb0562 0xa647f48bdb06da 0x2c030807d07a2 0x66c0d1429984fa)))) (q (q (q (w 0x4421e8c11b02e2 0xa5c65582270176 0x1fe45a582990332 0xf4c19382b70562) (w 0x41a088c27d0706 0x3b2c0cc800b0ff2 0xe441e8811101f6 0xac408d827d0786)) (q (w 0x2a456b83d30f96 0x2a602a89a90706 0x8ac27787310381 0x4461ea825a820f) (w 0x26a41c180a90165 0x1fe4039405580aa 0xc4a054c11b0636 0x60c0dc40b38fce))) (q (q (w 0x170c62741b98842 0x18d41b38b548383 0x257a12dc7c90b86 0x150c21081830062) (w 0x1cfc31687ec8063 0xfd475c82d502f2 0xc44e387d912de 0x3acc40189411092)) (q (w 0xe5c06080d50462 0x227c4b48a29018a 0x2e144498895142e 0x413c4ca825b13de) (w 0x104c02a8371020a 0x153c75e85dd12fa 0x277c3fc82030176 0x9f4175811b0522))))) (q (q (q (q (w 0x3caa062c9bb0562 0xc455d80970ade 0x31420689c70372 0x153c75e87f90406) (w 0x68c17580bb00aa 0xc613e811b0562 0xbec50e81c113dd 0x1fe48278021132a)) (q (w 0x277c20980310832 0x46c148827105d6 0xdc44be80a90562 0xc613e80551376) (w 0x35c5c28c5b13dd 0x2654442819f1466 0xdc408d904f072e 0x3bc44ef82291376))) (q (q (w 0x25e4be83b50826 0x37d4005818709dd 0xfa415c81b1033e 0x101420689c717fe) (w 0xe543fc83b5012e 0x25e13e82b10786 0x3cac331852f1fdd 0x412402340bb84fa)) (q (w 0x170c1b380bb0c1a 0xda417d89ef0f92 0x277c4cb8995143a 0x25c20c87f9076a) (w 0x9f41e180310452 0xdc44be80a90562 0x1b2a018c0551376 0x18e42578087052a)))) (q (q (q (w 0x46c18d8072812f 0x1d6404b8f2c80e7 0x296c31786630a5e 0xbac0108a711e56) (w 0x46c2a7827d04e2 0xa4410485d10562 0xa2c0b985e0812f 0x3bc45c08b830f2a)) (q (w 0xac408d80c3170e 0x25e477240c38ba2 0x82c2778bc11bea 0x26ec15883c3076a) (w 0x46c53882090ba2 0xe5c4428a3304fa 0xdc408280c30832 0x30e04b82291376))) (q (q (w 0x18342d4862f13dd 0x37d44ef84ef209e 0x265413e83c3076a 0x1064796819f0432) (w 0x25c06180f501d2 0xdc43fc82090152 0xac42a780311376 0xdc4e9403180aa)) (q (w 0x1540188973012f 0xc60188e7c8153 0x1f7c3a7862102a5 0x46c472816f0456) (w 0x1fda061c34d0562 0x46c1be40c58c82 0x4162f9806a81ab 0xf0c06181391e31))))))) (q (q (q (q (q (q (w 0x12ba061c2b104fa 0xf0c04a8c1b0cba 0x35204ac3b50562 0x10479840c38186) (w 0x29ba06acc270dce 0x26020a9c5430b86 0x1944e94179913e 0x19625a897d006e)) (q (w 0x1b1c1058641095d 0xcdc09c8c4d0fee 0x1f0c1588a6d04fa 0x2a408d80650363) (w 0xbdc105406580aa 0x19408241b98602 0x25f402a803713a6 0xe3c11540658152))) (q (q (w 0x37410d84ee8153 0x26b44e3827d0786 0x1fe403989d281bb 0x12ba039c055006e) (w 0xac4180816f0152 0x372054c7cb0236 0x26541ca87cb0562 0x46c01b89d3019e)) (q (w 0x33c0dc89de819f 0x1fe402a806500e6 0x274c032844112fa 0xde4be8055006e) (w 0x196297836d0549 0x20410287f90ba2 0xdc018801d17b6 0x204032401d8236)))) (q (q (q (w 0xdc0dd81a68063 0x9b414b839880cb 0x342c2f882eb09de 0x4bc2a08593045e) (w 0x1943e580370236 0x1ce13e82b10786 0x33200ec01d1cf9 0x7408d831b04fe)) (q (w 0x2cc117800a819b 0x2ce08d85431436 0x30e00e80cd0185 0xf9425780cb016d) (w 0x9f403586c70376 0x1f0c01b82b114da 0x30c00e8055072a 0xac136406b9dde))) (q (q (w 0x1ac13e80948057 0x2a4005406b803a 0x1b1c09c833d06f6 0xf0c0a5837d1956) (w 0x46c1588a6d04fa 0x256035801d0f86 0x1ce01b85c700e5 0x12bc148802b01fd)) (q (w 0x9f465586c700e6 0x1f0c01b82b114da 0x25402a839500ca 0x5aa00ec01d00d6) (w 0x46c2bb87991c1a 0x3ddc18e402b8492 0x8dc1cd4037839a 0x11cc0af405586e2))))) (q (q (q (q (w 0x4e4062820a80cb 0x29b41b48e6d0ed2 0xa0a035c6f10f86 0x12d403f40738546) (w 0x1bc43e182b100e6 0x1da2035c7f900d6 0x29b413e814b06c6 0x1cc5a2821680e7)) (q (w 0x277c61d895b14c6 0x26a44f38995048e 0x1ae035801d0ff2 0x7fc1c481ef0015) (w 0xf7c09a81bf03be 0x1fe09a81b080e7 0x7fc1d5819b0015 0x1fa04aca9d01e6))) (q (q (w 0x1ae03587f9048e 0x10a41938c891981 0x1ae0358eee80ff 0x3faa054c47302c5) (w 0x744f340b7803a 0x25f467789ee8187 0x40fc79586250b92 0x30c29489ab0042)) (q (w 0x3a72062c3710de2 0x2d4027800b033e 0x80c1f285d500b2 0x26a406289ba809f) (w 0x39f4027c06b009e 0x13c18780b6816b 0x82a027c06b016a 0x14bc5a980211cc2)))) (q (q (q (w 0x13c101801d1576 0x1ac2108f6900d6 0x3162168272816b 0xbfc43188d90fd9) (w 0x30d41f98d8d0426 0x22744b188ed12a2 0x285c4f781151466 0x283c69e8885111a)) (q (w 0x1f64062840d1f22 0x26ec4e3856301b2 0x26a44ec89e712fa 0xa8c00e899f00d6) (w 0xaaa062c0b5009e 0x1f241b3845d03b6 0x574571800a8197 0x1e433181b501ca))) (q (q (w 0x117404081db03a6 0xb3c06584af0bee 0x3da41b4810b06ca 0x10c1f282030de2) (w 0x13c03580b5018a 0x29b426940b59cfa 0x4e2062c7c30562 0x1e241588a6d05fa)) (q (w 0x13c05a80c5818a 0x1dc2027c06b0de2 0x2d629483630296 0xea2065c6ef00d6) (w 0x27bc066c28d000e 0xdc411b8ac50552 0x279c4be89bb132a 0x13c4cf806b003a)))))) (q (q (q (q (q (w 0x32e4d480cb0dde 0x209429482e71e3d 0x39f403580cb019f 0x1b1c33f86ca8197) (w 0x2a9206ec27d0562 0x21a070c47b01c2 0x14bc78f84ef18ca 0x1dc43c4878d0e86)) (q (w 0x7b45e083650ed2 0xac40a5827d06c6 0x396065801d00d6 0x32f43a58f1f0175) (w 0x172c3e482770d92 0x80c15889ef077a 0x13ba05dc27d12fa 0x6dc0c1846b06ca))) (q (q (w 0x12bc06e87431e3e 0x9f45ff80bb0afe 0x298c4e38ac30182 0x256c5628d391466) (w 0x8dc63f904f129e 0xdc437385b51876 0x279c4dd89df132a 0x1ac10189a901ca)) (q (w 0x32c027801d133e 0x91c062404f9cfa 0x31205dc06b04fa 0x13c05d40cb84fa) (w 0x7c40018b968177 0x274c007897d14da 0x3bec065801d13ce 0x279c4e9800f12fa)))) (q (q (q (w 0x74035804f0176 0x3da416780488007 0x3e1f2836906ca 0x19944f1862500a1) (w 0xd0420c80210416 0xbec1b480b50a52 0x279c37880f112fa 0x107c6e24049803a)) (q (w 0x9cc5e28f77093a 0xd940a58257013e 0x1bc400e82b103da 0x274c024835b069a) (w 0x7dc0af404f8ff6 0x15842c984730266 0x18f463285fd0cae 0x1e243c6808709de))) (q (q (w 0x2a2c126852f0e86 0x744f382b10ee2 0xd9c378836906ca 0xab44e340518f92) (w 0xacc63282770fce 0x151c2978759010e 0x144010820b1cc2 0x28744f787c906ce)) (q (w 0x23b417d800f12fa 0x13c20c8eb7111a 0x37c02489df0b6a 0x1bc44f389bb13a6) (w 0x26a43fd800300d6 0x2d44e9400f803a 0x332024c6ef0ff6 0x20944be404f8dde))))) (q (q (q (q (w 0x3e0459985fd0552 0x23b402789ef0b42 0x10644ee8237111a 0x26543fd89d30092) (w 0xdc400e89e701be 0x52c01b40499376 0x7413e8363006f 0x36141cd80518452)) (q (w 0x30ec63f895b14c6 0x1244ef8ffb0b6a 0x274c4ca80df06e2 0x1fec00789e71376) (w 0x26a4001801d00d6 0x97c1738c1a8007 0x29b413e80c50a52 0xe0358003001f))) (q (q (w 0x992024c42b00e5 0x241b483c50046 0xac437881a3003a 0x39f41ef8135027a) (w 0x932004c00300d6 0x3fcc01080791cd6 0x7415881b70366 0x3ac12740238406)) (q (w 0x1e613e839280e7 0x46431290551549 0x411c060809f8a6a 0x3dc02783b313de) (w 0x279c4be85b91376 0x842158203003a 0xac40d1847304e2 0x6f205dc13504fa)))) (q (q (q (w 0x9141578f77073e 0x9c40d180210176 0x80c09a801d0562 0x21a05dc27d0856) (w 0x5ec0d4820b1782 0x2c011817f0302 0x2ec0cc819b0512 0x10ac3d8813504fa)) (q (w 0x27c82340238132 0x26ec0278c2513de 0x744f3897d0b72 0x309c00680c6813f) (w 0x27c4ef8ffb078a 0x9c40d1802108e6 0x16e44dd8995026a 0x25f400e89e701a6))) (q (q (w 0x27e13e82b1029a 0x224c01d803502f1 0x279c06981d11886 0x10740c34035803a) (w 0xb9c2778035138e 0x13c0eb852913de 0x5344ca89bb026a 0x254201ac27d0562)) (q (w 0x3fec613895b1212 0x66c005803513be 0x9f40a6809f0332 0x26ec4ca87b10562) (w 0x279c01180d30b72 0x252011c97d003a 0xd61f081350856 0x1824567851b09fd)))))))) (q (q (q (q (w 0xb6c802803f08ea 0xfd44ce8fe31d5e 0x227462488c715fe 0x253c4a8895912a6) (w 0x16d461383790fb2 0x277c7fd89c71556 0x279c3d880791696 0x18c4dd8995003a)) (q (w 0x8c01a83e1026a 0xc03580091cfa 0xe2407583468007 0x1ac001800e8013) (w 0x64c134815e8007 0xb0c0fb8dd88047 0xa4c37883d917b6 0x1b1c39b87ec8077))) (q (q (w 0x17244f78d590946 0x258c81f8f2b0c4a 0xb9c4428f1f04ea 0x1f6405a8529168a) (w 0x25f44e389950b72 0x2f0c21a80c31352 0xc3e582b10dde 0x14201fc7f90f62)) (q (w 0x1b9c4d68ac5085a 0x277c1b9803b132a 0x26a44f3897d138e 0x74001803f086a) (w 0xfe3fd89d30f62 0x24044f785350329 0xf1c7578dcd050e 0x2d46128433196e)))) (q (w 0x227442188ed1942 0x103c64e8885111a 0x10d44e383730fb2 0x25f44ca80df0b72) (w 0x1bbc5e189e71352 0xfc3fc801d0006 0x9f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124806784991399),(1,1491046),(4,846776245613330460),(7,8456552544),(9,60480052191273),(10,114912388030561),(11,869295891608338460),(12,130306960744544),(13,106115154387097),(14,1744998),(16,15906611296),(17,1062977068898230316),(18,106115288703016),(19,1459208065542299652),(21,299484376387275118667611302350487674847378),(22,71637009173873398717079648),(23,108312969625746),(24,7969957316276394270816),(26,106115020038172),(27,70125519857959036362457132),(28,8117540287063193460898),(29,900826040628486246),(31,810731504334061596),(33,869287647083069468),(34,293361379059961811513095010066685330519874565375598596),(35,1071984269495500896),(36,8560158544997020672028),(37,815244451555483693),(39,7416460411325570343014),(42,11363442076524667543572),(43,70125113921492577529503783),(45,74357276821026439290667104),(50,129757942677573),(54,79724056453148),(55,79724055724060),(56,217903743264660562530653118484),(57,66497856896848966259466268),(58,477901681393104256815192014892),(59,918813498284212253),(61,7121267470150010249245),(62,918811848412078109),(63,869295895300218924),(66,905310946544566368),(69,5071067922891538746515989394915356),(70,3800412115392084123673),(71,9076798001594171465751),(72,589409937000352311808978711283472214949905),(73,129660873150806793201623057),(75,12885336089),(76,12147540012),(77,900817243528798345),(80,959370086869991452),(81,7416460415725697441888),(84,1099008066618425413),(86,58336279138086201722314788),(88,116561118691455),(89,74357276821028090907418777),(90,1044945627421343788),(91,12886147174),(92,262727898300690830603202053524272718250009),(94,1044938478650007596),(100,9261224891238895829088),(103,7416460396478807670812),(106,35666558634389793803673625),(107,117108861214748),(109,14648101936199520034845),(112,12544177830024219893765),(113,12953509946),(118,66498779292607692693209185),(121,99516071190556),(122,117108257234972),(123,127556839186611),(126,100616656674969),(128,117110136283164),(131,8634094159872918847532),(132,4482947377491132819182796351414368),(133,995401631863611488),(134,11363442076524667445273),(136,9002911928513197318246),(137,84628054391811776824156179),(139,11806208974138395402272),(141,2007253),(142,1396163716932059167),(143,16321753078515690612342788),(144,15638012073),(145,3837359663228242919453),(146,14295834821),(149,900820541056557159),(150,7969952822024024621084),(152,9113515829011533693075),(154,2007221),(155,9002857885317668741148),(156,16845996158),(157,609131183648982553635815882901),(158,12148088997),(159,761197407736316041),(161,11364063644742037381161),(162,4462664963353418916790444152242272),(163,238047958835238),(164,1908905),(165,1941548),(169,5071147160726824856537094866272352),(170,12952805430),(171,1925347),(172,1859747),(173,60453412270721807450022025),(175,129757942939812),(176,12953190454),(177,1099008066618687652),(179,70124486759219517795139687),(182,1099008067021586596),(184,14295801989),(185,15637979301),(186,15906414757),(187,1941709),(190,4362575925),(191,102814740275228),(192,120406926319644),(194,529902718866360812090367869054),(196,106115490029721),(197,1459212463857246212),(198,981886983952621597),(199,767581159676775583871488172036),(200,864795044786577437),(201,13490495621),(203,1908937),(204,12148056227),(205,12148056197),(206,11342749829),(207,11342749859),(208,15975749663177209978909),(209,1099005867595432100),(210,1941739),(211,900820542130692198),(213,70124486732194070666453036),(214,101166412267564),(215,121508719665180),(217,6936696432327499284508),(223,869298094323679401),(225,7084401005247810871325),(226,9224480051570021122226),(228,122610244370528),(229,7416460408577932116064),(231,35394488646554642525681780549851807769),(234,122608030015634),(235,134155586871497),(239,869298094323605652),(241,1062977070576607433),(244,7859182269645160915040),(249,534855083855360537176006926472),(250,527420491853323974008933629981),(252,6752233497389389824028),(253,936859236700594309),(254,4077180324432435598404958967734317),(255,103366442524835),(256,88520417607708),(257,106113677393948),(259,1099002567651000461),(260,106113677860960),(261,1941722),(262,1648386740299612203),(264,1067474621144481888),(266,959382730113720364),(267,12953043002),(270,1062978718971535529),(271,106115020169382),(272,8707908144019612573792),(273,120960709206217),(274,9224480056517621768355),(277,128657491927237),(281,73753035303672658330419332),(282,1062966623537930388),(284,7969952817076692754580),(285,129757942816931),(287,12148056210),(288,846763600760578092),(291,110513871634534),(293,12550856830),(296,972894630990749865),(297,117111478624300),(298,11074297900),(299,13154721836),(300,1099008064605159587),(302,905329639316201516),(304,75566940505900419368132786),(305,13960028204),(306,828761849051029640),(307,12148056108),(309,100617462030484),(311,1130524467044769940),(314,3383639),(316,1098998169000501292),(317,801734203301724323),(318,1908838),(323,118210990227558),(324,99516675170332),(325,990910679573143700),(327,100616656592982),(329,100616656707686),(331,100616522457190),(333,73751374894025347125379100),(334,74355690229874573739974759),(335,819750800968704103),(336,819750800901554279),(339,402911604487639949898563575517626958413828),(344,1859686),(346,60755643707609966252720231),(349,124259109773476),(350,129757540425929),(351,100617461899397),(352,846776247694598277),(354,134156191072452),(355,959377232891158631),(358,815244451555352679),(359,8560118009301034016901),(360,99517145047084),(361,869298094524801150),(363,93695551315155561469837316),(364,824251650810118246),(366,99517144965267),(367,8117526769665093959828),(368,134156190654633),(369,102816082649132),(370,12013019161),(371,15772287078),(372,129205167022124),(373,1044959372995371172),(374,5071186779642752109867098759782503),(375,1017930627264356516),(376,968391031161602144),(377,1053944579064422445),(379,120410819076192),(385,905323042716328089),(386,12913288357932669026327),(387,117111478624419),(388,742796666782169733297973993489),(389,9002961470857877291154),(390,6493974569610130817120),(392,13909092758696585568276),(394,9224480056517621899427),(395,8707709976289287110700),(396,8707655929794820931628),(398,8707709976288884260908),(399,128657491894473),(400,1098988822144786534),(401,972894631594893460),(402,468422193693736985),(403,869295895300423724),(404,990909030104375392),(405,130870905910181530754719785),(406,1414163272302936090),(407,120952051105864),(408,1058463023575244844),(409,8744810652012683796628),(410,1044952225296973868),(414,1062973771168653356),(416,129755862401120),(417,16577273900),(420,124808865587353),(422,11342749740),(423,7969952807730374058132),(424,1126035160867184803),(425,7416388338886380355628),(426,959377232488038444),(428,959377234502000793),(429,106114751733804),(430,118211795820692),(431,11879653420),(432,574472490544070969979357773988),(433,12953460780),(434,127557107581024),(437,1414184712846925850),(439,905329640121639065),(442,828761849185075346),(443,103366241050772),(447,106115422920873),(448,28683330100590361112347419116522316636333254246404),(453,134156190556324),(454,129756332302505),(465,468422193962213401),(469,846777897163456660),(474,14295834720),(476,108202698242185890940477463),(477,129206911541292),(479,972894631594926176),(482,70126036420842893163659396),(484,15234908292),(485,74357719601438150637248614),(486,905332388095271008),(487,11364063644742037250073),(502,1697913688058929193),(504,12282224766),(507,12282224705),(521,13422501913),(530,103916399665180),(532,106115557138476),(533,106115557138460),(534,106115556016156),(535,103915995889692),(537,851282596234371101),(541,12953542782),(544,12953510014),(545,12953444478),(550,12550791294),(552,12282355838),(554,1396176911071617071),(555,100066833317991),(556,609140252142318295131740078227),(576,102762089264516544027893765),(592,869295343664463900),(600,13423403111),(601,14362927207),(605,1044956624216236208),(607,12953509985),(608,106115556130860),(620,1071974922975166560),(626,8117553799511812325472),(635,12544182333624451440660),(641,8191327260608715497568),(656,1053962173599522912),(660,14027399264),(663,14026940512),(664,941364485729419361),(670,4989970469709138336548312931524710),(682,5071211539049771790376663627317345),(683,217895582830901704302031716372),(687,3837314610739093487641),(689,954873082366599253),(698,990910679573102740),(702,3394592769463074332697),(710,131400095686697),(715,3837305606288819126297),(716,8818534573511134920800),(718,12544222867120810532893),(721,8707908144020015472736),(723,84628386433234242399084569),(731,84627943648301887720202260),(734,84628386370166254490329113),(737,119311441764448),(740,119311441666144),(741,119311441272928),(743,119311307448416),(744,119311307055200),(746,119310501748832),(751,8670974138864884252716),(755,1022641234502095135462077472793),(760,9076897086833958805682),(764,65289927250955012343316576),(769,14228324417),(775,130307833151532),(776,3837305605739063255065),(777,121510330736736),(778,1387144423049437220),(783,995415378107310109),(787,968376735497175136),(791,8117553798958835507296),(794,122610245099616),(796,122610244640864),(798,122609976205408),(800,122610245099646),(814,129207045701728),(815,999920078052524128),(817,999920078052130912),(818,999920077515260000),(819,999917878492004448),(820,990910679237263456),(825,7933005281335363149977),(853,1071984266475348105),(862,869295345543938076),(875,206715098947657),(887,15638012006),(916,15906725932),(930,16040943742),(934,16040452222),(937,131403384602726),(938,1076488965479981159),(991,31132533345454080179601433),(994,767581161927278360864053469188),(995,16577388670),(997,16577388646),(1007,16846250110),(1008,16846119038),(1017,16577716350),(1019,1126035162746568830),(1024,216056316706820),(1025,218255339962372),(1029,224852409729028),(1030,224853215133712),(1031,217706389553168),(1034,3481897),(1035,3514653),(1036,3542139695506580029456),(1037,3547417),(1041,47189459978138878384724701075998933008),(1042,990902431893364832),(1051,15237406969484752117785),(1057,3514649),(1061,427409608209262990929310593521936714842128),(1066,25692736069540179337207812),(1076,579426063204390110540220653664),(1079,3547433),(1084,3481901),(1086,1693418338057461785),(1102,3383611),(1103,3416379),(1106,3547451),(1108,950371684984594581),(1112,3547457),(1115,3219781),(1120,905316444572622988),(1122,180877582467160),(1123,3514697),(1127,89464347790447414392070149),(1128,3481959),(1142,3514709),(1160,3514721),(1165,89464311009550906924777497),(1168,3383655),(1186,1130506872711053460),(1190,109961364119641),(1193,3449209),(1198,117661167190105),(1200,106115422920857),(1207,11585127268431583174698),(1213,117110136389781),(1225,109962437927015),(1237,1062960025931423840),(1247,138003340689534),(1252,11437445226701668032534),(1260,102266795630643),(1262,11363464595622852927529),(1265,8117553798962057125984),(1270,14362271847),(1274,869298094457823392),(1278,609131789255712101706524459154),(1282,117657945514073),(1286,574459795531526292528778248295),(1287,26297272793359132100304921),(1290,11363577188362316300317),(1291,3416373),(1298,3416405),(1300,1387141674270367764),(1305,3383607),(1306,206715098832921),(1307,12618036868861838114889),(1311,108202919603130170765549609),(1318,100067035111527),(1321,70125409069397757016703121),(1325,9003002018649833939091),(1326,732891635790272556924393431063),(1327,10330505466592283009044),(1329,3547445),(1331,65289927250954464466985112),(1334,16040050790),(1335,41542837540674451530038806990527070304),(1336,9002997513396912554080),(1343,9076770979995400216723),(1346,1071967225186164832),(1350,12544222866020157857812),(1359,9002857885867424555155),(1361,12544177830023884120084),(1365,102258675392541),(1373,12953542800),(1375,170427993727014),(1376,65288746551240207293907040),(1377,1387138925356941332),(1378,35667148984234000980934681),(1387,959372835784400924),(1388,85837312243827926678839308),(1390,98960409075757),(1409,4827787950300406179649483396931681),(1412,35666890729827963559452697),(1414,1022569908321459731210048946198),(1415,6752323570481449033864),(1416,12953460894),(1421,11879653534),(1433,3837319117087701352484),(1437,1693410641006108727),(1438,1396172513025081385),(1442,1387141124380270633),(1445,869297544769216608),(1446,11437512782895236112425),(1451,206715098931273),(1453,1004398384079945824),(1458,3837319117087701278755),(1469,170981977817176),(1473,9003002018100078125084),(1480,16624427273292065200537604),(1487,7932901677101242024083),(1492,217895582757101217208311382024),(1494,105557210341421),(1497,227807566732857313112256561172),(1503,213857293451268),(1510,10921215660898096848934),(1511,103367511405016791560798230),(1513,463922444504809545),(1514,64987179224166896868991112),(1517,12953510032),(1518,8560284664479895593158),(1519,9076793500193768792262),(1523,131407344033895),(1530,995415378645057565),(1531,1126030763625996414),(1534,1396172513025105961),(1536,1396207701625069618),(1540,16577650814),(1554,905329638778912864),(1555,1693418336983523369),(1557,89464311009554755215458329),(1561,106115154321561),(1562,1396185707433091110),(1565,1693400194034868265),(1572,126033652970105136648265733),(1577,99517815996548),(1579,11363577188362316300313),(1581,9003002018100078084192),(1583,89464348038156389416509448),(1584,84628386437713650757304337),(1587,31133086752279891898900521),(1592,12953190526),(1594,4828446213876116401538299106672057831812964360),(1602,12544222869320035377172),(1603,12953510065),(1607,9002880406064719110292),(1609,11363442076524398977029),(1614,11363577188362718978073),(1616,84628054184644544429195281),(1620,10920940892388331905032),(1621,1071984266945257574),(1623,954878033189175392),(1624,1783461189653897241),(1629,7969961824275611672678),(1632,12148170884),(1635,130857723297937),(1636,1396172513293557801),(1638,8707921676258501705872),(1643,11437512782895235981337),(1644,7969898771131109802080),(1653,12544200349122673451028),(1661,51513588684945883987831368965108867097),(1662,1022435876964696212),(1667,39715433032384131882314864019211755623),(1669,12282388612),(1674,1387141124380139545),(1675,84628054184646193965113349),(1683,7261360160768445546277880891457540),(1685,11363433064927097757721),(1692,98960140623917),(1708,103367511432038939215175750),(1718,783719254499467401),(1722,292184982358124542765692166180),(1726,31435871731112846156939289),(1728,128657693253660),(1730,11363433064927097757716),(1731,7896107283539995852903),(1743,103366958029716727928602697),(1757,968391031162069145),(1765,3837319117087835594788),(1768,16845996219),(1777,12214247475),(1785,106115490046105),(1788,119997251173940307905888301),(1790,1387141124380196893),(1803,812120101421584147895967424520),(1812,70125113998062017867710609),(1815,3800421132487614603289),(1845,1062977068898721937),(1854,1572991),(1867,1115663763749165848855449471942660),(1869,9002857885317668741268),(1872,9002835366218879410324),(1874,117112149655684),(1879,777464730242932582533000462340),(1880,9002880402215488741524),(1883,11363442076524667445268),(1886,128657692196892),(1890,121510733455388),(1892,756693258285949060),(1893,9002880403315805683860),(1896,9003002018649834406021),(1903,12214788199),(1908,4685936913866316767273),(1909,54503702640835042062978554688285376516),(1911,1572961),(1912,121510329843740),(1916,73752592536779440232890396),(1917,88520954478620),(1919,869298094457921632),(1925,4353791929502516191257),(1927,9076798001594171441248),(1928,206715166064693),(1929,103367511405016790553763859),(1933,1387210944174006292),(1935,128657692295196),(1937,11363487112520941248532),(1942,729667262273962068),(1950,102258943959085),(1956,11437553339481406758953),(1967,9003015531098185310404),(1972,869298093518168160),(1975,1071986465498603616),(1978,12953542753),(1979,116561655931021),(1988,8191327256760424734816),(1991,31132976130364993710759965),(1997,1387155418501259283),(2001,114911918612576),(2018,14610298713230186733602),(2020,84628054391811776958373896),(2023,905329640255725705),(2028,98960409075741),(2031,13422501973),(2033,11585127268431583092771),(2036,106114550341728),(2037,14228652184),(2040,122609975935072),(2042,15237474508084322050083),(2045,13422633001),(2051,869298094457823328),(2053,999917878290677856),(2056,7969961828124573556832),(2060,584362711161498060632718368812),(2083,67103500519891230627397728),(2087,26599061526401721494249513),(2089,95668317397088),(2094,64382421166437909448949856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2654373861101c5 0x279c4d4897d13be 0x74001804f0076 0xee3fd89d3007e) (w 0xf2a01fc2370b2d 0x13e3e582b10ea6 0x3bbc001803b0881 0x33a01dc03b001e)) (q (w 0x146123803b0ff2 0x6c4ca81430941 0x277c61d895b14c6 0x744d489e7132a) (w 0x14401d80030036 0x1ec37780b480a3 0x144001803b0ff2 0x9f40a5822080c7))) (q (q (w 0x30ec4ad8a631b0a 0x279c4ca89df01be 0x7403187f91352 0x14401d80030036) (w 0xb6201dc0030882 0x39f2028c1a700b2 0xc145e740638076 0xec777800e80d7)) (q (w 0x7fc144400f80c6 0xf4c21583af0077 0x4ea031c383026a 0x44413583d5050e) (w 0xe0c09a87cb0526 0x7403180b080f3 0x39f203dc00f0006 0x1ec0798e9b0856)))) (q (q (q (w 0x1ee001800f026a 0xc03d8441016d 0x2c3c04d86aa812b 0x13c043800b0a7a) (w 0xfdc0fc8a6d04fa 0xafc03d87cb13a6 0x10ac750819900a2 0xc04a80f31d36)) (q (w 0x2a027c00f026a 0xa1c2e482971976 0x642f8904680a3 0xb9c5ed84ef1cd6) (w 0xac4612852903ae 0x1bbc1c187cb003a 0x1fe409a832100a2 0x3f8c05788028033))) (q (q (w 0x2d2c20289c71d5e 0x16dc0a7880f1dfe 0x206c0488c49067e 0x256c4a88c75113a) (w 0x3fec6138041129e 0x34c3fc801913be 0x279c4be89950b72 0x1f2c00e83d3064e)) (q (w 0x1ec403c8383026a 0x3faa00cc01d0162 0x3c00e80190882 0xbca00cc04f0006) (w 0xa5c65582270e32 0x1bbc29e800b0332 0x1fc15f87cb0562 0x814040808307ae))))) (q (q (q (q (w 0x62420e838317b6 0x1dc422c820a80a3 0x2c0938b0f013a 0xdb41e28199074e) (w 0xac40c4805104fa 0xafc09a87cb003a 0x761c18bdb040a 0x70c54f40519cfa)) (q (w 0x2a03cc3d7026a 0x1e4536827d1956 0x14400e82bf0132 0xc007804f0032) (w 0xe9c054855c8007 0x674752400f8182 0x49408d82df0af6 0x1c442aa4019860e))) (q (q (w 0x643fc8d81043a 0x7618380d706ba 0x35c00c8ec50415 0x48400e879303c6) (w 0xeec3074019860e 0x1e7c2a18ea5067a 0x9e200ec11b0af6 0x3b1406080d700aa)) (q (w 0x27bc1978a6306ba 0xa0443e855f12b6 0x3b7c4ca83710dba 0x12d44be89a91376) (w 0xc00c81250236 0x55c39482bc809f 0x49406b801d1b02 0x56412a82ba803b)))) (q (q (q (w 0x256c5318143003a 0x1ecc2df86dd0fa2 0x13c4be89a9132a 0xc2a00cc0030032) (w 0xaf200ec11b0a8a 0x3b146c081570416 0x404215801d0af6 0x279c00c811b024a)) (q (w 0x26ec04689948033 0x2f4638404f92fa 0xd34090842d0ff2 0x271c774801680a3) (w 0x1441f489bb132a 0xc7ba80190b62 0x31c402b8abe80a3 0x120442540558242))) (q (q (w 0x2afc04485fd050a 0x604638818f0bf6 0x227451987e10c82 0x327444688ed110a) (w 0x15e0018549014e 0xc7a02ac36900a9 0x82c3b4838d0e8a 0x67c0ce800b00ae)) (q (w 0xda466b8c8500aa 0x22344f78a3311da 0x327450787f9110a 0x271c06c89d91a72) (w 0x4844be89a91376 0x13c00185b10f66 0x3dd400c80510006 0x8c005404f897e)))))) (q (q (q (q (q (w 0x1460a581970476 0x142024c1210091 0x6fa004c42b0012 0x323a028c12101ee) (w 0x2344dd83d30076 0x25f40048051132a 0x26001842b026a 0x13a01dc7e106a1)) (q (w 0xcca004c0190012 0x174c07a8235058a 0x279c0cb811b024a 0xd8c0cb87688033) (w 0x115c027c7370296 0xc004825d097e 0xf6c7e78bd480a3 0x1641f282b480af))) (q (q (w 0x271a03dc0090006 0x2654633840d1eea 0x26a42d889bb00f6 0xc004801900a2) (w 0x256c531814280f7 0x6c4ca86dd1e22 0x16c402889a900f6 0xd400180090032)) (q (w 0x65c05a40098012 0x285c4a88f108033 0x19945f381c880a3 0x2a14010820b034a) (w 0x1ee00185291356 0x8dc056407f8406 0x1ecc1da801913ce 0x26a403f89950dba)))) (q (q (q (w 0xa2a040c0090006 0x20e2e78ef10202 0x12603180491329 0x2c4433286390415) (w 0x1cdc3b3876f0042 0x14a40cb89bb0026 0x1af402480030406 0x26ec04680188093)) (q (w 0x12404040638006 0x2403f40498012 0x28c0d7816880ff 0x2c4422b81d907b6) (w 0x843b383410e6e 0x209429481970a06 0x2402485d50406 0x187a004c07f0006))) (q (q (w 0x4f417740498976 0x155c7af808e80ff 0x94c1b484190092 0x16fc09087f91812) (w 0x25f44d480d103ce 0x1714092811b0012 0x318474b40498446 0x272422a8ac31926)) (q (w 0x256c5198a631036 0x115c36e8f11129e 0xc4dd85bf132a 0x224c5128a8c8103) (w 0xd3412b805508e6 0x22dc01340558012 0x15840338069008a 0x244408a853715b2))))) (q (q (q (q (w 0x2ea45d9881711da 0x3adc20c888d0aae 0x279c30287f900aa 0xdc404082a30092) (w 0x16fc2bf84b51376 0x25f44d480d103ce 0x31c2013c4bf0012 0x4f41ef8e290ff2)) (q (w 0x66415d40458242 0x40c077800b0792 0x234027404986ba 0x279c4ca89bb08ae) (w 0x11402484bf0006 0x94a013c97d004e 0x3440f380710832 0x1164d4800902aa))) (q (q (w 0x16744dd81a111dd 0x1144f386050afa 0xf3a022c9a90012 0x1b74788895b14c6) (w 0x34402289950102 0x25f44f789a9140a 0x11600180270012 0x1fc3d0897b0761)) (q (w 0x12609e8135060e 0x23bc40d85a702c1 0x3044f3860519d6 0x3dc71483b10092) (w 0x4d4090813d07be 0x25f401389ef008a 0xde42af40458012 0x1fe4140843b138e)))) (q (q (q (w 0x26544f786dd1376 0x25f402284bf0006 0x11345064027804e 0x6c16983690866) (w 0xc0a022c00307ca 0xf842e6805903e6 0x8a41848822809f 0x52c5a6864b0e3e)) (q (w 0x3c444e382bd0576 0x10ec519881710f2 0x2214446888b12b6 0x1ecc0048a29028e) (w 0x15600182810dba 0x10644e380b304f1 0x1fe46048055081e 0x3040748f2d041e))) (q (q (w 0x88c1ae89950bfa 0x46c09282c70692 0x26ec2e680090a9e 0x1fe402240558006) (w 0x24090805904ba 0x2894693855a808b 0x254411e822d1242 0xa047888123129e)) (q (w 0x37c02289950dba 0x1544f385b10c0a 0x26a425a80091376 0x30cc02b40458006) (w 0x28cc59e4045808a 0xde43e8894f00ab 0x16c436e89c700af 0x279c4ca841d1376))))))) (q (q (q (q (q (q (w 0xd640c4804f0ce6 0xc01387b3008a 0x28cc5fe89ba808b 0x265436e8f11129e) (w 0xc4d485a5058e 0x27bc01387f90882 0x3adc4dd404f808a 0x26a4004801b04ba)) (q (w 0x265436e8f1080b3 0x2894531895100b2 0x279c2ce80df11de 0x9c00489a9009e) (w 0xc02289ef0b4a 0x13c1b78994809f 0x15c4dd4059804e 0x10744e389ef0b4a))) (q (q (w 0x16425f80030dba 0x1144f6804f0312 0x31c2013c003004e 0x173c022cff11f12) (w 0x1261ef8048809f 0x110402bc443053d 0x1660018713044e 0x148426e8ec90cd1)) (q (w 0x8fc081825900b2 0xe43cf87a30a8a 0x49408d83290516 0xe602485cf05ee) (w 0x151411f84650761 0x46c19182390f46 0x19e01383b480b3 0x11601385c90089)))) (q (q (q (w 0x1f433288c116b5 0x26ac0fd8fe902ee 0x14a400c80090396 0xce43aa4069804e) (w 0xb8410f8a8500e3 0x1a203fc003026a 0x1a601389ab0042 0x2f7428185e917e9)) (q (w 0x244128529032e 0x3fa2040c0270baa 0x9c03d8a850676 0x265436e803e80f7) (w 0x2400c841900f6 0xc4be89a9004e 0x1fa00cc06713ce 0x82a01fc019004e))) (q (q (w 0x2c443b8802113c6 0x65c29485c92022 0x11cc162886880f7 0x3bfc03d89ef1546) (w 0x34c09a8027032e 0x254451280030012 0x265436e80630fa2 0x19c4f385b9007e)) (q (w 0x644be87b3004e 0x15c13d40098006 0x6643e381630e26 0x15a4660800b0f4a) (w 0x1f7c02c810301de 0xe430984ef02ae 0x173c02780490966 0x6409a812505ee))))) (q (q (q (q (w 0x6600180270012 0x1a44ca844100c5 0x244be80450966 0xc00c89e7004e) (w 0x20403d84b28013 0x19c0018009004e 0x293402e82ca8013 0xc740b8831700de)) (q (w 0x10b40a58257069a 0x6600183690012 0xd6c1a68149006d 0xde08d8ef8804f) (w 0x4062013c009004d 0x95c0a582c91eee 0xf940a48369069a 0x277a01cc0030012))) (q (q (w 0x64013403f8012 0x5c1f481490033 0x294a00bc7f9085a 0x5b4298874d0002) (w 0xd3413183350ed2 0x1160a5811b0292 0x1144ca85bd12f9 0x5c4f389a906c6)) (q (w 0x1b6c3e8895b1036 0x25343d987f9007e 0x1fe422080030012 0x10140138994808b) (w 0x25f44dd8f8f1612 0x1ecc00b89df1352 0xc022854f0012 0x3b200bc7f90882)))) (q (q (q (w 0x3af401e8e1708e6 0x90c060838b05ae 0x10346e58a290452 0x253c519843b138e) (w 0x2564463895b14c6 0x25343d986db0fa2 0x279c08d897d0012 0x8dc61540278006)) (q (w 0x25f44dd8027132a 0x1f444ad886f0ff2 0x1ecc00b89df0db6 0xc4d48009129a) (w 0x315c69c8216804f 0x256c531802712fa 0x277c6f186db0fa2 0x25343d987f91352))) (q (q (w 0x9e00180170012 0x298c4be810d1375 0x277c36d87d112b6 0x25343d980271352) (w 0x110400180170012 0x1d1468340178ff2 0xf940a483691606 0x2cea013c0030012)) (q (w 0x277c4dd899507da 0x26a400480271326 0x110400187f9002e 0x15400140178ff2) (w 0x62013c7d1129e 0x524021842d17b6 0xbaa00cc2630a5e 0xdc31a8159033e)))))) (q (q (q (q (q (w 0x15047788ed10cc6 0x2e0a01ec11b0b86 0x2652021c11b1de2 0x1da00cc0170032) (w 0xce41508319000e 0x6b416583d9149a 0x145c29784c90066 0xd343b4836508e6)) (q (w 0x52c0a4825704c6 0x1b6c462800306c6 0x1ecc00489df132a 0x6400b80078006) (w 0xe2c31a84ee8033 0x25dc1b2811b1e1e 0x16d40a48343069a 0x104c4ae897512da))) (q (q (w 0x5c00484b10032 0x89200cc00306c6 0x2c08d85410e2e 0x29fc01c82c91a0e) (w 0x6c1f28769059e 0x12c40a48343069a 0xc1b1814b0012 0x644f785cb132a)) (q (w 0x1f144e34019802e 0x2b1462b82431a72 0x1b6c3d98de31376 0x256c531894f1466) (w 0xc00489df16ae 0x21a40d285a28067 0xcc4fa80398006 0x52401e897d13ce)))) (q (q (q (w 0x5c4d489950406 0xe480340338032 0x3441888a348073 0xe44ef897d1376) (w 0xc00b80090292 0x644d48033132a 0x18f4666401993de 0x18bc331820b09de)) (q (w 0x14c1b285cb0216 0xf940a4801b02ce 0x2654001820906d2 0x6600b801913de) (w 0xce209856312ed 0x26ec36d83710649 0xe44d4897d13be 0xc00b80090292))) (q (q (w 0xb2201cc019132a 0x253c1148a331802 0x26ec6f186d71666 0x3da400d83e5080a) (w 0x1b6c2d4814906d2 0x244d489df132a 0x6401c80030f66 0x10d403a4019802e)) (q (w 0x297c26089c703ba 0x298c15180d11a2a 0x104c788895b1036 0x1b744d4800912fa) (w 0x90403040398006 0x2f6c297806f014a 0x80c2168075087e 0x277c15183630072))))) (q (q (q (q (w 0x2e44d440398012 0x25f400489df0546 0x34aa01ec0170072 0xe401e89a900a2) (w 0x5c4be84130dba 0x6401cc0030012 0x4bc0848144807b 0x11610480090b96)) (q (w 0x10e4f3804313dd 0x28cc4a78c3b0dae 0xc25089bb17fa 0x36c7e2896e8093) (w 0x271c6fe840f045a 0x224c55d8a17113e 0x1ce43b68bfd0a5e 0x115c4dd87370e7a))) (q (q (w 0x13e00183630546 0x17445318a1513cd 0xdcc36b803112b6 0x271c4f7840517b6) (w 0xf6c21a80451be6 0xa8c0a58049009e 0xc00489df0412 0x1b5c20c80428093)) (q (w 0x285c4a789dd1876 0x26ec5fe88931466 0x1fac51b40438006 0x24843c08783147e) (w 0x16a44a7904f04ea 0x37cc4f784050dae 0xa8c02183db008a 0x277c4d480490006)))) (q (q (q (w 0x5c00c803d0012 0x1dbc10885988033 0x24638852f071a 0xbc4019403d86d2) (w 0xce00184b112ba 0x32a440588b90315 0x1260a4803c8087 0x641018039132a)) (q (w 0x298c75b404f802e 0x1c3e8895b1376 0x26a401c86db01a2 0x6401987b313be) (w 0x13c00b897d0012 0x6422040078006 0xee41de4007800e 0x253c5868a331242))) (q (q (w 0x1ecc36b84a50b52 0x12201cc0030db6 0x13642c740498412 0x27bc7f88c090b96) (w 0xa0400987370072 0x26544dd804f8006 0x2425889df0092 0xa0401c40498006)) (q (w 0xc4ef899513de 0x1c00c80488073 0x1e00c8441002e 0x2fd200bc06b1ab1) (w 0x172c331900b17be 0xd8200ccff11812 0x2c07d834f070e 0x52416683c90466)))))))) (q (q (q (q (q (q (q (w 0xb7409e81350012 0xc00383e1132a 0x25bc17c891a8093 0x225c3df889f102a) (w 0xa028cf491126 0xbc2bd405380e2 0x1cc1bb801d0766 0xe1409a8ef10202)) (q (w 0x2aec3aa8f6e803b 0xd8c18b82e305d2 0x1c214814b04ce 0x15c40a9402f8006) (w 0x1e4412c82ed0456 0xecc07785c313fa 0x1c20e8385026a 0xc00484b10a82))) (q (q (w 0x9dc5bd8c3480ab 0xdfc10f8413138e 0x277c4ca897d0db6 0xc3dc80070012) (w 0xbc77489c680af 0x243fc897d0826 0x82a017c00300ae 0x2c02a802114de)) (q (w 0x37441d9810301de 0x1c5338135083a 0x170c1df80090962 0x14202ac0030a82) (w 0xc14089c71556 0x5cc6638aba80a3 0xe9462d8579005a 0x4b40288b4b00aa)))) (q (q (q (w 0x2344f385c30a82 0xa8c00381350012 0xc4be80130e6e 0x1fe44be8e2f13de) (w 0xc01f8057005e 0x624003402d9376 0x7a45e6905c805f 0x253c5ab89e701f6)) (q (w 0x3d2444b8a33102a 0x1b7c14083e10ff2 0xc003841d138e 0x26ec0168049005e) (w 0x56c0ef402d807e 0xbe00383df0012 0x99401784690079 0x5241b4800707be))) (q (q (w 0x96422182f4805f 0x12c4178865d1eee 0xc00381350012 0x52c1b18317063a) (w 0x22a401d403d8852 0x68c758820b02ee 0x41508c0902da 0x2c0c6be874d13de)) (q (w 0x52410f836904ee 0x25f44ca8025027a 0x4d4004803f0db6 0x6001802d000e) (w 0xd8c18e80150ed9 0x2413384290296 0x1b40d94015800e 0x33040ea8c7108da))))) (q (q (q (q (w 0xecc1d587f70712 0x10ac21d8135128a 0x8a43df4025800e 0x271c0038101004a) (w 0x38bc4f78c090876 0x542012c003007e 0x226440a884314ba 0xee0018041112e)) (q (w 0x210c0498d171721 0x33ec432886d1fea 0x79c01d8b4d0782 0x5404689e7004a) (w 0x1ecc21d89c706f2 0x1cdc1408009129a 0x25f4001803f0026 0x2652000c02d0002))) (q (q (w 0x4e0168001005e 0x279c04682670079 0x38bc4f782f10c4e 0x1c00484b1007e) (w 0x44be80030546 0x64dd8013005a 0xde401340138092 0x277c20e85bb138e)) (q (w 0x1ecc00380090312 0xc00986dd0002 0x1fcc13040159376 0x3a941d086670af2) (w 0x66c0c4805f013a 0x174482e8a710332 0x2406480fb03d2 0x82400383e1026a)))) (q (q (q (w 0xd400c8038804b 0x9410480090962 0x5400380010546 0x26ec0018013005a) (w 0x1dbc04e805c8003 0x9941358053003e 0xe2c10f83690292 0xf4c09a8009027a)) (q (w 0x1f2009c0070002 0x10ac09b4015840e 0x660008007026a 0x1fe400fc4410001) (w 0x119c234830c804b 0x1c0008eff17b6 0xb603e8027804a 0x3e8c0b981750ee1))) (q (q (w 0x4d476580250af6 0x52017c001000e 0xe0c1e98327026a 0x3b2a00ac0070002) (w 0x199201ac19b0206 0x3e8c0c685f50bde 0x49c3ca8131017e 0x321c0004039853a)) (q (w 0xbc309802c8077 0x3b2c0cc8ea50076 0xe0c1e98327026a 0x94000800715ae) (w 0xf2400a8026805b 0x18401683a701de 0x4c0008eff15ae 0xb60048025000e)))))) (q (q (q (q (q (w 0x400381350069 0xcac1c0402d805a 0x32842f3885509ee 0x289462485b7029e) (w 0x254444e8ff51036 0x1043e8894f12b6 0x264c2b180d30fb2 0xfc20289c7132a)) (q (w 0x3bfc5a5801313ce 0xc9c1db80090d7a 0x1c000838307a6 0xb43dc802512fa) (w 0x2a004c01f0006 0x4d475081990072 0x400d82bf0706 0x1c4b082090032))) (q (q (w 0x4e0018009004a 0x2f6c013815d0061 0x6c1e980450412 0xe9c07383c9002a) (w 0xafc0128eff0026 0x2400c8001000e 0x404b89a88003 0x2600089d2800f)) (q (w 0xa6a009c0011cf9 0x22a00ac1350202 0x740cc819b0402 0xb9400a826f084a) (w 0x1f7c5fb40158202 0x33f408340198e8a 0x173c1aa833112f6 0x6e133812505ee)))) (q (q (q (w 0x25f200ec5cf04a1 0x1ff40044007800e 0x1c21780a0803f 0x271c1d189ba804b) (w 0xb64588462804f 0x26543d9895b184d 0x27bc36d802704d6 0x544ef813518b6)) (q (w 0x4c04180331de2 0x240038101003e 0x834358402f8006 0x23d4196836b11a2) (w 0x25040a78f130156 0x32c440682a71006 0x317c65481eb03c2 0x2294437802d119e))) (q (q (w 0xd14020802f1036 0x1294013826b132a 0x277c4e389ef0db6 0x5462d80331e7a) (w 0x40477880250106 0x1ecc00381350026 0x560018009003e 0x6144dd81cf004d)) (q (w 0x99c004801503ca 0x12c417889ef0db6 0x7c00d89df0026 0x92a012c003000e) (w 0x3f2440c40278026 0x3c2c4ad84f31036 0x12943d98a3501aa 0x118c1a580030082))))) (q (q (q (q (w 0x45c01989df13de 0x361c01389c70816 0x6c00984b105e2 0x1c0128995003e) (w 0xc004801503ca 0x22bc4a98c26804f 0x277c0128995004e 0x1c009801b0066)) (q (w 0x6e001801f0f66 0x12944dd8837129d 0xc4ef89ef146a 0x7425882f1030a) (w 0x7c0038013027a 0x44c02140078006 0x256c40d886f1a2e 0x35478587d109e6))) (q (q (w 0x129402086dd0f66 0x277c17889ef0006 0x26541a283b50962 0x7c2a78013000e) (w 0x2400a801b03ca 0x4e40e240078006 0x30242a083bf09de 0x16b417b89ef0026)) (q (w 0xb94003859b0826 0x1e4be801f0012 0x1e00386030011 0x441ce40158282) (w 0x542628eeb0486 0xf8c62983748023 0xc00382dd059a 0xbac1158cfc8037)))) (q (q (q (w 0x46c53885d10716 0x760a48007003e 0x46c52d8c5b0055 0x96003801f0ba2) (w 0x1b5c3fd82f113dd 0x185450b895113be 0x7c1da84b10012 0x1d1c02340278006)) (q (w 0x9c4dd8ac106ae 0x3a942bb85790456 0x8a40cf819d1352 0x29c42e88149003a) (w 0x2654003801f0236 0x41f38024803b 0x18943fd8018804b 0x944ef89ef17a6))) (q (q (w 0x15d42bb822b0a66 0x29c400485d118b6 0xed400e82a30236 0x960038003003e) (w 0x177c4e38a631689 0x1b5c00c824b12b6 0xbc402789ef1376 0x26a44ef87fb09de)) (q (w 0xed425880250c26 0x7c08d8a710012 0x660038003003a 0x764a886d713dd) (w 0x28a43fd8a1705e2 0x3cb44ef80fd1376 0x3f6407480c10a9e 0x12c400c80f50012))))))) (q (q (q (q (q (q (w 0x1c001801f076a 0x277a012c9a9132a 0x243fd8027809e 0x7c1da84b1004a) (w 0xc52015c003000e 0x46c3e3805b137e 0x1c00f85d1077e 0x26ec12a8d0b042a)) (q (w 0xf242a787fb1e5a 0x6400480e901f2 0x72016c0070056 0x277c4dd8a171b76) (w 0x26a4015802d1b0a 0x30400f83b50962 0xc012801901ea 0x6c4ca4019800e))) (q (q (w 0x76003801901f6 0x3a847788199006d 0x13c4dd81f5057e 0x4c1da84b113be) (w 0x3ec00f85d10236 0x4003801d0032 0x764f380198006 0x13401490190595)) (q (w 0x960038003069a 0x94014ccaf04c5 0x5241af8257003e 0x8a012c0190296) (w 0x9a011c14b032e 0x9e00180070962 0x9c29481970ecd 0x26544dd814b0b1a)))) (q (q (q (w 0x4e012801f0026 0xf7407e81ab0015 0x96003814906be 0xae00385cb0bf1) (w 0x3e6c016c1c7023d 0x2f4c13a8a63179e 0x12945b2894f12b6 0x27bc2da8b570a6a)) (q (w 0x26a40be899513be 0x12c409587fb0056 0x1ecc005800d0046 0x4c012801f076e) (w 0xc00e80150012 0xd4c1a04023800e 0xb2012c0070296 0x2f3c7cd802d81c2))) (q (q (w 0x2f4c13a8a63144a 0x12944a7895b12a2 0x27bc2da8b570a6a 0x94258802b13be) (w 0x83c3fd89a902fa 0x1ecc00f80090046 0x7400a8013076e 0x64c66c40238006)) (q (w 0xbe003804d0baa 0xf3432f8ff10965 0x1c00185290baa 0xbe017800a8063) (w 0x3fc432e8f1f0cc5 0xce0038efb0b96 0x11cc2ee820b02bd 0x129400bc011002e))))) (q (q (q (q (w 0x2efc40e803313de 0x231c6fc8f9b120e 0x2564118827514c6 0x6746e5894f12b6) (w 0x2d5c7c78371001a 0x26ec00586db0b6a 0x2eb43d9802f13be 0x740a482a30ff6)) (q (w 0xd02006c0010006 0x2140188b1b0042 0x82c032402f800e 0x18c440e85dd0022) (w 0x4746cf8907177e 0x37e47cd8535094a 0x9d453188c713de 0x256401982431466))) (q (q (w 0x3e3c6e5894f12b6 0xdc436d85b516ae 0x67c01789bb13be 0xa8c0a4800d041e) (w 0x7400187fb175a 0x7f47ef400d8002 0x26ec4ca86dd18ce 0x243fe800d0023)) (q (w 0x7401189a9175a 0x360008003000e 0x414c087813f02c9 0x253c13a8451179e) (w 0x4ac4ef87d1094a 0xf7407e802f0b42 0x1ff43fd87b3051e 0xc6001801d000e)))) (q (q (q (w 0x413c1b9824b138d 0x1b740fe89df0b6a 0xc44d48035932a 0x243fe8add0ff6) (w 0x740018023001a 0x254461d4031800e 0x92c5318f1a806f 0x168409587d112b6)) (q (w 0x743d9828f005e 0x277a01cc0070006 0x3c8c0fe8a17006e 0x1fec01c89950dba) (w 0x1ff400680231352 0x7401880c10012 0x95a006c003000e 0x29fa00cc0190052))) (q (q (w 0x8e00385cb1812 0x200440e8905002d 0x9d453188c7177e 0x256411482310486) (w 0x1294599894f12b6 0xdc436d85b516ae 0x8c4dd89df13de 0xa8c0a4802f0962)) (q (w 0x743fd80a70f66 0x2b744d480110006 0x243fe800d0026 0x46001801d000e) (w 0x9d4512802d179d 0x2f4c5b2894f12a2 0x16d461d8535094a 0x5f44ca89df13de)))))) (q (q (q (q (w 0x12c409589a90056 0x1ecc3fd80250032 0x1ff400680a7000a 0x5400883b70012) (w 0x160038003003a 0x3bec1f88d6d02c9 0xf7406080df08a2 0xd400e80070072)) (q (w 0x1456e89a90ff6 0x243fe8011024e 0xc003801d001a 0x3636e8002800b) (w 0xa008c3d7000d 0x16d400e40138962 0x5e3d98002802b 0x7200cc129000d))) (q (q (w 0x14d400e40238b42 0xb66ba80028053 0xbe003829d0005 0x1a018c2bf000d) (w 0x175400340358582 0xe66648002806f 0xa01dc2dd000d 0x1a001c007059a)) (q (w 0x3cc003403d9d42 0x1060008190807f 0x1a021c04b000d 0x72000c00100f2) (w 0x13c003400f801e 0xb44001800a800f 0x3a001c0050076 0xeb41e489ef0052)))) (q (q (q (w 0x1f1c015802f144a 0x441c18031007a 0x1c61389bb12a2 0x9400989df002a) (w 0x5c4ca801f0ff6 0xc0028267026a 0x6a001c0090296 0x1e00180050086)) (q (w 0x8c4f78019173d 0x26ec005802d02fe 0xddc1d98229132a 0x5c1c28425006a) (w 0xfc0038003026a 0x27ba007c009000a 0x253c01987d10046 0x3401c8a330ffa))) (q (q (w 0x1fec4ca89c71376 0x240038017001e 0x1f1c017800a801b 0xc401e81990ff6) (w 0x4d401f8009001a 0x1392006c007000a 0xdc3b3820b0042 0x163401381970a52)) (q (w 0x1fec00389950ffa 0x92c02040078012 0xc4000800b03fe 0x1fec00389bb0022) (w 0xc002800d0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h95 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have good : Claims4 f s2481076 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,(R (R Z4167 u62 62) u126 126),Z799,Z799⟩,(R u95 Z1487 95),Z2336⟩,⟨⟨(R u71 Z320 71),Z3550,(R u71 Z320 71),(R u71 Z320 71)⟩,Z926,Z1730,(R u121 Z2532 121)⟩,⟨⟨Z485,Z3745,Z485,Z485⟩,Z1091,(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨Z632,Z3968,Z632,Z632⟩,(R u57 Z1254 57),Z2183,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z849 65),Z1529,(R Z2380 u126 126)⟩,⟨⟨(R u71 Z369 71),Z3593,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z969 u67 67),(R Z1763 u97 97),Z2590⟩,⟨⟨(R Z515 u3 3),Z3784,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1132 7),Z2048,Z2760⟩,⟨⟨Z675,Z4022,Z675,Z675⟩,Z1319,(R u60 Z2226 60),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3434,Z161,Z161⟩,Z880,(R u95 Z1586 95),Z2420⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,Z1011,Z1839,Z2638⟩,⟨⟨Z546,Z3825,Z546,Z546⟩,Z1184,(R u121 Z2093 121),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1365 u28 28),(R u60 Z2243 60),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3501,(R Z191 u67 67),(R Z191 u67 67)⟩,Z905,(R u64 Z1622 64),Z2483⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,Z1050,Z1868,(R u60 Z2661 60)⟩,⟨⟨Z589,Z3875,Z589,Z589⟩,Z1222,(R Z2143 u58 58),(R u120 Z2898 120)⟩,⟨⟨Z764,Z4113,Z764,Z764⟩,Z1432,(R u37 Z2290 37),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3324,(R u65 Z31 65),(R u65 Z31 65)⟩,Z803,Z1502,Z2347⟩,⟨⟨Z334,Z3566,Z334,Z334⟩,(R Z940 u3 3),(R Z1735 u33 33),Z2551⟩,⟨⟨Z489,Z3754,Z489,Z489⟩,Z1102,(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨(R Z646 u69 69),Z3982,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1271 121),Z2195,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1537,Z2394⟩,⟨⟨(R u1 Z389 1),Z3613,(R u1 Z389 1),(R u1 Z389 1)⟩,Z980,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨Z523,Z3792,Z523,Z523⟩,(R u7 Z1148 7),(R u120 Z2054 120),(R u120 Z2783 120)⟩,⟨⟨Z687,(R (R Z4032 u62 62) u126 126),Z687,Z687⟩,Z1332,(R u60 Z2231 60),(R u121 Z2981 121)⟩⟩,⟨⟨⟨Z179,Z3445,Z179,Z179⟩,Z884,(R u95 Z1591 95),Z2435⟩,⟨⟨Z446,Z3660,Z446,Z446⟩,Z1018,Z1844,Z2642⟩,⟨⟨Z555,Z3840,Z555,Z555⟩,Z1196,(R u121 Z2106 121),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z733 71),Z4064,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u95 Z1378 95),Z2254,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z267,Z3510,Z267,Z267⟩,Z909,(R u95 Z1635 95),(R Z2487 u128 128)⟩,⟨⟨Z470,Z3708,Z470,Z470⟩,Z1058,(R u101 Z1891 101),(R u120 Z2674 120)⟩,⟨⟨Z595,Z3883,Z595,Z595⟩,(R u120 Z1226 120),Z2150,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,(R Z1444 u124 124),(R u101 Z2304 101),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3331,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),Z1508,Z2362⟩,⟨⟨(R u7 Z342 7),Z3572,(R u7 Z342 7),(R u7 Z342 7)⟩,Z950,Z1751,(R Z2567 u58 58)⟩,⟨⟨Z496,Z3762,Z496,Z496⟩,Z1121,(R u101 Z1940 101),(R u101 Z2734 101)⟩,⟨⟨Z652,Z3993,Z652,Z652⟩,(R u121 Z1279 121),Z2218,(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z87,Z3397,Z87,Z87⟩,Z869,(R Z1550 u126 126),(R Z2406 u39 39)⟩,⟨⟨(R u1 Z402 1),Z3619,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z994 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2615⟩,⟨⟨Z531,Z3813,Z531,Z531⟩,(R u95 (R u71 Z1163 71) 95),(R Z2059 u103 103),(R u120 Z2795 120)⟩,⟨⟨Z698,Z4038,Z698,Z698⟩,Z1338,(R u60 Z2235 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z183,Z3456,Z183,Z183⟩,Z894,(R u95 Z1597 95),Z2463⟩,⟨⟨Z452,Z3668,Z452,Z452⟩,Z1022,Z1857,Z2646⟩,⟨⟨(R Z571 u28 28),Z3859,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1210,Z2122,Z2847⟩,⟨⟨(R u71 Z742 71),Z4074,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1391,Z2262,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩⟩,⟨⟨⟨Z288,Z3517,Z288,Z288⟩,Z913,(R Z1658 u128 128),(R u57 Z2497 57)⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,(R Z1072 u69 69),Z1905,(R u120 Z2680 120)⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,(R u57 Z1239 57),Z2161,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z788,Z4146,Z788,Z788⟩,(R Z1468 u31 31),(R u101 Z2313 101),(R u95 Z3253 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3338,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z840 65),Z1517,Z2373⟩,⟨⟨(R u71 Z365 71),Z3578,(R u71 Z365 71),(R u71 Z365 71)⟩,Z961,Z1755,Z2585⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,Z1125,Z2022,(R u101 Z2742 101)⟩,⟨⟨Z663,Z4002,Z663,Z663⟩,(R (R Z1311 u28 28) u58 58),Z2222,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z157,Z3425,Z157,Z157⟩,Z876,(R u95 Z1582 95),Z2412⟩,⟨⟨(R u65 Z424 65),Z3641,(R u65 Z424 65),(R u65 Z424 65)⟩,Z998,Z1827,Z2620⟩,⟨⟨(R Z540 u67 67),Z3821,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z2817⟩,⟨⟨Z702,Z4045,Z702,Z702⟩,Z1355,(R u60 Z2239 60),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z187,Z3483,Z187,Z187⟩,Z901,(R u95 Z1602 95),Z2474⟩,⟨⟨Z456,Z3675,Z456,Z456⟩,Z1028,Z1864,Z2651⟩,⟨⟨Z578,Z3863,Z578,Z578⟩,(R u120 Z1217 120),(R Z2138 u58 58),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1425,(R Z2273 u124 124),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3531,(R Z296 u69 69),(R Z296 u69 69)⟩,Z919,Z1726,(R u121 Z2519 121)⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,Z1077,(R u37 Z1911 37),Z2689⟩,⟨⟨(R Z621 u5 5),Z3952,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1248 57),Z2167,(R u57 Z2923 57)⟩,⟨⟨Z795,(R (R Z4156 u62 62) u126 126),Z795,Z795⟩,Z1472,(R u101 Z2322 101),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3321,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z800,Z1498,Z2340⟩,⟨⟨(R u71 Z321 71),Z3551,(R u71 Z321 71),(R u71 Z321 71)⟩,Z932,Z1731,(R Z2537 u97 97)⟩,⟨⟨Z486,Z3746,Z486,Z486⟩,Z1095,(R u101 Z1933 101),(R u37 Z2710 37)⟩,⟨⟨Z635,(R (R Z3978 u62 62) u126 126),Z635,Z635⟩,(R u121 Z1265 121),Z2191,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z851 65),Z1531,(R Z2381 u126 126)⟩,⟨⟨(R u71 Z370 71),Z3594,(R u71 Z370 71),(R u71 Z370 71)⟩,Z970,Z1765,Z2591⟩,⟨⟨(R Z519 u3 3),Z3786,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1135 7),(R u120 Z2049 120),Z2772⟩,⟨⟨Z677,Z4025,Z677,Z677⟩,Z1320,Z2227,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3437,(R Z162 u3 3),(R Z162 u3 3)⟩,Z881,(R u95 Z1588 95),(R Z2429 u103 103)⟩,⟨⟨Z441,Z3653,Z441,Z441⟩,Z1012,Z1841,Z2639⟩,⟨⟨Z547,Z3830,Z547,Z547⟩,Z1187,(R u121 Z2096 121),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z714 7),Z4057,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1366 u28 28) u31 31),Z2250,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z247,Z3505,Z247,Z247⟩,Z906,(R (R Z1627 u28 28) u31 31),(R Z2484 u128 128)⟩,⟨⟨Z461,Z3699,Z461,Z461⟩,Z1051,Z1869,(R u60 Z2662 60)⟩,⟨⟨Z592,Z3880,Z592,Z592⟩,(R u120 Z1223 120),Z2144,(R u120 Z2901 120)⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,Z1434,(R u37 Z2291 37),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3327,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z804,Z1503,(R Z2353 u62 62)⟩,⟨⟨(R u7 Z335 7),Z3568,(R u7 Z335 7),(R u7 Z335 7)⟩,Z945,(R Z1737 u33 33),(R Z2562 u58 58)⟩,⟨⟨Z491,Z3755,Z491,Z491⟩,Z1112,(R u101 Z1937 101),Z2722⟩,⟨⟨(R Z647 u69 69),Z3983,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1274 121),Z2203,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3386,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,Z1538,Z2395⟩,⟨⟨(R u1 Z392 1),Z3614,(R u1 Z392 1),(R u1 Z392 1)⟩,Z982,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2597⟩,⟨⟨Z525,Z3805,Z525,Z525⟩,(R Z1151 u31 31),Z2055,Z2786⟩,⟨⟨Z695,Z4033,Z695,Z695⟩,Z1335,Z2232,(R u121 Z2982 121)⟩⟩,⟨⟨⟨Z180,Z3446,Z180,Z180⟩,Z887,(R u95 Z1592 95),(R u64 Z2454 64)⟩,⟨⟨Z447,Z3663,Z447,Z447⟩,Z1019,Z1846,Z2643⟩,⟨⟨(R Z567 u28 28),Z3841,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1199,(R u121 Z2109 121),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z736 71),Z4067,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u95 Z1379 95),Z2256,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3512,(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,(R u95 Z1637 95),Z2488⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,Z1062,(R u101 Z1892 101),Z2676⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,(R u120 Z1227 120),Z2152,(R u120 Z2908 120)⟩,⟨⟨Z775,Z4141,Z775,Z775⟩,(R Z1445 u124 124),(R u101 Z2307 101),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3333,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),Z1511,Z2366⟩,⟨⟨Z360,Z3574,Z360,Z360⟩,Z952,Z1752,Z2573⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,Z1122,(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨⟨Z653,Z3994,Z653,Z653⟩,(R u121 Z1280 121),Z2219,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z141,Z3401,Z141,Z141⟩,Z871,(R Z1551 u126 126),(R Z2408 u39 39)⟩,⟨⟨Z410,Z3620,Z410,Z410⟩,(R Z995 u28 28),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2616⟩,⟨⟨Z532,Z3816,Z532,Z532⟩,(R u71 Z1167 71),Z2064,Z2798⟩,⟨⟨Z699,Z4041,Z699,Z699⟩,Z1339,Z2236,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z184,Z3458,Z184,Z184⟩,Z895,(R u95 Z1598 95),Z2465⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,Z1023,Z1860,Z2647⟩,⟨⟨(R Z572 u28 28),Z3860,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u120 Z1212 120),Z2126,Z2850⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4077 u62 62) u126 126),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z1421,Z2264,Z3105⟩⟩,⟨⟨⟨Z290,Z3521,Z290,Z290⟩,Z914,Z1712,(R u57 Z2499 57)⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,(R Z1073 u69 69),(R u37 Z1906 37),Z2683⟩,⟨⟨Z602,Z3945,Z602,Z602⟩,(R u57 Z1242 57),Z2164,(R u57 Z2920 57)⟩,⟨⟨Z790,Z4148,Z790,Z790⟩,(R Z1469 u31 31),(R u101 Z2316 101),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3339,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),(R Z1524 u62 62),(R Z2376 u126 126)⟩,⟨⟨(R u71 Z366 71),Z3579,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z964 u67 67),Z1758,Z2586⟩,⟨⟨Z509,Z3780,Z509,Z509⟩,Z1126,Z2024,(R u101 Z2746 101)⟩,⟨⟨Z664,(R (R Z4015 u62 62) u126 126),Z664,Z664⟩,(R (R Z1312 u28 28) u58 58),Z2223,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z158,Z3427,Z158,Z158⟩,Z877,(R u95 Z1583 95),Z2414⟩,⟨⟨(R u65 Z427 65),Z3644,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1004,Z1828,Z2627⟩,⟨⟨(R Z541 u67 67),Z3822,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u95 (R u71 Z1175 71) 95),(R u57 Z2076 57),Z2819⟩,⟨⟨Z703,(R (R Z4048 u62 62) u126 126),Z703,Z703⟩,(R (R Z1362 u28 28) u31 31),(R u60 Z2240 60),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3486,(R Z188 u67 67),(R Z188 u67 67)⟩,Z902,(R u95 Z1604 95),Z2476⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,Z1032,Z1865,(R u60 Z2655 60)⟩,⟨⟨Z583,Z3864,Z583,Z583⟩,Z1219,(R Z2140 u58 58),(R u120 Z2889 120)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4108,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z1426,(R Z2274 u124 124),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3534,(R Z297 u69 69),(R Z297 u69 69)⟩,Z921,Z1727,(R u121 Z2523 121)⟩,⟨⟨Z482,Z3733,Z482,Z482⟩,Z1082,(R u37 Z1912 37),(R u120 Z2692 120)⟩,⟨⟨Z626,Z3955,Z626,Z626⟩,(R u57 Z1250 57),Z2168,(R u57 Z2924 57)⟩,⟨⟨Z796,Z4157,Z796,Z796⟩,(R Z1473 u31 31),Z2325,(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,Z801,Z1500,Z2342⟩,⟨⟨(R u71 Z330 71),Z3563,(R u71 Z330 71),(R u71 Z330 71)⟩,Z935,Z1732,Z2541⟩,⟨⟨Z487,Z3752,Z487,Z487⟩,Z1097,(R u101 Z1934 101),(R u37 Z2712 37)⟩,⟨⟨Z638,Z3979,Z638,Z638⟩,(R u121 Z1268 121),Z2193,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z853 65),Z1532,Z2382⟩,⟨⟨Z386,Z3596,Z386,Z386⟩,Z973,Z1773,Z2592⟩,⟨⟨Z520,Z3787,Z520,Z520⟩,(R u7 Z1139 7),(R u120 Z2051 120),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z678,Z4026,Z678,Z678⟩,Z1328,(R u60 Z2229 60),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3439,(R Z164 u3 3),(R Z164 u3 3)⟩,Z882,(R u95 Z1589 95),(R Z2430 u103 103)⟩,⟨⟨Z443,Z3656,Z443,Z443⟩,Z1016,Z1842,Z2640⟩,⟨⟨Z548,Z3833,Z548,Z548⟩,Z1193,(R u121 Z2100 121),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z716 7),Z4059,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1367 u31 31),Z2251,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z261,Z3508,Z261,Z261⟩,Z907,(R u95 Z1633 95),(R Z2485 u128 128)⟩,⟨⟨Z467,Z3706,Z467,Z467⟩,Z1053,Z1870,Z2663⟩,⟨⟨Z593,Z3881,Z593,Z593⟩,(R u120 Z1224 120),Z2145,(R u120 Z2904 120)⟩,⟨⟨Z770,Z4135,Z770,Z770⟩,Z1437,(R u37 Z2294 37),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,Z805,Z1505,Z2356⟩,⟨⟨(R u7 Z340 7),Z3569,(R u7 Z340 7),(R u7 Z340 7)⟩,Z947,Z1749,(R Z2563 u58 58)⟩,⟨⟨Z492,Z3756,Z492,Z492⟩,Z1119,(R u101 Z1938 101),(R u101 Z2729 101)⟩,⟨⟨(R Z649 u69 69),Z3987,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1276 121),Z2214,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R u65 Z70 65),(R u65 Z70 65)⟩,Z866,Z1540,Z2401⟩,⟨⟨(R u1 Z398 1),Z3615,(R u1 Z398 1),(R u1 Z398 1)⟩,Z986,Z1799,Z2601⟩,⟨⟨Z526,Z3809,Z526,Z526⟩,(R u71 Z1158 71),(R u120 Z2056 120),(R u120 Z2791 120)⟩,⟨⟨Z696,Z4034,Z696,Z696⟩,Z1336,(R u60 Z2233 60),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨⟨Z181,Z3449,Z181,Z181⟩,Z891,(R u95 Z1594 95),Z2457⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,Z1020,Z1847,Z2644⟩,⟨⟨(R Z569 u28 28),Z3854,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1206 u56 56),(R Z2112 u97 97),(R u120 Z2841 120)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4071,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u95 Z1384 95),Z2258,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z284,Z3514,Z284,Z284⟩,Z911,(R u95 Z1638 95),(R u57 Z2490 57)⟩,⟨⟨Z473,Z3713,Z473,Z473⟩,Z1067,(R u101 Z1901 101),Z2677⟩,⟨⟨Z597,Z3940,Z597,Z597⟩,(R u120 Z1228 120),Z2156,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z776,Z4142,Z776,Z776⟩,Z1447,(R u101 Z2310 101),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3335,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z830 1),Z1512,Z2368⟩,⟨⟨(R u71 Z362 71),Z3575,(R u71 Z362 71),(R u71 Z362 71)⟩,Z956,Z1753,Z2580⟩,⟨⟨Z499,Z3775,Z499,Z499⟩,Z1123,Z1957,(R u101 Z2738 101)⟩,⟨⟨Z656,(R (R Z3997 u62 62) u126 126),Z656,Z656⟩,Z1288,Z2220,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z155,Z3417,Z155,Z155⟩,Z873,(R u95 Z1580 95),Z2409⟩,⟨⟨(R u65 Z415 65),Z3632,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z996 u28 28),Z1818,Z2618⟩,⟨⟨Z535,Z3818,Z535,Z535⟩,(R u95 (R u71 Z1169 71) 95),(R u57 Z2067 57),(R Z2804 u126 126)⟩,⟨⟨Z700,Z4042,Z700,Z700⟩,Z1340,(R u60 Z2237 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z185,Z3469,Z185,Z185⟩,Z897,(R u95 Z1600 95),Z2466⟩,⟨⟨Z454,Z3672,Z454,Z454⟩,Z1025,Z1861,(R u60 Z2649 60)⟩,⟨⟨Z573,Z3861,Z573,Z573⟩,Z1213,Z2132,(R Z2858 u103 103)⟩,⟨⟨(R u71 Z746 71),Z4078,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1422,Z2267,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z293,Z3524,Z293,Z293⟩,Z916,Z1723,(R u57 Z2503 57)⟩,⟨⟨Z479,Z3721,Z479,Z479⟩,(R Z1075 u69 69),(R u37 Z1908 37),(R u120 Z2685 120)⟩,⟨⟨Z605,Z3948,Z605,Z605⟩,(R u57 Z1244 57),Z2165,(R u57 Z2921 57)⟩,⟨⟨Z791,(R (R Z4151 u62 62) u126 126),Z791,Z791⟩,(R Z1470 u31 31),(R u101 Z2317 101),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3351,Z61,Z61⟩,(R u65 Z845 65),Z1527,(R Z2378 u126 126)⟩,⟨⟨(R u71 Z367 71),Z3589,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z966 u67 67),(R Z1760 u97 97),Z2588⟩,⟨⟨Z512,Z3782,Z512,Z512⟩,Z1128,Z2029,Z2748⟩,⟨⟨Z665,Z4016,Z665,Z665⟩,(R (R Z1314 u28 28) u58 58),Z2224,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z159,Z3432,Z159,Z159⟩,Z878,(R u95 Z1584 95),Z2415⟩,⟨⟨(R u65 Z431 65),Z3645,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1007,Z1833,Z2629⟩,⟨⟨(R Z544 u67 67),Z3823,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1182,(R u57 Z2080 57),Z2824⟩,⟨⟨Z704,Z4049,Z704,Z704⟩,(R (R Z1363 u28 28) u31 31),Z2241,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3488,(R Z189 u67 67),(R Z189 u67 67)⟩,Z903,(R u95 Z1605 95),Z2479⟩,⟨⟨Z458,Z3690,Z458,Z458⟩,Z1038,Z1866,(R u60 Z2656 60)⟩,⟨⟨Z587,Z3866,Z587,Z587⟩,Z1220,(R Z2141 u58 58),(R u120 Z2891 120)⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1428,Z2276,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3543,(R Z298 u69 69),(R Z298 u69 69)⟩,Z922,Z1728,(R u121 Z2525 121)⟩,⟨⟨Z483,Z3741,Z483,Z483⟩,Z1083,(R u37 Z1913 37),(R Z2697 u124 124)⟩,⟨⟨Z628,(R (R Z3958 u62 62) u126 126),Z628,Z628⟩,(R u57 Z1251 57),Z2169,(R u57 Z2925 57)⟩,⟨⟨Z797,(R (R Z4160 u62 62) u126 126),Z797,Z797⟩,(R u95 Z1474 95),Z2329,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,Z802,Z1501,Z2344⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3564,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z938 u3 3),(R Z1734 u33 33),Z2544⟩,⟨⟨Z488,Z3753,Z488,Z488⟩,Z1098,(R u101 Z1935 101),(R u37 Z2714 37)⟩,⟨⟨Z644,Z3981,Z644,Z644⟩,(R u121 Z1270 121),Z2194,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,Z859,Z1534,Z2388⟩,⟨⟨Z387,Z3601,Z387,Z387⟩,Z976,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2593⟩,⟨⟨Z522,Z3789,Z522,Z522⟩,(R u7 Z1141 7),(R u120 Z2053 120),(R u120 Z2780 120)⟩,⟨⟨Z685,Z4028,Z685,Z685⟩,Z1331,Z2230,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z178,Z3443,Z178,Z178⟩,Z883,(R u95 Z1590 95),(R Z2434 u103 103)⟩,⟨⟨Z444,Z3658,Z444,Z444⟩,Z1017,Z1843,Z2641⟩,⟨⟨Z551,Z3835,Z551,Z551⟩,Z1194,(R u121 Z2102 121),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z4063 u62 62) u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u95 Z1372 95),Z2253,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z264,Z3509,Z264,Z264⟩,Z908,(R u95 Z1634 95),(R Z2486 u128 128)⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,Z1054,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2667 60)⟩,⟨⟨Z594,Z3882,Z594,Z594⟩,Z1225,Z2148,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z771,(R (R Z4138 u62 62) u126 126),Z771,Z771⟩,(R Z1442 u124 124),Z2299,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3330,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1506,Z2359⟩,⟨⟨(R u7 Z341 7),Z3570,(R u7 Z341 7),(R u7 Z341 7)⟩,Z948,Z1750,(R Z2565 u58 58)⟩,⟨⟨Z493,Z3757,Z493,Z493⟩,Z1120,(R u101 Z1939 101),(R u101 Z2732 101)⟩,⟨⟨(R Z651 u69 69),Z3991,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1277 121),Z2217,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,Z1543,(R Z2404 u39 39)⟩,⟨⟨(R u1 Z401 1),Z3616,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z992 u28 28),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2604⟩,⟨⟨Z529,Z3810,Z529,Z529⟩,(R u71 Z1161 71),(R u120 Z2057 120),(R u120 Z2792 120)⟩,⟨⟨Z697,Z4035,Z697,Z697⟩,Z1337,Z2234,Z2999⟩⟩,⟨⟨⟨Z182,Z3452,Z182,Z182⟩,Z892,(R u95 Z1595 95),Z2462⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,Z1021,Z1848,Z2645⟩,⟨⟨(R Z570 u28 28),Z3858,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1209,Z2117,Z2843⟩,⟨⟨(R u71 Z740 71),Z4072,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u95 Z1386 95),Z2260,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨Z287,Z3515,Z287,Z287⟩,Z912,Z1643,(R u57 Z2493 57)⟩,⟨⟨Z476,Z3715,Z476,Z476⟩,(R Z1070 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2679 120)⟩,⟨⟨Z598,Z3942,Z598,Z598⟩,Z1235,Z2158,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z782,(R (R Z4145 u62 62) u126 126),Z782,Z782⟩,Z1456,(R u101 Z2311 101),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,Z833,Z1514,Z2370⟩,⟨⟨(R u71 Z364 71),Z3577,(R u71 Z364 71),(R u71 Z364 71)⟩,Z958,Z1754,Z2583⟩,⟨⟨Z500,Z3776,Z500,Z500⟩,Z1124,Z2011,(R u101 Z2740 101)⟩,⟨⟨Z662,Z4000,Z662,Z662⟩,(R (R Z1310 u28 28) u58 58),Z2221,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z156,Z3424,Z156,Z156⟩,Z875,(R u95 Z1581 95),Z2411⟩,⟨⟨(R u65 Z418 65),Z3633,(R u65 Z418 65),(R u65 Z418 65)⟩,Z997,Z1822,Z2619⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,(R u95 (R u71 Z1172 71) 95),(R u57 Z2070 57),Z2806⟩,⟨⟨Z701,Z4044,Z701,Z701⟩,Z1341,Z2238,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z186,Z3477,Z186,Z186⟩,Z899,(R u95 Z1601 95),Z2472⟩,⟨⟨Z455,Z3674,Z455,Z455⟩,Z1027,Z1862,Z2650⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,(R u120 Z1215 120),Z2135,(R u120 Z2886 120)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4105,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1423,(R Z2270 u124 124),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3530,(R Z295 u69 69),(R Z295 u69 69)⟩,Z917,Z1724,(R u121 Z2516 121)⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,Z1076,(R u37 Z1910 37),(R u120 Z2686 120)⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,(R u57 Z1245 57),Z2166,(R u57 Z2922 57)⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,(R Z1471 u31 31),(R u101 Z2320 101),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3352,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z847 65),Z1528,(R Z2379 u126 126)⟩,⟨⟨(R u71 Z368 71),Z3591,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z968 u67 67),(R Z1761 u97 97),Z2589⟩,⟨⟨(R Z514 u3 3),Z3783,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1129,(R (R Z2035 u39 39) u56 56),Z2753⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,Z1317,Z2225,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z160,Z3433,Z160,Z160⟩,Z879,(R u95 Z1585 95),Z2418⟩,⟨⟨Z436,Z3651,Z436,Z436⟩,Z1009,Z1834,Z2630⟩,⟨⟨(R Z545 u67 67),Z3824,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1183,(R Z2086 u33 33),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z705,Z4053,Z705,Z705⟩,(R (R Z1364 u28 28) u31 31),(R u60 Z2242 60),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3500,(R Z190 u67 67),(R Z190 u67 67)⟩,Z904,Z1606,(R Z2482 u128 128)⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,(R Z1046 u5 5),Z1867,Z2657⟩,⟨⟨Z588,Z3868,Z588,Z588⟩,(R u120 Z1221 120),(R Z2142 u58 58),(R u120 Z2897 120)⟩,⟨⟨Z759,(R (R Z4112 u62 62) u126 126),Z759,Z759⟩,Z1431,(R u37 Z2278 37),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3547,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z924,Z1729,(R u121 Z2529 121)⟩,⟨⟨Z484,Z3742,Z484,Z484⟩,Z1089,Z1931,Z2700⟩,⟨⟨Z631,Z3963,Z631,Z631⟩,(R u57 Z1253 57),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z798,Z4161,Z798,Z798⟩,(R u95 Z1485 95),Z2330,Z3317⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
