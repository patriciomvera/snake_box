import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2463107 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 123709085556881) (lf 9298240007368016167084)) (node (node (lf 9961593105864873607174) (lf 13422362676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 123709622395033) (lf 8389615723)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429847708) (lf 123710025195679) (lf 3211535)) (node (lf 1318945) (lf 48933703852101) (lf 57731273498697) (lf 3375445))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 9463472261) (lf 9463472261)) (lf 837765199746654370) (lf 1744981) (lf 140203907735787)) (node (node (lf 14026940553) (lf 647222) (lf 14026940553) (lf 14026940553)) (lf 3691421737) (lf 53332555817045) (lf 139104127525053)) (node (lf 120407060603027) (lf 864796144299262110) (lf 12986944727638820388896) (lf 3211559)) (node (lf 123705863938193) (lf 1679555) (lf 132506789404873) (lf 3375457))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 846771849111306380) (lf 12617969311018801217558) (lf 13577312605488242360368)) (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (lf 94905178115550791936065562) (lf 123709890978005) (lf 140203706269886)) (node (lf 85837127663780156267462668) (lf 1613893) (lf 7181475939) (lf 3359035)) (node (lf 55528357404707) (lf 15906513101) (lf 1941613) (lf 3506535))) (node (node (node (lf 7379382255801213173892) (lf 11274838056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 53332287348761) (lf 1153054011731804368)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 9298167940976811344028) (lf 3227907)) (node (lf 6375612447) (lf 7822338331541218279556) (lf 1892455) (lf 3408201)) (node (lf 1026915284114751620) (lf 1958095) (lf 68726792233005) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 132505178546321) (lf 1957999)) (node (node (lf 1433759) (lf 14362001460) (lf 1433759) (lf 1433759)) (lf 3557187605) (lf 1794139) (lf 8523833435)) (node (node (lf 972865490711117960) (lf 131956697071716) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705583) (lf 140202699612375) (lf 3326223)) (node (lf 53328528744465) (lf 119311039013063) (lf 7047274569) (lf 3490133))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 59926403964965) (lf 12544200349672429731860) (lf 140203907735727)) (node (node (lf 1543675923) (lf 15033172022) (lf 1543675923) (lf 1543675923)) (lf 450601) (lf 51133398294557) (lf 69826438225983)) (node (lf 120409073868947) (lf 106115624304800) (lf 123709890961617) (lf 3309867)) (node (lf 123708011454617) (lf 1794243) (lf 132506789388457) (lf 3195235))) (node (node (node (lf 40133315338245) (lf 138548666662936) (lf 40133315338245) (lf 40133315338245)) (lf 1062952877763625100) (lf 122060287959238) (lf 132507192107217)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 104466222637210) (lf 121510733455517) (lf 141304358904033)) (node (lf 121506840682645) (lf 46734143692805) (lf 1876069) (lf 3277119)) (node (lf 55528894341157) (lf 13758931085) (lf 68726792478821) (lf 3244399))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 5973385289) (lf 1007667)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3326211)) (node (lf 6375858207) (lf 56630687899719) (lf 13208364209916567371814) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 44535388905489) (lf 132507057873069) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 5435957257) (lf 16107044916) (lf 5435957257) (lf 5435957257)) (lf 11363464594523139899412) (lf 6376087579) (lf 2072701)) (node (lf 50029725442067) (lf 96111964126363120197550110) (lf 1843297) (lf 3244315)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 62129454227497) (lf 3424599))) (node (node (node (lf 13221666949) (lf 10200973336) (lf 13221666949) (lf 13221666949)) (lf 59926403915789) (lf 14832836821) (lf 9372026984762365821102)) (node (node (lf 10403094675) (lf 16912449590) (lf 10403094675) (lf 10403094675)) (lf 434201) (lf 53332555767837) (lf 1720444884026638398)) (node (lf 1286173) (lf 140750441922720) (lf 141302345474209) (lf 3326257)) (node (lf 2885984291) (lf 1679437) (lf 1925227) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 122060220711062) (lf 141303419347177)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 139103322218701) (lf 141304224686273)) (node (lf 121508719730829) (lf 97926090784102505085681668) (lf 13134568226422340206660) (lf 3195205)) (node (lf 88255274378863047984037892) (lf 8707854109071898083468) (lf 62129722662989) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 139649252048936) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 119311441764553) (lf 1666398938913718322)) (node (node (lf 963857191810515078) (lf 131954818023496) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472891) (lf 69825498701855) (lf 3490053)) (node (lf 14966595743) (lf 127008023060679) (lf 130857454854342) (lf 3342667)) (node (lf 783718705347707014) (lf 53331750363153) (lf 132507057823949) (lf 3539321)))) (node (node (node (node (lf 2483200005) (lf 442375) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 9731940489) (lf 12885426230) (lf 9731940489) (lf 9731940489)) (lf 4228309015) (lf 14832853147) (lf 14020088513050138345532)) (node (lf 87421711769747) (lf 140200686117039) (lf 106389051217826615441096736) (lf 3424547)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 7047028777) (lf 3211615))) (node (node (node (lf 188423) (lf 13087473688) (lf 188423) (lf 188423)) (lf 130303739125901) (lf 1761367) (lf 62129856913489)) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (lf 11511056562061215858712) (lf 68725718556749) (lf 140754603065534)) (node (lf 18143888187405) (lf 680003) (lf 9445746397716005126304) (lf 3506485)) (node (lf 11476967587) (lf 7315628109) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 11274715176) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 5973401685) (lf 9445818464107210014928)) (node (node (lf 954848893111279762) (lf 13422362691) (lf 954848893111279762) (lf 954848893111279762)) (lf 68723570860077) (lf 121510330736797) (lf 1157564758318907584)) (node (lf 8117414157133615939724) (lf 125908377215173) (lf 13134568226422339960868) (lf 3227975)) (node (lf 95119098552453) (lf 909391) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 774704907479523460) (lf 12482723892) (lf 774704907479523460) (lf 774704907479523460)) (lf 3691421747) (lf 119311441666201) (lf 16913301716)) (node (node (lf 2214797333) (lf 16913129596) (lf 2214797333) (lf 2214797333)) (lf 106115557073053) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 12819095703) (lf 1646665) (lf 130857387475110) (lf 3244369)) (node (lf 92919941079177) (lf 101553901283135817486237712) (lf 132507057627309) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127554691580040) (lf 132505178579089) (lf 9298240007368015970476)) (node (node (lf 1187975) (lf 647220) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 1008925627905638600) (lf 8389615707)) (node (node (lf 972865490711134356) (lf 126458870415456) (lf 972865490711134356) (lf 972865490711134356)) (lf 1564735) (lf 140202833862871) (lf 3244303)) (node (lf 53328528793629) (lf 99135754527527676485877828) (lf 7584161895) (lf 3391829))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 14027071633) (lf 1695798) (lf 14027071633) (lf 14027071633)) (lf 3691421721) (lf 68725987057755) (lf 1153060608667254972)) (node (lf 120409073885339) (lf 1144019871287591070) (lf 123710025212121) (lf 3227943)) (node (lf 123708011454621) (lf 1794253) (lf 132506789404841) (lf 3408225))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 1062952877763674276) (lf 12617996333166656798742) (lf 13577312604388730732592)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 94905178124557991190806554) (lf 139103322218715) (lf 141304359002353)) (node (lf 88521223397517) (lf 46734412161093) (lf 6778806307) (lf 3391803)) (node (lf 55528894275619) (lf 14027432077) (lf 62129722712165) (lf 3441003))) (node (node (node (lf 7379454313395251101828) (lf 109962437656616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 5973401673) (lf 1153054011597586640)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3252619)) (node (lf 6375596059) (lf 8412634141899923931268) (lf 57731273482311) (lf 3457353)) (node (lf 1368103) (lf 1712209) (lf 110016382146554406048989228) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 132506252353681) (lf 62129856929895)) (node (node (lf 927837191354318982) (lf 15033172020) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094074917) (lf 6376104027) (lf 8523833403)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 122610245099679) (lf 3227927)) (node (lf 87045020344130017658339344) (lf 114912455614601) (lf 7047274537) (lf 3539285))) (node (node (node (lf 11074117765) (lf 16912449543) (lf 11074117765) (lf 11074117765)) (lf 33538393350181) (lf 12544182333624451366932) (lf 140203773485287)) (node (node (lf 1812111379) (lf 15301640246) (lf 1812111379) (lf 1812111379)) (lf 450585) (lf 68725718605853) (lf 1720444884832075870)) (node (lf 837756402579759250) (lf 140750441922748) (lf 141302345474265) (lf 3522861)) (node (lf 123708011454609) (lf 1925315) (lf 128108474212521) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 10469408796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 122060287959190) (lf 141303419363561)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 855787295844155546) (lf 139103053766813) (lf 141304358904001)) (node (lf 121506840682637) (lf 55530236715013) (lf 57731139264581) (lf 3350935)) (node (lf 55528357404677) (lf 15906611405) (lf 59930565189677) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 1071961176664260774) (lf 6510288969) (lf 811091)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3350935)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 13208337187768711561254) (lf 3244363)) (node (lf 96218610196643) (lf 62128917192781) (lf 130307900350637) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 3288604689) (lf 16912449588) (lf 3288604689) (lf 3288604689)) (lf 3691405351) (lf 6107586587) (lf 1711436586065690716)) (node (lf 50031738724379) (lf 106115691405487) (lf 53332690051161) (lf 3522845)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 7047258185) (lf 3473751))) (node (node (node (lf 13221798021) (lf 10200989720) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307651596) (lf 121510330671253) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 17046683702) (lf 10403111059) (lf 10403111059)) (lf 532521) (lf 68725987057741) (lf 141304358887615)) (node (lf 18143888236565) (lf 140750441906336) (lf 9445746397716005191888) (lf 3391797)) (node (lf 2886000675) (lf 5436448837) (lf 7449976939) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 13892812828) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 1777753) (lf 132507057856721)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (lf 33539064504365) (lf 123709890863261) (lf 141304224555201)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3227973)) (node (lf 95119098552483) (lf 663631) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 95118293049477) (lf 11543150636) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672337) (lf 119311441764505) (lf 2072805)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 69825364451415) (lf 3514795)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 130857454854310) (lf 3440973)) (node (lf 1035923583015338118) (lf 62127843385361) (lf 132507057823917) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 1105974) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 10805715085) (lf 548918) (lf 10805715085) (lf 10805715085)) (lf 3691307031) (lf 14967070875) (lf 1711436585126035516)) (node (lf 102815008792731) (lf 140200686117023) (lf 12986944728738600517664) (lf 3522851)) (node (lf 106113677893785) (lf 745549) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 130304812884133) (lf 48934106587207) (lf 13577312605488510992464)) (node (node (lf 29139004465171) (lf 13893058618) (lf 29139004465171) (lf 29139004465171)) (lf 1531963) (lf 51132995575837) (lf 140754602934462)) (node (lf 33537319477269) (lf 811075) (lf 9445746397715736690848) (lf 3522869)) (node (lf 11476983971) (lf 100344827939109294114897932) (lf 16040960235) (lf 3408231))) (node (node (node (lf 110512261177481) (lf 11274731560) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 48934106603545) (lf 1153054011731837160)) (node (node (lf 954848892909928580) (lf 13423370312) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570860061) (lf 139103053652125) (lf 3162371)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 15638241477) (lf 3293511)) (node (lf 125905692598437) (lf 1712335) (lf 68726792429645) (lf 3359091))) (node (node (node (lf 918820095555379332) (lf 12885426228) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959857203) (lf 123709622493385) (lf 860249)) (node (node (lf 84122774184073) (lf 117661971955796) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472877) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 14966579351) (lf 44535120453701) (lf 1908841) (lf 3342673)) (node (lf 92919873962120) (lf 101553901350691461298487312) (lf 130307497500845) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 127554691563656) (lf 132506252353737) (lf 9298226494919463764140)) (node (node (lf 1302673) (lf 1695796) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 1008925627905638552) (lf 8389615675)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823350956087) (lf 123710025162911) (lf 3260687)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 62129454243913) (lf 3424597))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 1053944579064422562) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 936836693155217544) (lf 14227767350) (lf 936836693155217544) (lf 936836693155217544)) (lf 450613) (lf 53332555816989) (lf 2089087)) (node (lf 102815008776339) (lf 1144019321196232862) (lf 123710025212113) (lf 3309863)) (node (lf 106113677861009) (lf 1925325) (lf 128108608430249) (lf 3490145))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 1062944631225090188) (lf 122610110881943) (lf 132507192107241)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 105015911211163) (lf 123709890977949) (lf 141304359002337)) (node (lf 121506572230797) (lf 55530505183301) (lf 7181492323) (lf 3440955)) (node (lf 55528357437477) (lf 14832738501) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 53332287332425) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 15301640259) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3285391)) (node (lf 4228112407) (lf 8412670172895966150788) (lf 61029942616103) (lf 3490121)) (node (lf 56628540137507) (lf 53331750395977) (lf 132507057873125) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 8855446076609906966728) (lf 69826572574827)) (node (node (lf 1187857) (lf 15301640244) (lf 1187857) (lf 1187857)) (lf 3557072917) (lf 6241869907) (lf 8255266875)) (node (lf 32437673631771) (lf 69823216672815) (lf 9371954918371161129118) (lf 3326231)) (node (lf 88521357631641) (lf 128107668971721) (lf 7584161893) (lf 3359063))) (node (node (node (lf 13221601413) (lf 16912539772) (lf 13221601413) (lf 13221601413)) (lf 59927477755949) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 5570256915) (lf 15435874358) (lf 5570256915) (lf 5570256915)) (lf 532533) (lf 53332555767885) (lf 1720444884832075838)) (node (lf 981871590655615122) (lf 1153027620231151776) (lf 141302345474257) (lf 3178801)) (node (lf 1335331) (lf 1925339) (lf 132506789159081) (lf 3375461))) (node (node (node (lf 84122371432581) (lf 10469425180) (lf 84122371432581) (lf 84122371432581)) (lf 3288719403) (lf 118761685827734) (lf 132507192074449)) (node (node (lf 46732801122309) (lf 117660629778496) (lf 46732801122309) (lf 46732801122309)) (lf 103366643761306) (lf 123709890928845) (lf 141304358772929)) (node (lf 121506572181645) (lf 55531042086981) (lf 59930162520101) (lf 3547567)) (node (lf 55528894275589) (lf 14832738445) (lf 68726792478765) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688749) (lf 6510288921) (lf 811059)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187757) (lf 69825498701911) (lf 3416479)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 13208364209916567142438) (lf 3260747)) (node (lf 127004935774371) (lf 53331750395921) (lf 139104127639725) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 425991) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 5839167571) (lf 69826438324327)) (node (node (lf 5436088337) (lf 17046683700) (lf 5436088337) (lf 5436088337)) (lf 3691405335) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 53332690018385) (lf 3178785)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 7047258153) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 102264782405656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238057828838834188) (lf 14832803989) (lf 1974385)) (node (node (lf 84672462880915) (lf 105565599039546) (lf 84672462880915) (lf 84672462880915)) (lf 532505) (lf 53332555702301) (lf 140203773386943)) (node (lf 51129505521691) (lf 565315) (lf 8302034753247350751392) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 6241787981) (lf 7449960547) (lf 3506533))) (node (node (node (lf 110512261111941) (lf 131951865233436) (lf 110512261111941) (lf 110512261111941)) (lf 3154468903) (lf 53332287348821) (lf 141303419347153)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 139103322218653) (lf 141303419248833)) (node (lf 8117288054694580748428) (lf 97926681115943859833552900) (lf 13134550210374361710628) (lf 3162439)) (node (lf 125905424130211) (lf 647239) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 112710479093893) (lf 11543167020) (lf 112710479093893) (lf 112710479093893)) (lf 62125695639569) (lf 123709622509769) (lf 2072789)) (node (node (lf 1677910037) (lf 14228774996) (lf 1677910037) (lf 1677910037)) (lf 139100906021037) (lf 69825364451359) (lf 3547567)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3457357)) (node (lf 1384489) (lf 62128917192721) (lf 139104396091597) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 14026940557) (lf 1597494) (lf 14026940557) (lf 14026940557)) (lf 34638307581975) (lf 122060556427418) (lf 16980484285)) (node (lf 120407194837147) (lf 140200551866543) (lf 12986944728738600452128) (lf 3178789)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 128108608659657) (lf 3318163))) (node (node (node (lf 581639) (lf 13892780056) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 12617996333166656897094) (lf 13577312605488510992432)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665770) (lf 68725718556701) (lf 1153061708313116862)) (node (lf 51129237020685) (lf 1614019) (lf 9445746396616225063072) (lf 3359031)) (node (lf 93469629776035) (lf 14027432133) (lf 16040943787) (lf 3424615))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 53332287348809) (lf 1085498367919587536)) (node (node (lf 954848893111279748) (lf 1695939) (lf 954848893111279748) (lf 954848893111279748)) (lf 35738221977629) (lf 9298167940976811344076) (lf 3187075)) (node (lf 2214846487) (lf 125907571875973) (lf 15906676901) (lf 3342663)) (node (lf 125905424130181) (lf 1695943) (lf 68726792429613) (lf 3391859))) (node (node (node (lf 918828891648401540) (lf 548916) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187619) (lf 123709622493337) (lf 25233784920)) (node (node (lf 119307280490633) (lf 131955623329876) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 123710025195735) (lf 3326217)) (node (lf 14966841503) (lf 48933703852103) (lf 62129454243941) (lf 3195219)) (node (lf 127554691580068) (lf 132505178579145) (lf 139104127393965) (lf 3441021))))) (node (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 123709085524113) (lf 9298240007367613317292)) (node (node (lf 1433745) (lf 14227767348) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 977398781112287384) (lf 8523833451)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705591) (lf 140202833862815) (lf 3293455)) (node (lf 53328528777233) (lf 99135754527527676485861384) (lf 62129454243881) (lf 3473749))) (node (node (node (lf 13221568645) (lf 15033171975) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 12544200349672429731908) (lf 132507192058031)) (node (node (lf 1204243) (lf 14362001462) (lf 1204243) (lf 1204243)) (lf 532535) (lf 68725718605909) (lf 69827243663423)) (node (lf 120407194820755) (lf 1581121) (lf 123710025179345) (lf 3195179)) (node (lf 123705863905425) (lf 1794255) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 1062952877763674252) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (lf 104466222637226) (lf 139103053766869) (lf 141304359002305)) (node (lf 121508719730843) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3326269)) (node (lf 29140078338053) (lf 15906480325) (lf 62129722712109) (lf 3211631))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 6510288981) (lf 1007699)) (node (node (lf 84023517438318590189256710) (lf 15435874371) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570745373) (lf 1826911) (lf 3293443)) (node (lf 6375596055) (lf 1630279) (lf 13208364209916567371846) (lf 3162443)) (node (lf 56628540203047) (lf 62127843418185) (lf 139104396091627) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 3288473609) (lf 15435874356) (lf 3288473609) (lf 3288473609)) (lf 33538661720085) (lf 6241869851) (lf 8255135803)) (node (lf 32437539397651) (lf 69823216672799) (lf 9371950412022486253726) (lf 3195163)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 62129454227529) (lf 3408215))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 59927477723173) (lf 12544200349672429617172) (lf 140203773452463)) (node (node (lf 10134659219) (lf 16107044918) (lf 10134659219) (lf 10134659219)) (lf 434217) (lf 68725987057749) (lf 1720444884831944766)) (node (lf 981886983952621714) (lf 1153027620231151776) (lf 123709890896033) (lf 3211569)) (node (lf 2617548835) (lf 1053962173398220994) (lf 1080992019110461640) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 999917878962077846) (lf 141303419363537)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 104466155389082) (lf 123709890928797) (lf 141304224686305)) (node (lf 121508719730837) (lf 55531042021381) (lf 57731139018789) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 68727060930661) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 123709622509781) (lf 679987)) (node (node (lf 711652314142883974) (lf 126457259802696) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557187741) (lf 53332690001951) (lf 3449251)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 131407143297191) (lf 3293515)) (node (lf 127005338443943) (lf 62128917192777) (lf 139104396091621) (lf 3506553)))) (node (node (node (node (lf 2483101701) (lf 1105972) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 6107603027) (lf 69826438291503)) (node (node (lf 5436219409) (lf 12482723894) (lf 5436219409) (lf 5436219409)) (lf 4228309031) (lf 14967087323) (lf 1711436586065559612)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 12986944728738600517712) (lf 3326241)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 7584161865) (lf 3359067))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 62129856946257)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 335897) (lf 68725987057693) (lf 140754603065566)) (node (lf 15944730714125) (lf 581699) (lf 9445746397716005191840) (lf 3473717)) (node (lf 11208532131) (lf 6241755205) (lf 7449960491) (lf 3539301))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 7449468971) (lf 48934106603593) (lf 141303419314385)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (lf 33539064438813) (lf 139103053717709) (lf 1157564759124345056)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 13134568224772871192612) (lf 3211591)) (node (lf 125905692565667) (lf 778319) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 442420) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 1876181)) (node (node (lf 2214797335) (lf 15033172047) (lf 2214797335) (lf 2214797335)) (lf 139100906021021) (lf 69825364418591) (lf 3383707)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 127558852591782) (lf 3178833)) (node (lf 22542605918217) (lf 101553310987325458780586000) (lf 139104396091565) (lf 3375485)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12886007872) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167055019) (lf 102157552558725185994768402) (lf 132507192090855)) (node (node (lf 10805715081) (lf 13422362678) (lf 10805715081) (lf 10805715081)) (lf 11437260579116744491030) (lf 1810525) (lf 16980353213)) (node (lf 102814874558611) (lf 140200551866527) (lf 12986944728738332016672) (lf 3309861)) (node (lf 106113677893777) (lf 1695949) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 130304812884109) (lf 12617996333166656897046) (lf 13577312605488510795824)) (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 1153061708313116862)) (node (lf 51131384569877) (lf 1630403) (lf 6913040483) (lf 3309881)) (node (lf 1351717) (lf 14832771277) (lf 130857723322538) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 6510288983) (lf 1153054011731837136)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3195139)) (node (lf 4228128799) (lf 125908377182341) (lf 1062977070777794724) (lf 3375433)) (node (lf 125905692565637) (lf 1827023) (lf 59930162339885) (lf 3424627))) (node (node (node (lf 918828892453707908) (lf 1597492) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 119311307448473) (lf 8523849851)) (node (node (lf 720660063086346376) (lf 123159664394326) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905906333) (lf 140202833862875) (lf 3162383)) (node (lf 8191210140627843104918) (lf 57729796874311) (lf 7047274597) (lf 3342675)) (node (lf 1044928033423917192) (lf 132506252353741) (lf 9298240007368016167116) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2463107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a61b38a53882a11023d7c5dd0bae2422389c2e3054a22bc48688ab0bae1bb637687ae885b127c171899f08ce0a94348842109c2066c2ad82af1032226c45088a3103622bc42d8a730bae1a6c3fb87f90ffa201c3fd87eb0f1a1e8c3f3878514ea1584534842d03aa077400a80cf0e260d0433e8597113e017407f80df01d203ac04588a7011a10544da8441146e13bc1b3836d07261d541f187f314a6148253ac9110cf9294e38a8a528ab70e841d484dc885b127c1718467054a1a44210822714d610b41e28a74885b127c1718467054a1a4421084e10336089c53582af09ba0ea453a8341085a02dc1a0855b0e27206c457885b0bae1a6c3fc87fd0ff61fac3f38785084e105433e88a70b2e2444533889f00ba11e41b8871294eb157c539c57b115e29c62eb8a6f8d3629b637687f894d70f2c30183ad09b929a60f7862f0ae5299e02b80ff040a274407581dd0029139604586290cb6197c2d383bf081d138627283a309c116f62de822294cb074c10b824094c7085c0de4a6183de189c2b94a5f80b6080a52ec27b05aa0a4252dc41b09d210f252cc67f0d5d0666037819902b5295e3f986db00051d4e3f1875294ab163433e4a53818a032c0c54a5180ba080a3eac7e90fd61f52527c2af10f51bee3f186fa949b18942b84a4b8d0a292625b86968ee31dc41ce4a47946e1cd434b4a4585aa26da521c05d033604244e880d31483033c00a4a3f8cd219b434c8a3d8f66154a51dc41508ae0d1c21589990aa128e602e8394946f12bc2144a3586e215c2519c667085128861a38a2094631a64517c735085128b634a8a2b92ca190a4d8c3690ad51cb613b872d01011ece4d887b29453173c34a47018e020202513ca131129289629f85668e6f1cdc148417782ee04ba511c67d123a27ea3b5c76b0739288629f8550943f0d1c2c78558942302cc5084a1d8196286e2588a1694331554335842a942f119450b497d868e25f250bc347085d2856181832894270a94459476d8b5a198a372c39d0dca1db2112c25f03760892508c173025d283e1b8859d0aed275e342830713ae1a52506c59f03f91ebe3d787f90aa6199434a4a0b900e1e32504c1a50661281e38287cb0e9128162c685cf0cfa077e48f869483af077c0eb8014940703b42254a018bce19624ffc61f0ae125464a887408ecf014c1ad8394820300a40168101088e0e4236ec6dd0ece0e724fec60f09da1ac24fdc53f0aa527e61fa864293ef0ddc2d2837293eb19fc34a494184f60b5414889410d2916d62d985b50aa126d620a843e81230e1404883828ddf1a2c15e442d895e1bbc14886690cde1a5c21687358ffa1bce3f587848ddf1cd439c86ef0de61ff43c489b493e70ca44f8c265040527be307863a93db0dc422849eb8ed20e724f4c57b0cf9279e44b82d310e90c7e18e831f0115279615288a693c7074c0fd49e1842e0b324efc2a510992776368833293370c4c4cd49b989da1aba467c2ad13751bde37b88050d5d06760cd819d1372233a4edc9b31061276620284810a79275e35789d592c61fda4e9c3190636022a4e8c203036e08124e7c4af0a4125be4b787b8939b076c10249cb89020674083494f929e0a424e4c859138f0a9442d49c5854e216a4e1c2a710651c4e3898395072e0d5c20946ed8dda27063f3867c937f0dc422649bd8cfe177434a4937926e15aa4ddc2a710ed26e615388a8936f1a1434b49b5885a199c34b49b3854a20ca4a1c25f128526c63ec87fe935f0ccc0b7832a935b14fc2bf855493570a9440d49a9854a228a4d3c015134b0cf419f839493471cdc2aa49a1854a225a46ec39f11ba0f6c1ee83650725267e15288a8933b06ec2d281f293370c5404549998f661f643c349978f4e20024cac87313270a9443a499190f6263e1528898931b22344c5c2a5115526264438987854a2292389c3db07ba0e5a37ac6f50e25247648e87ae930b1fec3d74983840a080c0db81e093030e5c1ca83bd06c925fe22c897d882a10aa4bdc5f3080a1b54331497986e20e5a4bbc4b108ce10ba387c7f50e1d259e4b3878292eb11fc06881048e4f1fd4393497392561f9a46fc8df002922e63f587b0903b22e440e801492e312040d4810692df201c3e8496d860e1aba4b5c081073a1c043fa87688f4b1e9c3d249698a361fe44b3c7fb0f45259649d87d28f7b1fac3de4963900e20124b0c7eb0fd1257e2cf857292bb24d43f2495b82e602cc077495989da1bdc3c6843e8f23202c3f5879092af05d424e495589a613141d749538dea1cea4a8c8070fed253e49f8738929b0ab4440494b897a1a5a477c1bf0409162e2c588ee92931f6c338494783260cc2375c0810dd61c224a2c4b70a35250e0dd81f2924b0c6c04580571249250649187fc927f1bcc3c4493d8492091c0dc822492771fec3fc4939854a220249bc7ad126b201c3dc473d900e1cf2499c00301021b7c3fa87008dc7000c370c6e30dc11cde39b89318fb21eca497c881125b0a9444f492b8ff61e0a494c003073a1b843f1876a924f0eb42714925840608140db81f292471bbc39a49218d0a1a5248fc7f9123b1fec3f347338ff61cca396c6ff0fe61cb248dc2f3058a091a48cc3ab0029245e0f386110ad124561f584b50a41244e25284e90a3524464568583115d243e481858312092436455858d115d) (ReplayFast.packedGroup 6 0x20c348842109c20be44d58691084221b41cf89d30dae0cca041c6910842138417c886d0ab6020c043805900de02941df84dd0932054c06780d3002a2304429c1d313a2278c4ce82408f97243c3e5842110a6237446043a786820f8c1b38392873f0e7c1d384dc91bb1a44436855b09c216b4101820513a2010c48889f30652264c2d689cd03b2237400a80cf01fe05e4059808b00de054a488c2f91325214e4c9885311811e362fc865e8e271c4c3c6485390a60174487c2a5120f0ac441948538d22108436a88530b5a25ec483890b83b20812483c4050b5a198c1e58421120e11d41b2890b07250d9619e83649217198419f804506ee15bc10149078e260d941cc490386060cba47fc2ed11ef0c5c1974853873e0e9c42984e38262138a429c85305f2068c19948d381d2040a438c179016921a60a282cc907b19ac21185548f1303ac225470583b6157a216c2b1085a1c144c78789142620f44604845882a10a241ec2e3108a051e152889f093e19fc34b87fd0fd61e1441487f90ff61f9c33e857b054a200c3a6873b08421a442c48593113a206c4518833115622b443681470406274410281ef037e07741488015016e032c08480ff109a03a4075808b0906102c36a84c50f19051e02880570d22108443688a31036227424f867f0d2e200c3a6873b0fee201c402814703f207bc0f6808b002a03a4438836110d2157c24c883d0b8202d445380b7082a28c2438c3c50796157a434c3af06c217942af483d8932125c05a80fd0895051e02880571146206c44e81fd0aee15cc0df81d506e618243138291002a03ac35586ad0116032c2738303028e2132414c66f051210a23c4c78905c6127c3f487eb0ffa1a5c33f8a128f131e244d941478652051c0bf478985c61e223c6c6610cc60f2c2dd83ae8f131a44210886d055e1e2441e867d08a6119c414878d0b5a2302414c4e10ab620a443485ad148520f6152869110da15ec3c684e10ab6230402e82030086290c23c88a68f1b120436a84050a760f7c24b86610cc60f2c2dd883c8f13116433e87cb08b210541528691084221b424f878d01fe02dc21487890f4e200434b867f116521b60cd81a909c11e3606f857b08b20abc24f84210d221e34436820509c2120408480af005e036a3c6c41510e219fc34b87f70ffa201c3f5878d0f0a26d421484ed016e21a4240810890db010406f857b08b21054152889d1166290c33f84810d2e22a44ac87f68e0b1c14384c2a5115d1c1624f87050e122116234892c8e130b8c2eb869b0ff21fec3f387089083182435647098cfa0a942cb889e8e0b127c17185d70d361fe43fd87e70f461fdc4038805085a1c1438484590cfa0a9445488b30cfe13b435586390a2d1c2624f82b1085a1c14348842109c21c244368467108223fc42282af0b4a21a2436c49f056210b438286910842138438482e30bae1a6c3fc87fb0fce0abc4d9886d10ce27a4422486d893e0ac434884210e0a10b42708709136616944f2884588f20dc448684dd104f125c224470986f20b8c2eb869b0ff21fec3e987f7100e2014422870908ce21b2384c5d7104e23dc48389030cfe1c22436c2e30bae1a6c3fc87fb0fce19f41528910908b0b8c2eb869b0ffa1fac3c287f90ff61f9c3fb88070f1a105422c82af0cfa10a44878583016e234c422890b10da066c276805d01fe037c21f4705856226cc382898e8e13183c2c186ab0d5a18ec31e8169012e09b404087090e961e7c3bd84f907360fda486c3c5077e0e3a382c49f05c6175c34d87fd0fd61e140d484810e0a279420a8459085202dc08487cb80ba23023a4c041007e25c2382c49f05c6175c34d87f90ff61f4c3fb8807100a10b446082a500ba06a424081090bae1a444598819114219fc48686ab0d5a05a4382863d0c7e15ec48883e312f11c16181822704e609b41948081029e1c1418087cb05761d24188490d8c12183c45685a5146910b621688c1854a1f6e157885a8b330bbc426458b8b1616642c4886c8e270cf419f838e8b17162c431442d885a1c4c366898e8e2710b415887db1366263c11386910a5214bc389805714120ccc0848317029e0c02389c52f07b61c4a3edc2b1136610b411387db131d20f61d782a511391f6e34881a906620ccc18b830102a21ec44d487128f63015c052471386620ccc18b831906360c04045814f0f6113961d28926885b0ac42168713131e1a44210855b055e138427289b3138e0e263658333029e05441c487b1808200fc07f43898d9616a435e833106360c64045892514ce015c5268109014a0e241b946bd87c20f6c33044e58d9613840cf818f0336204441e808b09ca0c6431485f109ba125c35e4713885a267c158898f13661b2c24f869108421384171819b0e261fa43f587fd148a1a6c2ee88c1062e0cc2389c691084213840cd849f1316119c17181c90bba1a6c15287f70ffa201c3f587db0f0a1ec433e890d0e2619ac2a584268e271c4c2ab490d8d960cc418b88968e2709ec3428941084619c2216c98f056226cc3488421044e29ac24f899f0e2610b23d7c4670cf91c4e23382e30e260a9453947138e2606fc2af834108ce0b8c152828d115e10bc2eb8789132e1a6a3c1c7e90fce1fac3fd87fd0f061a5c33384268e27119c17187af0d3629b4152890c885b267c233842d0e25)) (q (ReplayFast.packedGroup 6 0x1dbe46280148ed321fc00a476791c600523a5c8db00290ea61d48014867f0cfc00a43a18742005219ec33d00291ace3a586b28e8f1d2c3a347318e961cc238bc74b0e2d1c363a5870c8dfb1d2c37e439d8f3a0e72040c79d0101000e3ce80028eb71e743ad450f8fc6143a391c7e30e451c2e3f1870a8eb31f8c3ac47078fea1c1a381c7f50e051d563fa89ea83331fd40cc47518fea1d42374c7f30dd11d363f98754836b1d340da472b8e9a1caa38cc7eb0e311bc63f586f08e271fec38947438ff61d0a00fc7a7003d1d963d387948ec71e9c3b246ff8fb21bfa3a0c7d90fad1cee3ec87be8e371f643b14495900e1252338c7e10ce11c663ef86708e271f7433845b98f8616e2287c7ab0a1d1c1e3d4850e892b1e5c24a441f8efe107a381c77d083d0eee3b983ba8dff1dd41dd439d8ede0e720dac71b03691bc638c81b481031c1c04046e98dfe0202373c7030101007e378801e80071b9c00146b38dd2000a323c6b30b76191c1f0470588ba214a35ec6bd0e25040601081008dbf0f643b44633934a2602318c45f0cf918762d68a5e8c37167c382461988fe1d9a2dec57f13f5153e19f89f68a8f16a44e640e5807203920f4c03b03d1107e19c841e8a1f0cec2a3450d87b2186a1fcc3d307f10d4e19a835289f70f6430c44f987b21872209c3d709f50d561eb84f886a30cd41aa404b866a0d4201bc03700950dbe01e836e86db00f41b6436b807a0daa1fbc3d307ed0fee1e983fa81cf00e407344118b4629821b0c33d06c1018e01f806280bf00fc02f4061807e01821edc3db0821103e1ed840e881b0f6c20940f187b61032020c04101e103be02080ee83e3010c0f841f3808607ca1efc3df0a190d8e19e836287c30f84318440787be143a1bbc33f06ed0dce19f837287570f843194375867e0dd218ac2630b7904be020895a8107263c036812f062a020c487867b08b2119c2348453054a1084460884d112e227c45488a7097a291402e83ab080e1fdc4b88109115e22cc40380eb0f72036c017820503f616ac2d281e3115622b426ec60f0a7e15a2041c08313be12f406584dc8a5b28cc34b44dd854a23044878897148a1fe440187fd0ff61d343f587e70e761e1452e842f037e29b42a783410af622ac26e855f00ba17cc44f8597115d101e36685030a6d0c56097898f00da0bb4152832906060c4c18a83171182243c451884d011622cc17284bd0196015c33f86970fee1fe440187fd100e1fec3a687eb100a1f9c39d878514b2139c26e845308d2119c44f84071151137633e88290af623bc148442d86e228e21d5c6d513b104be097890e8623137418841b183de09aa0ccc6df000504be4c7806d054a228c348819905f20ca41818333055e0a9411388c1113a206444d889704f60b540d888a90d9a1b54097806f00e60eac2348459113e229c02e89cb02f203ac045894100290eae36a88af0d0a227417c8a051156076c1d5889f0a5a1f943f488070fd61d043fe82bd0d2a081c2e082428757120448841b185aa1a1413d84af08ce29143fb87f910061ff440387fb0e9a1fac3a087e70e761e1415f82bd021606c405b815683330be419482a51336230444e806f033210b44bd80cf01a60eaa2ffc05713c5086610c824283af139c360412f82b2056c3d7817501620c94097826107460eb41d4824103ae17fa3d7c159048e05d413083248db7201c3a043ab8f6229940ed83330caa0f0400a83ab0bfd07463368552836312bc52e8a37085e1ebc0d884190a9e007400181d10db61fcc38e4949900e25224cec217058d10b6179806f0332091c06780d30859265e07480b48e230334370c11700061b843884407880e14d23b4c39d0c321da43fa87c69327258c3f2497b85e60564162824092f3015c3d88109079a00a403f495987960f3412349558c52197a47bca2f0d2d23ae02e810891bb247c349486d877e0f2c32f455b8b0619f2216c21700290e7e2f9855e80db10b40368992828f0bbc47b408385ca0b54427406d921e051c041849f08421a444c7886d054a227c234806d112e09ec16a8a450ff2200c3fe87fb0e9a1fac3f3873b0f0a156c42680cb052210bc0df8a6d0a9e0d042bd8597073e22aa2adc89f08d214b417c83328a5b1b5445785970cf901b6451881b0d22108443682ed0ab623041948333133614b429580570f620424083806d11b9156e17688a3103622744aa821b0ab623041948333133614b43d8486989ee13cc4b54657907a109a2adc2f310d1051e216814713250e7e2af85f3115d0e2636586250cb5051e4c780830f961a44210839f0ab6138424f82a505622304487889f103621b432b889705aa29143fc87fb0fce19f42cb8593115e22ac1c481471165195e17c832906660c5c4cd86d700de015c3d88a650cae1954102891b03b229040a948538a2e0dec21e47cb88d2119c47547158102062c37f87f30e2913962f98704810710b44c7808309ca243a3a4c087010a0c92272c9930d2210843e5848110da0a944608749113a01740848971015e214c27280db000e0764014820503f616ac2d281f304be09141e585fe90a7017417c814d01a60ca400a8853128309944f149278cfe1a5a488c5ab1485113e1b8844e91bb02bc06d4083921e10b44c9842d131e1f2c34884210106138417c886d0651137650380808107) (q (ReplayFast.packedGroup 6 0x2ae41664a138b0a0da4509463f812a024c31f4a13941624d4509844088570d1c21549ab89da13ac4d54ae58ba609b431e4ae38b3e15da570c7bd10161fa21b9c04506e52b7e17e84db0d452b760e485d315692b6e17d832a809f013c1024ad9856221ae1558876854321ac44682a111551e462c2860f0f212b5e4ea87e895ab07b42b943f187e2147a4d8c5810a7e26c2569c3f1070d2b4614d856a959f0d141a58928959b19fc355460b88821d9433845b98c1608342dc4acb86660cac18c8a8e95931d943da47378ba6072439b8ab4958f1a643fe86f31172252a562c2e303920a424c0c7b30d3511862e78981156d00960fe8025040503d623080f495832b0447b4abb8bae27d24d4c1dd04090a2e257828b051a1a6c39a8a3681eb13b407a445b860e1faa07cc5cf135103de304863e81eb105407a80f901ee2aec51b40f588c212bc28d87a10f46282c49589b501ea116a1e3c3c706c92b0e1778a8f06512b063378abc957f297416a852c957b14b41484abb93f626d255cc26104452a2e18c8a8a956f173c55ac53f0afa154a559c4ed1416258c4da829913710a8e1518898955b183c3fb893515592ac61408307053d2abe16889f4955b14fc2be8568854721ec1518836955701741024aa980b6081228ac7ff0e821fdc4b1857d0c1e27bc28a86aa8047040c0118106954f275452c41d183a20a42552c02706c914b639c8923127e1ff429640c18196030441f42dd85ca0b7446b4a498cfe29223e0c1dd03aa0cfc2bb479186d2117427687c10cca19ac3c84aa384c209940de4aa185ae0afa10cc5e904312a7e5198692953b1a042e48694953710ac335855095330fbc28b47c58a821f1251eca3d1379129625284eb0a2d295e52b874f00952a5e48e8552952b04240b68104849f094c12785689527070c3714a8f833e2a3a548c61f0ae52a3e0c7808a92b7283c4ad8a34951b0b8c43c4a4d83360cca2cdc59b14992a2e31486b895131a042e68694950f20244c28550950b066c06a81029507128c3418696950305ec02049a589ce2692515ca2b0d3529fe2a886650d2529f62e286810d2929ee309860d12d5291e20a84af148d25a64b4869694f30fbc2c289ee945b173c2c78a2c8f2716141b486110f2529de3d28705084d29d62be860f144913762be84dc94e7199446ec8dd0cf929ae1c88a67868215424f4c9e9088529861f7851e94bf0f141b24a438fc219942b34a41821202bc0204967895a0d0c4168967084d28be3438a2e903f105421e45c38b86207a51cc60f0fc21ac434387d6945f1a244b54a138cd6159a503c6890d551ee61fa87b88aaf19ac2ab41f78b0214fc0fb47938f2619024b7c4ed0a2d1e4e4b7856683ef1e3c3c989850e361cec2aa838503ee15aa3e0c5670f821ef43b2880b087a0376333897a81b3036400280dc93f724ac3c749f78aa227ce4cc842693d7258c4dc49e98eca1f024d2c9a50d6d276644b86851161273638c87fc9397097c0dd822293570dac3ac876a8f1b100c3c649a993ea25964b2863c934b18242b3498192621ffc34a497b89da1aaa4b8c69512ca18ea3faca0b12c610f43fa86aa92b7099c0f8494b8aa219ac213494390960be4439445b88b621124a0c419085505760ae81670a3524ce14285430e25249634282db129524462a085508f8b1dac2a186e28bc70c1c356439d8bc60e743e24905882e109a47cc60d0d5923d625c85d50d2523be1e983d70a2d23a619c8335084d238e155885a91bf182c2b34821900e20842e88754802b23e400980090022005246dc4e70d5d1d2e47a874a91931da42fa88d48bdf22442f7888c918b21cc2fe85ed0f852276187830d0e0121fe15b82a91065214e0c38520904b2094140889a9073128428d46c38d8a1b0c48247958ee21b74359874f050a1e541a9482d87d612b428b482986720cd42154161882e1284275849482bf057c0b086ae904b0ce419d89488ff71a2c27887fa90471a2c18486130d5920864038559069a1d5240fc5d10ed5207627388118c1e1aaa403c5c30a82154a402c417094210a23fdc30b0d5d1d2e004874a8ff3043c160476991921da23fac3670c1215c23e1c8850f851fce4518013001200443b747eb8d1626e23f4c68b0fc11e46355879108791f8e25084ad0ee11f8630786ac8fbf1b9c3ac836c8f3700243cd47dd82ea05f424e47d985f617dc35147d789d613c44b547c38026004400487668ed3004c00880090ed11efe2e98a1e8f730fac4b5472980061ca4107479b8026004440e474b80261d2a370c79b06a9124624886e08f5f0824499427184e2190a3d5c62b0ae105ce0b980b300811ea602b808a8f4f22a4236c46d106509fe02c8409014909f613e827f0dc51df63be82c88f3b013c05247978a8225223cac54312911e1609280b48eff266c045811b05951df609483a88e9700443a54775863224920a3c6cb028d040623c8100802b20b400a477390221dd23b7c81b0ee51da640f876e8ecf205c3b4474b9046237a323c8250ecd153e410874a87bb0f742a7433f808a0cfa1d7c2690c8d010e021894286ef0f741bb437387ba0dca1bac3dd06e90dbe1ea836e86db0f541b6436b87aa0daa1b7c33706dd0db619b836c86d70cdc1b5401380260eba004c009075d004600883ae802b23a400a4775907200523b9c89d0029) (ReplayFast.packedGroup 6 0x26ac21f4abd957a19f21acc05d06b216ac1ca495d92ba15aa4f4c9b108ba0da44f44aed88120e5a56fc0970a3d2b1e32e83e30a4120e62758838958729b434b47918f22224255ec7a50fdd23862c488e093e70ab444449078a7e0d1c4f9855491c3241c40541f7868e07da02cc33706722384276843c807300e401e8442807f00fc02c4aa38bea1f0a2cac5950cf9211625880cb1089207e3f2867c87e3061c1f8475b8eb61c923efc4ed103d0f561ea87de8caf0d1c4c2892b0cae285a53bc4151012203c495876514ed2a3e1568898870b0e1404880368ee70024009877294c706940c9808a92cb168c32d490981d604123b9c0110ee523c6081810901da015c045404d809a042202cc05901151d3e4b286948e9b0db43a6874e808b15e40228572917f240416a88be91ab2354484859311e123562cb858d11d90bde17b82c88c8f002400880130c8d0fe61fc851691930d6c21b488591aa179c46446598bea0ff432c400d910a00324e9c8851585266e4428a8e801322140044011910a0042009c88500250c7e442831e90af22144e94775910a266a16fc8850ee9022e442808a85bb0b7442b82df10a11f063e08a0c804f009c1b14a4f8142080a04fc09f00bd0ed628d83b50a3d214e1fa885291471acc3ae4885910a228a51fc5cf0b1a1f2a38fc0030e3e073a4f0c369087927662ea84bf0d3506e62eb8694827f06e4164413b827e04ec28d49c583360ca24d5c6671021267617b86a2926f11cc224491b8a7e0da449b8a20910b0a9444248ad911a165442c42b385662712454c06d119521d6432806d10b11dde1a3889e8e9311e40b94743855221da325c893054a22c2289c1ed0eed0036179899d001a10d64e483238552018a006c00d05e62992162c2b3149d08f644782a51159051e33f89b8801b085c006814705e601dc037801313360c7c166817506462a8c134823d0b7d092e44887e1111d05262e78558828f0bcc09189e08217264c4dc407586260b2a035c6610782196a010c021033626aa010c32900d600840a4881b1146266c03781591236048c2fc85e90fe501ae0a4806b02ae042c010815b00de225c3cd88b110ee0b5413d89d9044e18d440d88a31142226c5318333065222cc36a830302ea22a415f808b0e8a1b6c3a1824b12c21fdc4048695028e1ab435783b9094616cc289839d0dbe01c62bf867c80d70524010879b116221dc193881b010610d2010c81b11462b1c3528021029201d40ad809900e2055c035833306521d24091811f058a1fcc3b7887711822744328864b0b7d1f2e257846711b901d6010881b114627744588a63066622cc36a806310b622a405b887510ee0b8c487807501a6035402b88ab130622942ee81c90af616b43e584af147e2af2508c5930f4f0d1c2348a9a856f12bc21740219036228c0108aef112d0086451881b14c622cc01080b710ea0ccc36886d500c622c4454885b05b201d445589bd1006254c43b827b158901d62d48877121e033c06980d50ede22940ea89d102ca07f402e80fb01fa229c0f683750899018e1578876804321d40a4881b1146056c0ab8021074601d41e783c315be22c45318aef112e284457682d91166206c451808b06660ca436a82690cba15ec03188ab137a1ff44b0867d08a6040c3d340638b4e16a4031885b01fe0adc4194aef93360ca256fc6d115bd00860a4815b00fa2bbc451881b011605240ad802100560ca443b826503f62302577c14902ae2bb60ba83289597179c3514ac79166298e3658aca920f258433e47a98d5e0974355477f81021f320a4c14910ed13262ee8347158d051e5228927028e225a0a4c9070666298c193881b114601b445284c915da052416a82e3112e21d42f4821b048e01bc3bf414995da298c193806d114a1b2c459867f0daa22a44838149093e1a5c3fb89631036228c48788c106520c0c4dc88a708e62a1408481790f512bb6531832700da229426484d90d9622cc33f86d51152241c0a4849f010e2bb434b87f70db6258c48788c106520c0c18989b9112e229c13d8473057e2a14084810b01d601440a9876f00fa074c10c4aed810e206c45182d5112e266c10f82c6920f066c4834acf925624ec54f4a63916221dc3688a4d121d10d645280d5121d052643b8149086a229453189dd1161051e0a388b2956701b445244c989b213243f94a63864e01b24d5cad9106501ae0cf806b02b51df62f387f28eef074c53146e980ae03fa303c3371355002e005877c82cb12bc33f86970fee258c4bd845514161054276843d0ffa1bcc21388010f4a1c144dc825d136a05941ec80390a36145c04a86e70eb20db41d986e90eee183c1fc46018c020e943034795866a1e52546c335159d29ee22a8ab28f730f6453d43d387a61ee24b3c46512cd21a61eb88688faf0f5c3eb49ab87ae26aa523c455148d295e19a8a568eff0bbc3bf47c18b3e1f02525c2db14952a2e16c8a8c92b716744ad4a218b02288245dc6cb1515058634481608fb311644da479b8da21f621eec8bb0f35011602283dc86ef01141bb4375808a0dd246fc41708321acc3ae877106d6237a575c213058d2ba63478948952b2a540204ae784360b322c2c3ef0b0a0e0a55cc08500ae0104083479191021e4444443bd877a0f6a0dcc313059a06e4111477d8252003c00283ad0efa)))) (q (q (ReplayFast.packedGroup 6 0x246640b89a690af205c48c43a1902e0e82041c81701050c7e40b831e8f5f205c42b4775902e1dd216fc81705bd022e40b808a8e131c2444844f185ae1eba010c899109a0084457415f89e2057c28d4b4188e2112202dc5ad0812016a54fc62906321afa491c4bd01960b9454f82910e72248c49f87fd14661a6254fc6690cde28c22b0c561153d08f65a0823c967f2cfc11e43358ac20cd24ffc9ff04792b5656a823c92bf257c11e496592ca08f2216c42d04790116022823c889f113c11e47c18f8208f24f6c9ed0479092e2b0824a8a27144c11e4ae395c608f251aca350479256e4ad823c95232a4411e459b8b3608f23fac7f504790e261c4823c8f571eac11e4411882208f20d8c1b10479162e2b0858a8c37186c11e4a0d941a08f2507ca0f047926fe4df823c83df07bc11e456f8ade08f20f6c1ed04790dc61b8823c8c4f189c11e462f8c5e08f2315c62b0479187e30f823c8c5b18b411e42df8ac20b7a2d1c5a30479167e2cf823c8b4b169411e459d8b3a08f22d0c5a10479010e2b0804283e715840f945798af208f22bac575047915ce2b9823c8aef15dc11e45718ae208f2312c62504790dde2b08376875715841d545af8ac216ba1bac56106e9206e2d48662902f205c40d43db87860f6a3adc36d0eb607a240bc2a5102d2cae2cb89e095771a140dc4a9f84d20eaa539c2e3157524f625789b691cf066c02e84790211129633e87e71276261449584af0b9e1294539828f0d35129625785cf153d0fc6373893d12d50d461f784a515f213b425a851f07e2060c3dc88e70c8100761a8801b003a0a421acc47f06b124f649e8806949b1a0c59542f78eea022c08d82f693530bf4526499b80a226a20a1c99b00ea084c0a18246968f09ec16044a38d06128c349496d8d1625b20dcc2d903710fb6354860d0a36147c25183ec968b02dc5a148a391461efa5a1c4bd0fad254615f89510d29163e2e7858f0aa10d4e00d83529683168430f865a94e729cc2a94b3f80ba16941004af78b562bda0bbc49b02ed2cf6075844c967712dc5754b3986660cac0d287748f5f1a2c15f86ef021a043c3d74b37834a0cca585c01d16151dfe56c89da85471dfc15149ab9416258c4d545e38d16178a593c6b915db09842df49cd8d0a25224d1c9a3052109d64e6869884df09d4137896a95d7175c54ac2e70d352a4e34085c90d2528be15588988ef31d4c3bc4697881219821cec6950d2e0ee4593839c86170c4c575416386160afc0b186ae93331a6c259876a80eb0bcc4cd821300e91bde18186f6829316340a44309923a156212bc309057a095c35648a3933225f221ec459082a1f6421e80e11145270e21f843d01c600f2473c6ab0d62094451748d9896e2b0a3bdc5a90ef51ece002802900821ba23bfc2b51385161654a81048a1b1ecc2ac43e78b4e2bb21ebc3e707e60f5a1dbc3b70aa10f661ec877f0a190cde2f88662866b0cdc19a88d90b0a239a49ec1cd1525109649e806f01150f2625684a1084a0f22499c93306a52cd65908892966710243b64b09895a2c2213cc27904f6225a190c16f0641016e02d83929663160c2b449fb92fa27ec43643c98f8a1552142c28504161bba0dec1eb037900b61e4802c965f164c231867c911f223c1b88888920b129c4824b2d8b5a1982543c67f145117862be8a86825f1144097849c8b9b17842e687709657129c20b88f69653072451e4a678a7e299a593c5b30a8a159a592c3550e061e62591c1e309b92bd61b1843694ef1aa42b4441b8916106c21e4a3d8bba28f2476c5ad13a1232606b88c88efb17d43be404d81ae0132472c5890afe23b245bc8b70d16209219dc335067623942c68554923706bc38f49078b1a2c8246fc41511bd195e232865691df160448348e188c623822dcc5c70b71211622a88448fbf11543ef442d8b4a10b21fcc8ef07f10f5e1eb8af487db0f641f6445d88ba29da3e2c33b0f8917b62c0891a8b731a342dc442d88f210b21eac6cb06650bd617a85ec807b00f41ea46e9834a1ba21b1c3c906c52c86339888c963f015c0fd4a878fc214fc5434b1d8bf617ac3e1497d88ae25f20d9c1b303d12c6e19a833b0aa12c663cf8354955316b4554808a962f16b45554b1580ae0422589c7e11326156a588c4bb069a109a4f0c4690cf9256619b833b0acd21b620a845713c103e6307857d01f11f5e20a8459085100b601683608ef717cc33145578aae1a4a131c959079a21b4131893c87f31bac3eb877b07f1096612c8568961f1bf43bd4b0d88322522585c7530095045e20b8419022d17b62f6821b04852c261a6842e960f048c3b94ad18d1213ac3574a438c1e24d44b18a428c170da42c0853f0e26182c3dd8ad0960b0a9443d441f8d66107a465c8cb1149155e3fe88b90de6155c2134a258afe2892465c2a711952c0e57f8b0190f60a9c5474671927e19c24a0c0bf12810f5e1ec83d70d612bfe1528a8e95f7077457d4afd83b2074c3b74a8f951e21da57dc1d50edd2be6276845d153104b6163812d05990fb61e984fb0dbe1f3c1f686ea95ef0d742af4af58f7228bc3564af38d621abc34487b881cf105420c80e695e31e04213412d82ea04b242fc63300660e52162c2c510bd0d8e01683629147228c1b64aef8cfe23d43dc4adf81262b7a4d6c34713591c6e38d87ec9357) (q (ReplayFast.packedGroup 6 0x22442f78881167a1b4432d805d13a20fda071c2ab05520a9422f8201106221641d383531102038c3f28b2f1669038e15283531102117c15382a9055608044188859074e224c43d881510fa10542768a0b12c61f6422d80e310f20bc45b0889112ce1b9457984b1011a212c3ba89c486a70a9422f82a705520aac100883110b20e9c449887b10fa13b41bc805d0b4a0d4c34586890d0e21e45b088910766282c4b187d90fbe1ac406f836706da18242ba875703de1d544e984ad105a03fc3d180b712561f5a1d9c2a50552216422f82a70556080441883a7112621ec1a9868b10f22d8444887e5120e19f21a9c2a9054a2164155883106f2117c10083a710fa105427689b914f6202440787810f421f943b2867d0fb21f7c14a836d0e261d5c1a984a1095a1d542a08b34874f1054276867f14b212bc53d880f08ba1e043d087651102109c28b87df00ba16941d34353882a11743a68429084e145c2a583b306a5080615582a9054a0a9c276845f110e20c442c887b0cea19dc449888d14b2202c4b08b2f14aa22044488201082203444e989b08403117c21c85a500ba11fc2c280d70ece07b44f18201167a19dc43981bf1122223452a85d30b1a1f945ae89ea9363017423f81088dcb117c2cb8abd15f1025604a85168dc31b545b5463789da2b7a2dac6e50dc11656235867c8b0f1b5432d45678be625921ecc5870a7e07142e98a970b29026604e80990725096e23585931585059e1b4853f068e1f943f387ef141624d44c2876310da294c4d88567144202441c1816704b616d431b83d894d70f8c31b8a6a952b12c454a4ba18b5a10141cc4b9f883224a25cec1ef04052e662ef85cb17311ace2348593068e15443d38559122219ac2a18019017a109c35984a909761dc25cdc92b130a109c21784170832032441e8b99838224a24a5c92b130a252a5cbc551019202f43e24b958eea0b1a5c9c4ff169d065e0cb85050a752e464e881f304051af62d686bc971f0b644904b8d8a6e0efc29d4b8b83960d2c2aa4b8983560cca5c3c1a906652e16087811312512e0e106896a81370924121809b04c305bc1304b81832e06ac0454b7f93261aaa552c0ff021211dc0204397880a0e5a130c261011522862d688a088eb0bb4199832b03561dd21c7c4050b4211d41b88b67071e14f41cb890d15492d9e36a81ab032e2d9a4ccc4cd09821fca441c88313312b264418ac886a3220c1a843f191060fc22e1c8830b8509be441826e873b220c1ce44f1910613c21e4c8830791173644185cc9253220c49447c591061f12188c88306211c56441871491bf220c46f472d91061cb2546c88315191f8e44187e29473220c51c489d910622724b5c88312d51e5644187949043220c41046dd91061b72372c8830dc91d5644187548ee3220c3b846eb91061baa380c8830e01020644180808ed7220c3b546e791061b9a5bec3ff0a792dee15287f296f321345bbc0cb11492dd656c883096e70abc4314b71855e21925b7c2db15852db6308826d0c812dae0d48330871f0dc423a838e8e371c6c33e4b698352040a5a0c40b0f5d14ce1b88b40814714dc05185329143101433148839142220a5b3c08b0c4e19825b2c481035214f24a8c68512a1095e345825682c71a2c0b14b63864e020a594c2e316512cf62d68a50953f11e459e48c9834a1ec2445c6cb153d13962d484e48daf11fc46445118a221b5a241c51109051216288848489bf144426f46d98a221b62207c511081d1036288840c81e3144407843df8a220f7a270c51109c114ee29d888a8a6b14d444545398a72222a29bc537111514ce299888a8a7b14f444541a7834e222a0d5c1ab111506460c8888a832b06544454197832e222a27ec4fd11151316262888a8987130c44545318a62222a260c4c1111506a60d4888a88df11bc445447788ee222a23ac47511151206240888a8a4f149c445452f8a5e222a294c52911151006200888a8817102c4454405880a222a292c52511151416282888a8a0f141c44545018a02222a27fc4ff1115140e281888a87ff0ffc44544cd899a222a269c4d311151346268888a8d931b2444544cf899e222a0d0c1a11115135626a888a8a47148c44546d58daa222a295c52b111511f623e888a8d9f1b3c44546c58d8a222a366c6cd1115068e0d1888a8da71b4c445447b88f6222a500c61f14012d8617886d115512a761b8857691430a944504999953a26625afc3e5096614825adc2ed15511de63658b5a87ef099c0f9404b8766012c3bc83f696bb199454b867c967f07b459f41b98d0a06e448f8b2a939b0a044e64b15834a2c525adc3d5065606943d74b598b2627825abc2e30afe14fc5944b5583360cc245dc8bb01152d4e035860496a312f42644b3d86e22cf25a7c6250d6d267e2d1857488e311c44df488b933e222a5a6c61f0b7d2d2e2d186d11693179c30f865a8d8718d4361862512c903be077816d82f205b41974b398eea0b22248c2f115510b0e13d80cd019602fc3948491058508be117822b0c792b264a080cd0f89205e1b48a53159228820dec2e5149104b610e81bc801b003c10b800d02591806113860085ef205c17b4143902e050a03ac81700e92aa640b8b38884b205c2124a63902e2aa24e9c81714c523c640b88f0934f205c4e9433d902e0cf21d4c8170751) (ReplayFast.packedGroup 6 0x224436588930d0a0aec4ca830116aa076c2bd83b50c6217740ef41db8d960b7c31283890b361eac5a941178b56076c55540ad812a11ac183828105b21a144938ac30fee20042c485970db6258c3d28285057a0afc0b18ad10d5a095c10686df09f62d7c3e487c70f9e143c38786eb1292061c08b80ad0e050bb6176832e91c310142408b6711be125c29d409b85f617dc04d832a91bf10145b240a180260024008833e810f076c4ca406b8cc201ac2078a4f010e02844e881f28b73175c31e45458a8a16e2461c5970b29222e4458b3b149622d64ca82ed10f1222e425894305de2aec43c4883854e21ea439c88d0b26220242ac281060e1bba23ac475132921463d480590e010e7e1cf8994909f12bc349484786d2282c49a89a510d9210e2f38aa290730bb44ca430b85da0c2a417c1991139115622a8426905b0bec4ca481f8a7e0d1c1a688de8a3f0c1c28f480f8eb2170a14ac893052a21e21fdc3fb161e0e123fac46f08911fae2c98b8a8f1713ac503422d845a08ac2de47878942109a12ec4270832105c494425984ba096237ac5df0b9624ac2c9834711d22e6a254c2d70d162a841428b848463105c254842682830d1c234842f0f161e1c37a8931135a28840e581c10bbe08c45c2814083a31fc43f38953130a07423d0c27313f11c8e2c687228c0f0ac442143eb8c1e0dac3ae87590c0e27bc31e809707d61bac1878a388c0f171c2ec8607140e1daa3c8c8fb012a22923b2c2a5110d1d364448737812a21da396c095112d1c8e0e4855889d30fcc321443d89d210f238ac1ef14a1128e2e7853f156e1a6c251855109662c2c44147058b5a196a372c18703061cb236cca930d26176c3b846b18e461b9a211c42312911a9e2c985950cae1f9a276c63d09da18ea141c283161918de35586ad061e0d522d9c6d50655161636a88a089db025c39644938d96222c5c0853886f714fc3078a750aa20dec31d42f78b4a0bda247c4eb0d1220e43d4805902be1c52246c41508aa13b43fa406788fa2da2032c06700ca0ece14083b284eb123415f848f092609d2246c7450db61c643fb848d0d31159636a8b810661158e5568a868a3f2b5c55d43978b5a0e5a278c4ff098614e21fbc1a700ae029408483f7029a14f21cbc05d09020e5a22ec05b0066298a22dc113021a25aa221c36712b910fe028890a883b00ac3ce43bf8cfe2b02169c27b05a50e4623f86d707da2c541c883bf08190fde4bc853c87db06a423e8108876b22442d4888c87670a14278437f80ba120408343218cfa264c3f542d385a61cda18fc0cb114506560d3819501150c1635b86bb063e09a419042f783da2a7214cc1e30af618242b285728403102c3ba413b88f6101429e40f590620b5442440e3890223aa070c41d01c210fa06ec5a303de07f204ac2a5007300e4071830d061e0c1c182830308be10e4352887d102a224c43c887b0cfe025444080dd0a221e4444885970dca19f425b87e50fde212c4b187a505de25ec1f68181065d037604a888108720dcc01c88930cfe038c182887b060e21e418184ed08be0aa414b82990556216441880dd111a03d419481810336274c42584b712d20b9c43985f303b6084c12140f58cfe13b422f82d105de212c25b8a4911b21fdc4008a0b0f4a110c1bf851681bb19fc2768b2f13d21f943f385a312c624ec4bd86090aea07bc4e989a70652212c1688a48812b00e4449867f01c60c1443d830710f2205418184ed08be1a9404a88870cee223415482ab10b220c402e80dd112216b455580f5065226c4176802f130503d60c0819b13a6212c5ce89450afe2af206ec635140a14441688aa8812b19fc071830d061e0c14276845f082a03d40b28a7b095e1e043d08a3700b2146c09d8714808b0aac418403981c60c14582845f01c60c0c182830704020aac04a867d0fde1e943f28a0b007201143f3892b061a037412fc2a510f103762768b6104be037402c8415084e1c144e1425f96c20bc44e288550962037633a88fc8053055c0148158808b20dc41a884705e2037201cc45f012a19f43f687410fde1e94155820101c60c341878307060a0c0c27684390d4a18d401c808d0c6e01641fa849f0c82147c32186090302061c2e083b507ee0ecc41a882f05e20b1c17b825f00890fde071830508be025433e87ef0f4a0c3c1868201055600e41fa86370fda1d0432086a70fca0aa433a8a7b10c90ed645a86d9133a21421d9c3b305e20ca21d9c84f05fa27121a8c1ed07510376368832a812b038c182830705560a9443c89070529016604a851a807313b43f28a0b007210e402c87ef0f4a258c1a8803d1386296c06e860d0f720f4c1da8517096a1c521a8c4ed0fca282c01c843900b21fb43a087ef0f4a258c1a8871514c10e9e2d984fa84030aac1004353906a22d4461884f0da226a2100c2a501c60c1418384ed08be2c842bf867d0fca21e4100829590620d4c43d4201926a137414e89aa81c70a94071867f0402224a071c2950872038c1bb82ab05520a9422f89b9101623844b0867d0afe0d66443883110b222041ac888c852b0a9422f8201112619fc53d881f082a038c27689b91012203c3b287d90fbe0a542b187128403038c15582a9054a0a9c22f883110b221ec10087e512c6116c4fe887906a72d8444842018cfa156c2bd85890afe))) (q (ReplayFast.packedGroup 6 0x1ccc2bf87bf11be0e3c24f87d705bd1efe422897706820a9446087ab885a229a399c2910e662702215c2e103920a9444f8593085619a413c8b5116c222c2215c3470522268c39c866b127e10aa3cdc469125a119c0d4845311be101429d84970d7a23020cec19d0d011e5e02b80af15711e3641683328f0705a427645d5893e12dc21b80d581aa1a02259c5d509661a6a17cc2f90d01143e261850e85ef11e417b44cf899e1a023c0c467019620120d1c1a30d011dee16d89b68daf0b6c49045b38d9a1b5a22ec6d508ba16ca3bcc5930b291d7e2ee857f14da2e3a340c9df10950bde2d2805d05ee2a7c48c45c58d0217143e545998cfe182431386ad0606159216ec59905b910f621e89288e7f1a343cb42e985d21d1c3b845f98daa237a2e8c2690329166616882e50c6a0c9c0a1c2a5004101d617182d505a2128c0cd8143106a17a42fc8b0700e9050e0cd814310690cde1ff833688df1b5423784c109fa14dc5c0844906ea10422c0c599004111765c48774884b177449143fb8b020d1c29f845706d21de4423842507721d7c04883fb07050ae60428b3300b611741e340038196030c06480bd0572000c39f4433886600c452f4555883202f421443c9869e207a12ec8070ab228642aa85d10792150c12e4779882a14fc1a3884715e111b62368994822f045c4ca42ed85da265204dc09b132910fe21f899487ef2c744ca4227844e0fda131c26313291d465ad8994801b00344ca461b8c362652289c5131329050e0a1899486170c2c4ca407580ea2652398c77b1329139627289948e532b9c4ca471195fa265217ac2f5132904fe113813e8017089c005421984322652387cadb13291c3611389ca8e071e6c4ca40838106265236fca6513291b5e47f8994862b089c18a45ff8bfe2652344c9e31329151e2a389948cf7089c4f3464d844e260a037c06f1329085610a8994847308e44ca42118422265203fc22700fd086e10d89948c07089c301423f847e26522f5c5eb13291816113860480e701cc4ca4217842e265217fc2ff132901e6113807880fb089c03e4223844e088a110c227044109161228994848f091c4ca407780ee26522fdc5fb132917f62fe899483c3089c0f0424384862652124c24913290c0611383008bd317a44ca45f98bf226522fbc5f7132908ee11d899483b307644ca41d383a6265217cc2f913290bce17989948c2311a42c983470f06278228dc4770a6d128e5b1899488db0be44e243918eea0ca21adc0bf0e21064e57084dc811302240c988f08427084c4ca42418386073439441eb83f607f402e85ae826709044ca4115953e0dc402e85a505ee04ca055c45f08d6119c22982a5022a229c452889f1182017405583710b4a0bdc54f81338c322462055c45308ce11ac22f8115054a0ab444c88c1113e017445288a7015604cc36b835b01ae19dc33a849f0212041445588b113a607ac4ca81d903f62c5c0f1826704ca22bc1c88563088e1b0445941eb839217744c085bc8267114c233846b08be0abc08a82a5055a226445388a5113e2304099884d00ba02ac33d851b01da03ac3b788ed13a222bc2d588ab08da226444f805d13a216ac45588ed115e226c452899513c6078c0f589d3011626c404680d5109a19d445884b70b9e26042e7853f09461fdc3ff89350e8215a42b5861106ce0dac535875d0c861cc413b451b80ba2a140838975109a274c3b781eb11da27444f188af0b562654455846d95ba22e43fe8b3b02c102ae23380ab054a0e6e45281618cea22c2055c2ad054a117c23582e50156045444c82a51182277c453889f026703544734115854a11b2055c4671149006e20b84eb0d120e6c0ed867d0c261f943f387ef12c6058449587a502be214440287870c9a016428d86e70ea21c3c00d813301561b8c49981148d0f183c2c181da8c9b11ac54c463d8d0e23e2073c41701ce1c343b840af820e02bc08445c3880a169c33143f589821da21f5c53f0c1e1f943f6893512c61d0453a89170f160dac1f5875d0eb21cc42e1863b0c7a0fd413b45f3901e0dba2cdc59313c20d1c3f38b9b130a1bd448842718ba609c22b3c58d0f7e24744f0450f89fa14da274c27309d103de1f180f6884b14fc51088470f590f0641982a7106d0ed63c689948713168451a42fb8be6265216fc9e51111094e32182530c7500e65ba8b4f07120dd417d86bb0d6e26ec43d87af062e069443c88770552216416f85a90c9a19e449b803908fa14ea1c4cb4f0d7626ec1da887a85f72c041c48b4f0d222cd42bf853f0cea221c35d83030d6e182443e88150f5e0c5c43c887707822204234834715b20aa4418885905be06943bc80570c9a0b4434f82fb0926265425884250f021eb41188977144226b43f580bd173110964ca80a505020234098853f0db624d42b481e303ce07ec0df841d11de01fc333841707622a8415e810d17050f0635d8b4f076b21dc56c82a9106221642d682de87131aec4258b010f5e067c17e83d483bf11f45ba41db96fe19f201ccb0111020aec449888910ee00e444a81db0c6a230c3f3893b14962aec445884b132a066c4e2831b0f5e0c6403787b101e20e941e0842483b7222443b8039112a22041b988930d0a117c44887790d960b440ed8227128612dc46c825b0b122234312856683b70b4443b8039112a) (q (ReplayFast.packedGroup 6 0x1a0208cc1190d0104860908680823f047c34045118d4a1442192c6a506490f7e35283de87571a941d543e18d4a0f82203c6a5080d188e3608a268c431adc513460b8d76289a2f6c6b9144d166e35f8a268b231b3451345618c56289a18ec31d144d0c6e18d8a2686330c6451345098a12289a28dc62f144d0c5e18b8a268a1f18a451345078c42289a281c625144d13fe35a8a2689fb1b2c51344f18d8e289a0a0c2d7028113560af885089a311a42cd44cb8c7229aa13ac68304e90d6e065835a848307241204263874a098a252c6d511c10ce623384a481371b4404d42718b2209c2073c33901cd12ee20b87868943174c391449b8cfe1ab2249c5a317390f6e2f38b4c84ab077457b41b384aa06ca04ec09d07b5059e0b38b2e83af18240eb8a2688db13fc513445b8d8a289a215c0430489023e0478ad285e70bcc34043ff8b4610fa1f4c17b020d0f5610d85be87671b24513438f8a06289a08ac47f02290b7636a8b86856b02343ba846d0d0212c4429401b8942006a143c6e712d61b8c10682870ff1056e0ad86808567189c132857485371024331407581e61a4403a82dc84ff240404a88b0845321dc04a888e8417132c340413d8d0a12f45b7403989fa146a014c6270cb5007e44687a71101000e3bf8b030352000c17e822880071a0401484530cea007c2618b030e061b3c339820b00060a9413c88ab03ee2292001c003003e1b3c26180391606082c370827f027a197c1348324827b2c0c3708039144e007c36784c3041621e4345802908ee222433a8887082a237c4408673111a0dcc229840b011621dc13482650502182c2bc4003803e130c58187030d9e082c43c82d70ce6223446f88810b2600a423b88890cea221c40a887d064e122401c85c1027a06fc0e281c110b2000c06e86e1064a09fe280895684532c0c367833284172c0c178845c83ef032c1c740298d9e2c0c0d4833316060bc4367801f098619cc58187030cea06a446f850f0a6e14041d1853d0816126c014808b06e600e451386e104d209940fb888d110e21e4444888110ee1a2c22c841505020aa4305899f10b107de34082a5114a22ac5bc879b085500a617e8159005201f2001c4590a7e205c2f68a3b0536000a09ec415068e11a42ac87b70f6a1cac49f897f1622109c06480bd027a08d40d3c20b041a24a20cbc2b5145d0656234892b130a1bd2080c1cb1731007e00f8b0280cb065423b88f0803f1dfc0d3801f00932d2c21a401f8352069c15983d5105a0bc416885e70cea0e9401c8a270d9e0ffc23b801f080a065c29d865f0c46022c13f810100fd007e3408989003e21dc5bc8279113e11a422d8876803f03cc1938939054a205443e85b10d2218d414a867305020c1c446834709261eb43db87b511721b6c395885500ca08a400f81cb076612a41f48048803f0a04183885500ca08a41a3868b046e007c1d984a9012e012625d83ba803f0d1c064801f0282012425d81f684530d1c34582290bbe12a40fb80c90092007a249c3470a7e0a043458469135a1fac51081c10452177c42a87450de61c641188b9e87ff069c07983d5105a0bc415986810cea1b3c1ff8877114a229c065827908b2116e339838f11550ffe01c8a270bce1b3c19183270d2218d41ff82a510b20a5444488a10d160a0422c84150ce62204305888c87ff19d43b243fb88ee141450143d58d9e2e1c3bf43058c462bb2159c6cf09aa0bf456542ad868e0d341a78794834f0c8c0d341f7857a2a84104845a834f069c01c86cf058a0ffc0fb88590cc6197c2d185610dc21dfa0fbc2c5034e0ffc46086cf0072198c32f85a30ac20ac437089da834f17d40fb87c28073069c01c84ff108607de152877c807307dc01c86cf09262d0435d41f7834e17d441b81f713b6130c15641f7834e1a8401c81a907a9069e0fb8039034e06a441b86cf09e20acc26882c596f61f0a159c6cf007225540d384930a0e022c32f86b51411069e01c86750d9e276c43f81f712aa2e0415981a70b0a238a159c9db03ee1b3c01c8955170213c441b84d1055b0ac43e141f78072102c3d786cf0d76141c45d41a7892614f4281848680731b3c01c81a703ee13441ff8b7d12aa065415141f7906e07dc153c8670ed107de01c86cf03ed069e01c88370d9e17d415388470ed213fc0d342a78bea00e441b86cf054e1fcc0fbc4ff0986069e29b80a3060900e631a803909fe069c4678884834f0a8c0d386c3058a069c36182b2834f00e428181a713e623320d3c6730d22069c46882ad1669069e3678675119600e424080f309ce114c31a81a7129a231a0d3c9fb06d221b43c781f7130a0fec00c89ac807320dc36781a707fe102c29486bb0d6e18a40458175007212741568768834f1b3c41b884b109a211c29c81a70545213642586cf106e0ad44ed81a70a7213c4445484b906e213442584c311171344433c2a70fe5212e367884a909b1b3c41b884710970c1429c4847898613443b448378d9e188435b86cf0c42179c32f85070bce1b3c2058b27011516ce2d98a26903f0a943b747db903e02543ed8876903f22241578866888b014408480ff088a2a02407c87b1152235a3e4c2d912791efe55d859714d91ce6257869a8deb1bd4359432188be0c82399cb93144d10960e48424871f0b840e4842b05221ce449f84210a92) (ReplayFast.packedGroup 6 0xc6404580550092028400985710af2168c0f8405f8b4610d202ac5f50806197a014c6d10136168402a80290d3a196a014c09b0b42000c077802906e20e2c2b7809e805300a436880ef0c4e026c204808b07fa187c02f80090fba05bc0148627013603bc204808b07fa187c02f80090da21f7424e816b0661017e01480ef0c4e026c204808b07fa187c339805505fa20b42d080030cea036402f8011024e12740bd80b480bf000c04d85a100aa0bf4014861f01de10241fe8627011620b4339867501b204c40dd83a9025e15dc31981ed00bd06ee3e18013103d04c60dd82c5075215dc0f681310fb603b4285844e83770044093899681b3036406d800f153e078455587da81df015434e80ee82df05c4198416d81161f74198412f81161214285812e826311e43ed40ef8da2026c2d086628053015404d85a10da21a840148003013603bc26383d509ae015441682f1026208841ed86470012004404a876e8263000c04d80ef098e135c2d080131696187c1ed81bb045215d2077c673013605b400185a100aa0bf41b8813108f203bc44382b1107d03be02a898d05fa20b4178816f134209ec077416f813605b400185a100aa0bf41b8813108f22dd2098c827121a04c2077c00308ce1b44077416d85be000c22f805505fa20b417880950da22294455889710ee09ec077c1f7121d016e38683150ae5015602a809b0da203bc199832b02de16840b686610716124c02d416d8c4e15bc30e808a81df026c02a83710fb6000a04fc2030fb5016e204823c80ab026c2d085710c4e01544e989dc80ab026c2d085710c4e15dc02d86750da2027c02a81f9135e298a02ac67501361684339805b0ae201543248577013e0e4c1e380330409015604d85a10aee19d402d8571013e07b431386d10ce6000c0e286a301b2126424b816d016a11441d4848500aa217c102409f8c4e0e8c36886730b42000c0f8800f000e0d9404f829b0d46017c24b8395090a03bc4f6409f8c920ccc04f839282db0ae40b6808a847b26bc045405b81361684368832d00b608f44ff801107fa17d432c84d10c4e07c42bb423d8136168436882a10ade196405085e704790a86196805b0136168454880110da2026c1fe85a105410cb604d86d10b420cb41c48a9100260ff415043898b4206ec2b783db0cb2004a196c09b0b4215c404d85a1000e1b4433986090c3e189c00983fd0bea0a6c35184d1078a24342bb839308a606ec02f8b9513a60cb418183890d162174157887887131ab440589610cfa2304456405b81360e2402d4229918208a21c4c5a10da20e241fe8b4900110e262d086d114020024150c5f50cc5016e04d86d10b42215c19f833d07420a841c48a9d0c4e07c402d82f7011603bc228817d02e20cba150c2a100050f5623883df0a650a8632380950fe5026e33a809a818b177c25a8069068a1bfa04dc673125e026c06285c10bee261c00186d107aa0bf424685930ef20724150448d8286181a1eac0cb09190316001892f018a026c3688673038a0f544c3848d86a6262a1eac6d1038a032c4c3435b8392032c50d82e1129d026e04d8003125e1b444438465018a19cc439888d0cfa0d4c3f381c5125626142e08a1086a7286c4b987788137221c191892f018a19cc439800308ca12243688635013607142e085ef10b2205443e83470b4619f43f287e70fde24ac4c287630ab224442a880190cca19ac2468427095a1f8c3e2876b0dfa02e43ac836f0709026e00184650da212c433e87e7125623a440a888d0d4e06540df882d01360cca150c3470611071617e81c4851f1ae432b41c584161a8a0a1c19b066503160a18b4b018a2dcc44040c582862d2c0628b71110d0316339814316960a84368800308d6050c2f383a50c3e196c2bd867d0fce24ac35c88e90fde1e944c287e512c60f6c1038b4b0c6a0c9c1a386a7142e12ec21381bf0cce19ac20c815f0aa203140e28703105a0924098865f00de103a062c7e712561f9436d881310b2040450e81c3051e0d6c06283d5168e0d4a268c5a30cc5050e33984d1125a19cc26889870ce6262c0018635064e1de43f3892b143a0bf40a146bb85fa136c35146b9893e12c417e86a289a3000c40a887d110e1f0c440888d10860ec435c882d05fa12c426846b98762000c36886a3093e0f3426d86a709a206fc12446978b421a5a038c07111191ade23c83768d6b01bc0ac46a581aa133c21b42f38c1e1fdc3ff893512c61d0448b88110f061f82166c2f3042e003409182cc8d03182427386208c7311341efc17b07bd18be08f872888ab105422a405380a6034c084462b80ee0922314c415007a11020c8c5370146064404541a18342131429c46258bd2197a26fc50f0bd904c609884de860304c418040db8262036a270c13109c101fe098807e80f704c403d4079826201e2095c1310255036609880d882a7054c340415982b21a020aac1550d01055e0ab868085ff0bfc340419183221a020d0c1a10d01134e2698680898b1314340418d831a1a020c7c18f0d0101be03786808297052c340415182a21a020a6c14d0d0101ce039868081a7034c340414f829e1a020cfc19f0d01066e0cd868085df0bbc34042fd85fa1a02067c0cf0d0101de03b868089b3136434044db89b61a02091c1230d0105160a28680823b0474340411b8236))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0431d86090c41004e0d583b5076e0f143bf4009808a2c0c07481ab086a0c6c18c83170b22263406c81910e120784205829b0a7614e40d0850708a6127c2698221099e00243a583dd002600442c2868505b213242a7419187522e243bf814f88ee01940a7819081b32c0c2c880e905f22e22022cb0301d20c5c2c88b89008a0c0406c43c583560f1206cc045086a13fc236838f15b203621e0c1ab076e121c0b7c40b02dd036658180e90b222e2416881ab06360c5c4c680d90e120ed41db83c110620f1623e8796878326843428a05121e114c3cb43b587121dfa06cc0e90b22102c32f83b50c4a03643b943b791aa0eac44488791102221c231813c8757128c4c3404595b22c0c0748591086a0c6c27f838f03560c5c1d487090816197c0b780230cf211f44d9804487532e2417c81ab0efe0e243cb847d074e21e444081b9110d0e9e152892d114a06e444b41b3857a0afc10481b3021a1ac21d0c1a305de0cba0f0c57b0afe07821cbc4cd16f90e2e22b8347082a24ac4c2897d04622c445cb438980ba1204520837e86ef16342e78a6e86cb2c7c045435981aa26c20b3c4690b1a059a18fc1c9063d0cb602e85a5040909163f3892b130a1aca112c22504890c761a38593125626144a589050972073a18ac61111010bc622d838f025e14dc2e8860a85d3051c04542c792760b1c34d41cf88d20d1c2c98a110ab2154448880190a862b2436e871d039d0b1e49d898514fe1a4c549834d0d061a141744239863a137a10cc4fd0d2e08a2050c0a10bf108562d181e18b2207820bbc0b302ee14d20bcc4cf08fa03540bc41598bfa18aa0a6c1230d6a05643ba82390595052e18b85ec8073130c0d48038828b08641218249042a052c0a6814500de01cc045832f10e2215a15ccb3701d105be0b7853c854313fc29c429b8a72008c32f407789b201dc0ad42938cfe1bac577879f0c6d091e2c1860f0ab61f542dc411b9672046c04541e18a061984205822883bf067c0454147863a0782015c247048600ac03d404581d2102c43b853d08fa0112085c30314b2139c0ef853681230c8c42c82a105362c4c3848893102a21f408588810b120da433e87e50fce1fbc4b1898512761d8c0a3849b0d5e182430a861709ce0ae4446853f052602441a3888708fa233c43d81a90daa0b7429b82d1093e249a15cc5a916020a9e2c382dd0b822aba150c32316ea118c085888085371cdc0018b130e110a4e27b84f310d21bac2ed83b70db1042e21c837710b20a6c446853f02160e5c384860f1626092c404880d0e7621dc51284dd08760a4c389410b88be042c038429b90b210e41bb80f30a9209ec58987090e6e0e5a13dc46308b20d62134c591035208fe02b80e9066101663f289630fde1e940af844d0896139c35587a900b202041fc87cd06f20dd41d3423d88be25ba114c0e903e103161f280c4844f24a45c2868f154108860118600840715c4097837283e3140c27e85ec83c3084c16341c58e2a274a0cbcaf502b505ee177832882f31a941b1815a82d7000c0b588b082df008c29d865f092e101c27f416b80060a9444941518dc20c043ba840b044d04c6180807f0eea102c464412f871e1882081c38f0fe9008e01185bb0c8a182421a83cb093e000c3bf813105ba1b84168830301ba140c325849b13aa249a06ec26907562e44012c05701d1008e21a83cb0006009409880dd0efe10d400183cb004a04c416e82d10dc20c9c011849f0c9606ec16284c501b2249c48f816f01df2204443858913c1036616e8003062e03a4180840b047e2322012c77f0bd20eb4012857b0ca2194c21a83cb0b82127c0018b0305ba1b840d482d101b2114c23e84e302a21ec407481270c9503a618d83190115036618181a90a76089c273817d01160c64077864a804b10d42f280250bd2008c0018b030daa0b7437081a90cc2102c29487750602053c081817901160c6413281fd037e0b44472864b01b22632012c5ad01ba0a8c01280a081bb16b420286d50cc10286240805d01c610cc5d0409b90920aac4584055800a01440fd802f15490096298852f0cc1008e21a80030b4604bc02a80230daa19542958531032e0f0404d80a1004a015c20e8204813701740718433013500960cb83c115aa028442b8057015d008e02a85e9025e10d42d1800302d614bc2058529080a2b54050833306621dd401188570efe078418080dd019e234c0454023804a07bc045817900461dfa050cad5032e0f04050885700a2042401782048143028408180e901d6022c1b981ef0ae9028606880a082d7168c3304055886a168c1e58055086a04bc00183cb0c0a168c0b581fd03de04c419386d508ea2e042b28661064a0ccc294840502f20b443bf8103016e0f2c2e0864b02f606ee2608999054a1f0a0bdc49f124e1ff400f816f854a2aca00fc8b90de621cc00f888682d70f2c001823b0efe0b74098c0a1119e0fd2097c55d079610d42f28003025e1b5433b80a0825f168c0fe81ef0cc204bc292852f081614a42028331011605e42b8844b06e501561d9873300a904be153800309820282093c67f11b903be553892681b314fc51e40a1919e203a04fc67f1585026e20285a107310156050857080931b4401485030bda0c6c18c808b0d2e1884024850906e6017c2b840498da200a428185ed0636) (ReplayFast.packedGroup 6 0x231435d87c280830c6c18c803f008203fa05dc05d0b4a0714084407f837e2aaa00fc28103660a7a004c3230efe001c03f8859003e224c4c685dd01760b9c25b869b0ffa25840048b03027203640d585950c62119c4408889022a221a00fc0bb00fe00245818007131a012406c877f009222442e984f1102a12440b88877032219f414087e50fe21f9c3f787ed0db61cac3d2874102821e841f7801f0c76094c0c186090dd617b431087cf0606139c27c85170d1a04d455041878a0608620a0c17109e212440c88877009222442e98881030e221c23f8140830f220402e89851256282c16b828110fa2054258855512960d041a7834d085a222420a87d70e7e061c0e0843c82e3114c233846b110e050444040bb8646001c03f817111262c0c42c80bb112203643bf80bd8336052c05e867c8297119c235888706b2220205ec7e712762aec0bd88788177001c03f8171112626342ee80091606140c05e821910f222044398b8f08d629b203fc0bb00fe00245818007131a02ac09c80d90356192a09cc4fd0a06052c18080690efd02ee05d877e818f067c11440bb80fe26340e480091606001c05580bb01b21c242e98b5d0c960b8c50240bb8156072427e85030176086449685930c96177437640bb85a2050a03fc17100122c0c02484f105c203644c681c9000e1c242e980ab054a19f440c87f10fce1fbc3f681d10e5626143d287410196031c05d833b0942154c3d08543033201fc0c181390e0209b411b407f803e01fa0b8c77f04422c0a0a0c4f100ba045414d80e903c2182c4e983e9011504061958333033e03a2004c0090efd02f627e831705de08e4197860b02e2077a034c2b9065500261198b03000e26342bf800900d207cc440889308d61efc0d5808f90f2066c0bd40698e1213f42bf80691102224c23581ab0ebe050c177887880d313f42bf892d08d601a415281ab116101a6235814305de0a9444b875f116100264c682331606001c27880090c6a174c0f985af11021de423587e507b2063449a8859037e081402b80e905a500265818691131a08cc0798327000e08844978009102a21f414a8877050e0a0416b846b0afe14fc2588347032a023c3dd876100d2177c2e58141017a03240808929034e26b40f281b50f6d00264c68007160608cc110892f00120a9411ac675114900260e484b106b619bc004417b862e05ea119c233086904be06f812e8467263400382350e1207cc2be85d3160608cc29f881510fa21dc126889305ce12dc59d81ab0fee1ff43ff880108a6119c22f893511721d043d28917156a1e840df81c1039609d4384805d000e2634160857d06f214fc598856b0c120d9c1b5862309961d7427386eb03061472169c709131a14fc2f6860916620b060f181ea84eb0c0c18b81910502273413a8951021e107a14dc1a50f2d09364c68007046a1c240f98b03046613c4248819110ee0a0412682878cea221a126c1f310fa20542be85d30a7e12c4233855b031a1f943f389610382072c49a892b129615141e48555069a2ba44944235931a001c581823300ba14fc27e85ad167a04dc58b815d1722078c0c081bf0a1e2cb432d859b07c61704273857f0b7a1eb43da89350f4a15ac1b3805d0c9a00cc30c839508a614642588988846701740cd81370e1208841ac81f31126221c0f98467095e1d7c1bb887905a208c618b8328844f0b8c39c422189e20bf40a1413789fa16b40ae8330811f105c118868f0ce101a61a384b10a7e28844fb87ad0f6e1ed445c8667082e106436d872b127e286c0648069034e0b0415e8221026e043412c81c10466023c143406980d20f941dd4221846a04dc1604187816e12c402a8553030e244c3e241f38ba607240e7c0ab031906ae2ee82e7096e29ba0c3c181030e04e407f8237046a037c126862882cf0f8c1a08166831b15fc511416787321adc1c9415d93e22e42097c1e3053d04764958467068e12ec4c2894b095a073a070c18d023a055a03fc91514ad01560ae84ef136900e61a6894a803f0fbc53086810c75002623288ee800f2b6400486751606276c2c881a9000e0cc2009c2a516ee0b4a003c009131a2c0c21a89db035206ac17e859106360c64110801300720e3c23b878900ca04bc5c680db0f86001c02a81f30ac1004e5818591131a002421a800301b2088444381ab102a03a418d830313b6124417e81910e1206a43c6838905be22040b3829b003e004c31084010ac21f0c24e812b02e602c4374401f931a221c2e9881511020e2c3c781a90f2e114c43b828110fa015c273852701c21f6405280df0f661ba403f80b70762007c4518a3b0e8a07040e58541044d0a6e0d487970a52148c0094221863616444ed81ab05fa06a43c680030e12088423b869f05e108860d4838905be0a94452831f113d06ae2c88b8901d206aa0f0c51b0bd906ae2c8832a834316441d040d9931a163438440a38b222daa009c1ab119214e43d983cd00fd002632580091606164419881a90efd00260048013160603a418b8591008b0c045c440138012011458180e9035610d418d83170b22004c205853b0a72008c2c2843101b2028a0c8c9a110f1028e1e083c50cf1004e0048045160603a40d5831b062e10d42c8898d0e1216342e7801317120b4405180d988ee1dfa051c0a30a76127c1f1869b0ffe)) (q (ReplayFast.packedGroup 6 0x1c009867f131a009c502822d048d00c601380070c6a0364018898c80771fb43a087e7130a1f9449a8027000e18d406c898d0ba60dea01cc24513c100c63098ae48027004c0188893119e21ec40a887d00720a1c3698379004e001c31a80d9131a174c23489e1068e1f943f3894b12c624ac4c2849f15361acc2a880b705fa068c332815b013a14e427389030d5d00e640a887d050e009c003863501b20fbc4c685d30ef21fb43a0863b0c1a09c43d087ef0ec61f9c4c2892b08d6031400d8039068e28440e081cb0ed624a41c386fb017200da018c2a5131a009c0e485670735004e0098743002600c40ef88868063004c43b8013119e224c0d9877f10b221ec369888110fa009c003863501b2017424081a90922041c43c80df060e00ec0a888890666105422c82d10cfa06343f24013855e0a941cd81b3054a227c210898d004e18d406c85d3151e216c4588013121e1b4c21081c9090206a402e849101c602bc33d8333016e0bf40e880db0cfa00c422c87aa80271b4c4c68027121e2e1c24882fd0026225a0d9c3230366227c0d988770736243c4c680270c6a03640e485d3000e119c33e87e7130a12841a08b1b0fca282c0e78819003620843ab836d0fbe07863d5885a836724e458188cf03661d9415281df8cea224a0d9c007012a009c31a80d9131a174c233867d0fce261458d82a5102a216444483eb0efe0546216847905ee00c405d40f983de087c316826a807726340138007060e064c01d81508097001c33f8027131a28a43fe88b90ba6183c29f857d08c203e44b88551039609cc0254195800e19fc013898d14521fdc4b1853f08c203e43f082830382072c139882e831b1cf436d8a0b15622154142844104121d6a0a8c98d004e15f429f8281000e1a2c2e987e903261784404880d03ca1c4c39d83c882972634013857d000e183c2e987ad0fa21fdc55b822f13e904ee0cd8358825712fc1a2850d0d3103161a3830913c100ce2088324804f009c01980c511221dfc4c680070006224c17389bd0ffa25840c6867d119e114c43d84350daa000c0a882dc818b1dfc01382e1131a00cc00380c50d222d5c4de82af0fee1c244b182a515fe1b5442d82dd0b46042618085990dc2080433040c5806601260b587088067009c084889100922dd44c6800705ce26f43fe88b90cfe12dc12d88810bba10d4003898d0b5a017443b8b170c9a02540df8033111216f421640498efe10d4079898d0212001c467887b1122224c024853f10fa2054013829510ee0b5c1838281012a222409588810ef21f943f387ed0db6258c4c280c510aa178c3f585b7095104ae5b080490da216b402e8b3d162e11e40ae864d1722099c4a3832b000a00bc019865b025604141ca88430d42111c24e4109800e009c4c682e1021219fc5ab84b7055e096c15280ab084a06ac2bd877f16062294496847f10b602ec02e8aab005e1932084c0270e121dfc4c680ab16060a9432586d116c209e40fb8234804f0424448813b02961dfc003898d0bba233c43d81950ffa25840c680270cf906564fa8b8f05a2117443c4027919e21ec36a81a3086a009c4438469014222020c6c98d0af615fc43988ad0902101458086d50bf2129435e414b82122dd4084813b160226342ee8891086a066c003867f131a052c43b8095111205c43e5867d024e221c3f380d508e6261447885d514ce10420b8c98d0afe21cc0a3c2f7065a00cc216413b8212233c43d889111261b4417e814316e900e625685df00710426084870902761dfc4c6800705c626f415287fd12c2067458186d5028e009c4524147864e01b42fc8b59125904ee08482b1054a20cc57f8007131a0b8c4de87fd12c21de40e482a50fee17740cd80ab125a19f409d88a506b210d209dc0ab000e19fc4c684af0aae0efc2a58289084504264678aff054a040645882fd004103d63aa889c804f133c09d877f08fa03541cb8437004e0422034c4fd00d1001e56c8323000d01de07483288013034406b8766800f05c40048b03000e263403b84b701ea20c4172812f0e1213f4080868503220c5c41c832a82030b9425b825b020220ea07ac009160603d40c8831710720ca40a389d281eb05c44c680071606002407a8859031a1c242e780d910ee205425b832705b61a145258377147e096c3fb87fd1002114c22f8887110224d445c87a51112017408a853f08c2245c0df81eb03c615ac2b48367099624dc51584e70dca14720c6c4b709fa01a43a882d103221a1412d888100ba16b459e8b17030e2e44133823b0e0903d625b82e5025e03d438441018202061a097c0ab06ed03d617284b709fa1d440c8868504b603d4080c57f01562b0a07ac1871259031e198830301d2015c0fd812f020d01de0b8869100122c0c003898d018e040427e870900ee20c40c688350d0a03d40d9418d85f20c5c0c6832880ef1c240ca80770d0a0b540d9c0ab140901de0cd82f9036601dc118885c80ef066c17c8076836708c445e419583360be442c888700ef0ca406a835901d201dc078806f1191063617c818f033e0ba2063c98d02e200245818327000e12bc23380c7020213f438483390b9e21f416389c0818f05c40048b03131a15fc2c980d9018e061c251888082030be408041718c961dfc0048b0309e21e3438781a501d1050617c8142826b) (q (ReplayFast.packedGroup 6 0x1360d4847d0026001c41c832906060c4c3ba87e100ca013428980d10edd0276009809b8352020632586d30f1900ce01989c880e3004c17c819d02f100ce0198b02809319fc16d8307050201d2019c70900921dfc019804b83520282019c6d500261d4423e81a9066201c404082a50026012c003839713320b1429b85010065020603882a5131a15fc29f86d500261d440388279000e06a419883030282064416e82d108fa19fc44f8081114e118c5978ac30fca127c4b188db0a6d020600383030daa0e5c33f8421002610e423780750fe61fdc2f4808080e30b74168800700261b5423e81a9072e0cc4440887300e2026c231888908de1f0c025c5e90095026e4c686d5002605043a8819110ee0a0400381a906620c0c16e82d108fa0e5c33f84210a7e0244444846f0f8617a403a87f70103249c24f853702fa0c1419240758db6258c4a48163057e1abc0878113164901c636a867f0cfa2b0c3f2849f12c6042a025c61f12c900ee4c480198032216446080198efe2c0c00f84af08ce001c33f8709131a004c079803b009601c42c983470ef21a9c3e587e50fce1fbc2a685c90bb61cf449a8963125624ec3b187a5102a21f443b815f08aa285c21384bb0506006433780e70db21d5438f86fd0eae13540d78385053e29dc1b7407180762202025c013000e26342d6805d167a2c5c43b843f13a2078c04a876711122a7c23c81710a7e01c4221885e8077004c2578467000e19fc4c684a300ea096c04f892d0af615fc0e2401f803e2622018c827005318e4224401f919e00c442c87090052007c1518893131a1de43f3892b068e164c2338013105a17dc38186d1051e127c0df842f1062030c10581450269007e009801e8053004c2338709003e0a8c04d8007002626342fb87030da200a424f853f0afe2054418807111021f943f787050eda24d43d2860907c628942b4823d0a420dac0c481850eb21b9c0f38876803f21ec449882d0bee007a018c435119e0a94018898d0ef21f9c4958a1d02022262018c2a5119e1c243bf8013000e2264458889f0da200a4387805d0b5a0572017c08b04260b2a015c941000e1a2c009898d05862c2450c81cd1251009e0f68688803f1c0c3688b6104c60504387878d034a09840154013864610d40178007002619fc013898d0076007c3df8a0505a20b8c17388790efe00bc1bc8b0300261a4400380270c6a066c0bc85111551007e3bf802f08d6114c01d83791606004c013863501720b9c017846b160606a423184530076009c31a80130d221804003867f01b2263451488030ffa254c45c804b013a182400f8877114e2ca4250866d06822b1405b8065086e0ca45768998803f012c58180a9004e18d401783790076114c23580b90352118c15288151112007c43c8031162a0e42018cb03015200bc23180270c6a0a94444803b102a11ac0d4804b06f2114c05c8009035a07b450a8080803f263400380130cfe009c51487ff0e8200c42e9863501b21ff445c8b1b0fee258c36d873d005e275c183828109ce25440b1844b02260f5c06f8a2d04e6007a025cb030152263400380130cfe009c51487fd1172200c4a9863501b200bc1bc803b08a611ac05c84630d220c040258877114e2ca4250866d06822b1405b8b1500ca10dc3ba80f9099a06ea025c0130d22009c31a8b03005e0de401d845308d602e418080a9131a001c33f8a290fee258c23182a5102a22240258b1500ce0fb4032877501d601443b381ad025a08740df81b1018a2102025c03b005e118c013863500260a9444488150d222c0c1bc845308d602e418080a9001206b40f68081018a06fc02540c5800e0c3c4c680270ba618d406c80130cfe28a43fe88b916361fdc51e812b029219ac1a58381145a25c413986a9113a1ee40cc84ab02221252040c98d000e004c33f802714521ffc3a080310ba618d406c87fd11722c6c3fb89630e7a114c017863d0d5e139c22580df01f607ec0df8a3d025605243368381053e28b40f482730e421c943aa84f5010102e60d484cf01aa1a940bc8b1500ce0d8c1de82ef02ee0552054c98d000e004c33f802714521fdc4b189350c6a2d5c12584dd052e21da01dc02f000e004c33f80270c6a03644c685d30172049c33e8a050fca1f9c3f6803b05c61cf4495898512761d0440a887d110e287c50888f500620d1c25381c1039608ac2c7891110ee24a4321866d0eaa02a41f98721113a07a414f40b988d22622017c02f0efd02764c68007002619fc0138a290fee258c50a849a809704b41fd8364805f2c0c497802f009610d2017c02f0869012e04e81a90842004c02e813b01c60b9c06b804b0b4a193204ec007002619fc013863501b2263404e81ab140a04ec1718880813b001c009867f131a009c2e9845f125e04ec1738b3b096e14540978115111100be4c48b03131a009c2e980070c6a0364009867f017206a401781270cfa281425e87e50fce0b8c505898511020274240805d06fe014c2d2815101be18cc5348888805f2c0c4c680270ba6001c31a80d9002619fc05c81a9125e038c0628107005e0cb2083cb03000e004c497898d004e174c31a80d90cfe02e40d48459018a169402e84530c660bdc4f2888e818b001c009867f004e18d44c68b570296205443e887712c6065412582d1142902e63e58988813b) (ReplayFast.packedGroup 6 0x262a48007919e001c44d82a510f9001e00b8007114a001c1528017110d001e0048aff00121dfc1528161054a230401380ab000e0064009898d0cfe12dc17288d904b615fc496847f065a02ec0688710801321ec191877f000e009c43b801b012a077c3bf888910b2009c003898d003219fc25b801f00121c242e781270a2a1a4a004c473004e004c010846b1102017459e8b17036e076400489090ecd008600c8027096e001c2398013024e027c2e082d105b60644010800901122c54185808a8043085c0e98242803f006401384b7000e19fc3bf888910b22634032846b0ef2096c09382db0b9e17242ed81910e1211cc40a8027000e004c1ff85130ece03ac02c401b931a164c2bf8027000e1cdc032401980322bfc5808019803621dc155801880370ac400cc0210efe007c00d8007004e0c8c00c8095054a03540cd801305f2009c0038859111204ec23983750062065a00cc01305f20c9c0138019000d006e00b883f114a0aa400d401f803e008633a80171311007e3bf800700260c8c17c8327004e007c00cc0190041007e0138007012a0a9400d80d50336009c009800710b222240a084730a221044478401b804e004c003803b0033050431a8510802f108400b802700320c8c00f4017803621ac00b401b8562005e01588310056233c43d802b102a00ac1918007131a009c233858d0cfa1f9c4958017096223a443b809500ce009c2338007131a163433e87e71256005c25888e9003600ac2aa87e5126a004c1f78353006e1a9c064853f0c1e246c598402b931a163400b82af004e001c233867d0fca258c25887ef0f4a1f9c49580cb1466057c2178341085219ac5848845143a1e0442988e90aaa261449a804d0f720fc43568259061a20cc0f0889e802f233c015887b00a2001c013802b10ee2634233858d0cfa1f944b180170d16208c3fd88250bc625b41838b130c1a13ac4ed8007004e025440a806707a600de4c6802708ce163433e87ef0ec61f9c0098347023a17cc1c14017805620c40158815002600ac028804910b2066c43c82ff06521dd402b806f014a0f8c003898d004e119c2c6867d0fca258c181863d0fde1e9415a88770ec61f9c4c2892b009620a458488050eaa1be40338347070e286400b803680cf001c0138095131a119c2c6867d119e0fac032c85911120544440404b80a200ac0cd8007004e21dc04a801300920bfc31a80b7009601940ab84db04160044317887880cb047c43c404b8336004c17f802710b221e4444832900960c4c3ba807303b21e7421f88f102b20e34078405180561d0a025c2cd0ecd00ae57f8007131a009c233858d0cfa1f94157804d0026012417f87e7130a24ac4b186db00961a2c41187fb104a006c02881bf03860a94419885b03360ca418187e90c7a1abc196877700550146003898d004e119c2c6867d0fca0abc026804b0d162094028801300920bfc3f389851256258c4e482a5143220cc1a0834703360ca449683030fd20c843d54051804e119c4c6858d000e006c345867d0fce261449587e5017e03341468807107a0ab412e404b809a004c02482ff009601440df82a5112e0bd40ac87f30416048c419819b06521ad43ba4051931a009c233858d0cfa1f9c4958805161220a44c287f112a600644678013100e28643b58771069e09f43a382eb0521012e026801300920bfc146804b121d013615288188097066c4c6802708ce163433e87e7130a0cec06680bf016e24ac009825d086a0a941a38329113e225c3ba806f162a1ba43a48152809318d400c8007119e009c00988d70a22050442440198646001c33f8421004e263451f801880730be4185811a804f009c4c48323119e264402580390346004c17c877f086a0ca416e84a3112221f440a804d110201740718481009202bc06988790ece1dd403786de809b26342e7801308d22cac18e87e680930c0c009805d01c6120405780d30ece0124344404b8072068c00980808093001c4c681e3032607b201cc039004e262201cc77f06462c0c0d488cf131a0124026805100ca216401c870905ba012c16883148073216443b881510fa001c33f898d0026173c01c8693024e220422c888902a214fc17940658026128a028c1a9002603642518859009621ca026c09d160501265818013097a026a019c77505d9009e191802710b22304013c03300921dfc0138b0115fe009e0d480e308f60174057813b0c6a004c003898d013a19fc0268009004e1a240f184dd0ac61ef4168880b06520c0c125404d800e19fc4c680130c6a0b9451482a50fee1c4449a832d164607aa024cb03000e1dfc23e8071035200cc31a84210026263404e867f0b9e013443b888100a221e436b82db060e0a043fb8a0513ae254436d896308c6044c08688550c7a208c02483550a861e64393820e80a3004c41c83290eea015c58a80090a2616bc4e8404d80661dfc4c6863511aa01c404e85cf000e19fc009832708420b94152892d1452281444d88190fee1ffc23186db12c61d04453804d04f226840b1825709da1824307860d00ea0c0c05083ed00ce019402880eb036208443b740a188fa034406b876f03da009c2ff80fb089614140458211036101d64c680070cfe0b9451487f712c61b6c12b87fd1172281423185cf12a201d4377810f0226150c1208a8d0291)))) (q (q (ReplayFast.packedGroup 6 0xc9c17788790d0a1f2447b87f70ffa1ffc40080b714161bcc3a087a501fe115402a80df0682294c1b3836d0ae20e4c3ae86090a060f8c38b8709139e062c2eb863e804b0b44009888708ce013c4e982f91072043c0108879110213f434287090b2e2362002c00d0016013c3bf89d3054a192c009800509060a6c03b400580d21c2407d804f13a600942eb88890026221c257846706f20174025878f0f461f4c02a8005152a214c3fe86f308aa1f5c00fc341016e03fc06f8a5306ce00f42b8839304da03da002c0fb009e274c009888708ce012c3c7805d004a01a402d800501a601d40648071088a00d40208623079e007a02dc05d00d21c244e980250bae2224257805b0de61ff434d82311515016e23384550fae0d0405b80ff01be05cc529815702a60d9c1e6809900f9012e02e80690e1200942eb84af12762b3c34d80b7151603fc18b8173059100363258013054a221c25784670efe07d40058439028e019400682d1009600a60148027804e1c22014c0fb0a0613f432d81170051012e02789d303ea20e40108879006213f434285c100961c22006c1f5087201940a38013110e013c4e980fb00d21c2446187e70fde1fb449d87a50e820034012c08706520094102404f8a3603e2007c5d7044d00362338893110212bc3e48879062e07c438485d70b2e0fbc31d81d70a2d002e01b8b0300260034091800b0872003c2e084350efe192c0fa81470cfe00a4384804b022a24b2025c013110e01942cb87ca8053019c04d82c4801f003400580130efe00a421a864b01f6003c056892d054a229444b87c90372200c3fe88af12a61bcc208810100b6013c065804b14b9013e07580cf0dd2013c045405b8ede07b4054404f823202d2007c43501f6192c005877f00520034009800f125a0a9405582e3114a12bc493809f0ffa165c379804f01960efc025c977037e0d04025404f864e1602007c64b0cfe10d407d800b0efe00a40068013110e21f440a888108ce12bc02784e105ce292446c87f710061ff42cb89630de61c242aa84110202016c03c80b701b602c447b8977149a003c337866b06820d241a1804b037e0b3c10382230b622a4449481e30de101e620889d3066203ec080807900ae1ba44e880eb0ecd01e620880fb02020b9c52487f712c600a403c808b01da023405386090c9e2b341e884e702fe049408d80a8814f03ec2b88ad50f0a0cfa046c2c5081e187c32e405b886a0404233867f11b212bc40a887d06061dd424d8ad100ae182414c89d1040a19743b381bf080603ac16286e90b6216fc05b820711ee25dc337866b06920d0c0da8928809f03ec0cd82ef065204043ba805713a21d9c07580cf0dd100fe17784af08ce19fc07983270fce1fbc49d87a5109e123c2eb85cd0e121c5c33f815f033603cc193832906061dd424d808d0c12062c563400d8016004c01f800d0e9a1e4413f877f009e02cc13f82d50e5a22fa027c839086a043c008403f80b20254162400d8efe002c0068029086a00c600980fb010e043406681fd005a0e94112402988f20dc4014400d801620e400684350023004c043811f0219003641c800d01b2021c08680c9048600c419e821b0021002e00983a3075a1dfc02785c101ae180c0918489075a004c01f84350c96104407389d3014e03ac0058a8b015a27d415280ab125a09e43fb87fd114a206444d88970db61bcc02d83010196248c19482b7038e0c0c1a181a70ddd016e06781210169002e009800b09c2016a06bc04f0efe01242888013086a03ec043814103fa081427081ef00ae274c0b6404f8efe004c06b804f02471d343c8827f05c602ce0b289e4809f0eb41d18013007e013c21a864b01f602b415280ab125a229444b81b9095e22bc208810101ce274c1b080eb009606fc55f80b7019602cc05a40ad910e21dc43e881510f2220425780ac809f0eb401f83a3002610d432580fb00b6138424c82ef024604fc59c804f06c1016e33f80fb075a039c00781290016016c24e82e714920b3c27386f70fed048e1d6813f0095039e07d810106a202a206bc77f074610d4066c10f0026048a01fc47901ce28d41b880d7137e099c07683e1007e0334045412381f604340808360805f048c0a6819f031e1dd401740a18142047e016824881f307bc07c401580b2025400a411d810a1b540b7403b80761c2208dc1ed0679045e2848620822b165c28880ab1186049c3f384b712762abc0a1411386020aec18840b38172017c059812101fe1fcc0fc8a9080170bbc0054009801209ea003c81b000d044619b8006815b00240564087810e001a087c117000d043630d80068217170c003410787ee001a080c99b000d03ee2cf800681f3257c003401d80120072078cae3000d039e2ce800681b3256c00340d7941e001a068ca0d000d03361f380068193095400340c580120e72061c731000d02fe272800681732bec00340a98f82001a052c0090e0d02861cf8006813b151c003409b8bca001a04ac5eb000d02260ea800680eb077400340738b4e001a038c35d000d019e2f8800680b317ec003405186be001a025c55f000d012617d8006807716a400340378ce6001a018c357000d00ae2d58006804f175c2cb8a6e8043001c2cf8087047e081200fc5610c05006e2eb82e713e9006643c8017862e0682009c677000d) (q (ReplayFast.packedGroup 6 0x19fc2eb87ca80530014015860f0b060084233855b0fca24d44ac87ed0e821fbc3d287e71276258c31a85110efe00bc0148140805f0014307878b0b06119c0058327102a224c440867f095e23d424d85c507de057c3aa8641139e1cbc128826f012609da015c77f004200c4017864b000a002c01580338b1224b2018c021084210d4016c00500161c2401d8087017e01240fe802d085500be0028467001621f440a8893110212bc2c48595013e049c3f385c1127600bc3e482e710f210d43f28963007600fa017c005112612bc00588810b12119c04f82d10842007c21a402b88ce12bc171809e803f002c00f4029837a192a013c013110d0096002860f0f160fbc53c864116da17642e3827301ea28e200fc0870e1200ec01240198bae0b8c4b84015800a002c17c8049017e021c1248051048601bc021806103fd002e01b877f003206a400a8013090210d4015805d01c6040400540198c96004c21a8015096e007c3bf802b021e0b9c00c8877114e229405580cb148e14b4334807f0521006600a877f021e0b9c02e802b096e007c00c82a50e99007e325877f086a005425b802b00ba043c173801f0033009c384801908ce0082013c00500d213f418082391721007e002810f05ce017401584b708f2249c3fe88010de61e9401084670202274448c80eb015e04140c080b70a42059c4bb4019800a160c53840158c961dfc00c801500c600643bf82a9002b12040d1801510b600ac02e80af01722aaa00ac4810346005421a805304d200ac05789d1123100560028027003e1c2428f825f000a068c17784350056017400a8b90804f043c4e4401f89020c9c00985f9080a1b5426286bd10e900663bf80210032192c00284af08ce10d400f87090b06175c537812705c602f200fc4350336007c168800500e6017409b820513a204040b28029054a02e401388a6805322243b3802788f202ba00fc19b003e10d200cc0190efd00860098988803f0014039805d02ba0ca200cc10f0869003600f82ef05b9001601b8004801702bc06d4005886a0064006800b0c96004c002877f15fe0a940d48591042a22940108709019612f457587fd0de625845a18b2b114e051c44f4019803210d2012c04901410066325800d119e263c006800b05ca03ec009800500321dfc15281a9125a229423484bd0946027c00f85970e11007e36a811105ba1b840808130803319fc006800b05ca004c00280190e121dfc152810f028e120445285d7114e007c25e841508b228c200fc013016e02ec0604019800a1b5408580230bf21dfa006c4350032002c0098887112612f443b8005009e007c440800d08d21c242cb8b2b027a1f9c43c893b15d6220c5c085b2803f006444988770016220c0098887097a001419382150e121dfc087801f0e6a2baa00cc4350016224c00988cf10f6221c25e8877000a03ec00c82e7124e1fdc3fe89630de625841558831003e220459587090daa042416e401f90f606a40fa8013110e0de40718b4500c9006607d88cf10f6001404380190efe0814068805703de022c1fd83730ae2007c1f083a5012a033200fc6d5009211d40184019821e1dfa005c00b0869003602f800c802f1b54019811d05d9002e0058b02801b140c1d9820280170014005800d0026164400b82150e121dfc0a0800f074e192a007c887112600640dc888080172c0c006800500161dfc007864b004a004c00f80110e11007e193802700da00940d180fb0daa0b7419881110202007c1b982b3064a02140be817500fa14dc0aa80cf01fa081415280b8804f004c4c34025834603ec018808705f2050419483af01a207bc2b8832507f60dca007c1a301f6004c44388771126220443c867f001e2a2c0dc87090daa0b741988111003e0dcc44482b3082a0c9401287f7124e0a9c24f861f0fba0b12012c30705021b6c4b18949057a095c14285e3041a13ec05287c6803f1044192817d029d003e0d189430062021c194810701a2099419284c501c2033c073400b800a003400982ef00161dfc16e8709001e0044325401586260ca2008c67f05c6175c34a87fd12c2261c595892c801f0bbc16e87090016068c009888710ee224c44084690bae165c59581270fda127c25384b90e8213a400783730022033c069876703da03c2008c2ef02ae05cc3748390801f004c443888116561f9c49d87e512c619fc40a887d01f610e423b800f061e1abc24d810109ce18243c48ad50ecd003e3dc8293061a126a005c2ef03460c9c009801100b202540058107002a020c3a5400d960600143bf81a301f6120402e80af00a624640448b3e80170bbc262802e800b2c0c01b84350026002c07d804f000a22944588877015612bc3bf89d309460b8c00688a7001e227c1b98026801f105402789d309460c9c03684af01f601740c38709001e175c3fb87fd0516282c379892308aa1f5c1a080b701fe037c0b98a5302aa0d9c04c839307861032006c87700262294027877f13a6128c17181470052227a002c0fb0026002c3258ad90efe0a944438467095e0034444800505a2009400f83731102009e2b88503004d007e0128013110e12bc233804f13a603ec1bc805d006a04e43848aeb0bae1fdc3fe87ff1002282c37987410f4a11543eb805510a6007a01ac05d06f20b440098887082a12bc02789d301f6) (ReplayFast.packedGroup 5 0x2c2ad8b130d0e1f943f887e70fde0c0c27984f7126a254c49d87630652256416882f9107229f44ec82790ed61d4c37d870b003a0a9444f836914260e1400080e4802b0014079800b06ea002444980350cfe2c4a009c03701e61c24009801510de00140058709002a218c1b4846310c2162c0d484390cfe128c432847d0cfa005c3f287e710ba282c49a893b05aa291420d80c4802b001402486d50076030c00a8087087e044420581fd00f610aa009c00500160dd400480050e12002c44088590b121c6c013400d803e0084006877f13ca004c23b8019004b00dc3254019800a06a42c1860f064e1a4433f85d705c6006453980250e9e025c3fb806d04da0a944b188a51032126c40884cf060605a40898328802706a4040801303520eaa012c0050c1e19fc2eb82e3003227d41f187f70a6a258c40e400d8042007c018877f0e1210d4001803b001a004c0b5800b004a24bc2348986804b001436a80250b1219f401688b70fc900b633e87e712761f944b1867f05c62b0c4fa8a890772170432d860903b61ab424581690b69009e36a80bf01860d041f18387008e0272010c01f00162204010802d004e21dc01b80050c1e1624449802f0cfe006c2eb82e70fee25c449a896306fa1f8414b856c805f20540178892804f001400f80210016220401b88930cfe1dfc0d48035004e2c4a01ac87706060c1c45a8328805b0014010800b1102162440a8037112600b4013802f800a175c33f824716261a1c093826d04e605a424586eb163100b601b88930cfe002c440802d004f11a4013402d800a2164307800b1102162440a832716261a1c2ad81690fda1d0443b8307061a21e427685c1005d008642c87090076008400280031126002c0098b7501de00343f287e710ee21e44b1893b0bc600ae30482a680432164009802c802b1b5401d814105f2005200fc037003e0084015877f086a002c012846b009a00d40cd80290c960a943df817b112d00d6002846b11861fbc3b183350f4a1f9c49d87e5126a0fbc2c1864b05ca12dc2598a7d1506236442985210a2e1d5433281830f3225ac209824f0f2500be17c8087049201bc01c402b803e0084449877f086a002c44088c30fde1e943f3893b07de11ac01587bf1676023a015c029096e1dec290887903020c5c41c832880530014043819b05f20ca4074805700de07ec0218132803f1c24010877f086a001427e800b0076007c035850f13a5007e00284fd001600ec198806b0a0e037200ac015003d0096005892c804300dc00280210016119c015860f0b06156c3f287ed126a258c3a08959005200bc41588f3004a22c2017c0050b06))) (q (ReplayFast.packedGroup 3 0xe2c880e90816001c330802305410006191801f001a1dfc00080030016002400884631259004600285830352002c2ad87e500221b4c496836914860c0c1984011800a24d430788f311620da45098a43053a15b2004c0371125000600f800d0efe000c00081a90016002400c847d00210026002867f01e6002c1ba8881001202443df855b060621e43f3832905de24ec00d40038e12000c32587090026271c005803b002a005c002800b006619f200ac6e106061f943f38963127600ac24d4013800a000c449867f0dc20c0c0484001835200dc00980150102002c000801788c624ba000c005094619fc2c1860f01e6) (q (ReplayFast.packedGroup 2 0xa9400688a4800710d40d4859100761c240018330800f001c21a86910b2209a4004800f01460c5c02280e8801f002c00780d507d9002600288770352164400583750052021c23a833110f203a400480ef001b040c1e24009850206a42c887e50fce1cf449d80c7124a11f44434007912210d40d4803b0dc2) (ReplayFast.packedGroup 1 0x4678991004a007c3bf8001000e000c21a800500160dd400480a3062e03a400683a6801300140d4859100160dd4251833101d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463107 : (runProg 6 (evenMask 217) (s2463107,get4 s2463107 0) p2463107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h59 h60 h64 h88 h90 h91 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463107 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1020 u92 92),Z2052,Z2801⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4022 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),Z2267,(R u57 Z3110 57)⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,(R Z1551 u90 90),Z2412,Z3384⟩,⟨Z758,Z1829,Z2650,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1070 u69 69),Z2117,Z2834⟩,⟨⟨(R u71 Z367 71),(R Z4039 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1396 28),Z2330,Z3204⟩,⟨Z632,(R Z1600 u91 91),(R Z2461 u64 64),Z3500⟩,⟨Z799,(R u101 Z1890 101),Z2679,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u88 88),(R Z2194 u59 59),(R Z2884 u64 64)⟩,⟨⟨Z452,Z4059,Z452,Z452⟩,Z1472,Z2356,(R (R Z3263 u123 123) u125 125)⟩,⟨Z677,Z1712,(R u57 Z2493 57),Z3589⟩,⟨Z871,(R u101 Z1934 101),Z2753,Z3791⟩⟩,⟨⟨⟨Z189,Z3985,Z189,Z189⟩,(R u71 Z1169 71),Z2230,(R Z2910 u88 88)⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,Z1517,Z2378,Z3321⟩,⟨(R u7 Z714 7),Z1760,Z2594,Z3653⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z2000 71) 101),Z2773,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,Z2056,Z2806⟩,⟨⟨(R u71 Z330 71),(R Z4026 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1291 28),Z2276,(R u57 Z3117 57)⟩,⟨⟨(R Z598 u92 92),Z4154,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1568,Z2420,Z3390⟩,⟨Z776,Z1849,(R u60 Z2655 60),Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1083,(R Z2140 u58 58),Z2841⟩,⟨⟨(R u1 Z389 1),(R Z4043 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 (R u28 Z1403 28) 60),Z2336,Z3231⟩,⟨Z644,(R (R Z1653 u88 88) u92 92),Z2472,Z3524⟩,⟨Z803,(R u101 Z1898 101),Z2686,Z3767⟩⟩,⟨⟨⟨Z154,Z3958,Z154,Z154⟩,(R Z1128 u88 88),(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R (R Z1496 u89 89) u125 125),Z2362,Z3298⟩,⟨Z691,Z1727,Z2541,Z3610⟩,⟨Z882,(R u101 Z1938 101),Z2758,Z3821⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,(R u71 Z1175 71),(R u60 Z2237 60),(R u57 Z2925 57)⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,Z1521,Z2383,Z3327⟩,⟨(R u7 Z725 7),Z1773,(R Z2616 u59 59),Z3663⟩,⟨Z940,Z2024,Z2783,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,Z2060,Z2813⟩,⟨⟨(R u7 Z341 7),(R Z4030 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3158⟩,⟨Z606,Z1574,Z2435,Z3445⟩,⟨Z788,Z1866,Z2660,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3942 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1095,(R u122 Z2155 122),Z2856⟩,⟨⟨(R u65 Z418 65),(R Z4048 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u60 (R u28 Z1410 28) 60),Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨Z652,(R (R Z1657 u88 88) u92 92),Z2477,Z3551⟩,⟨(R u1 Z817 1),Z1905,Z2700,Z3778⟩⟩,⟨⟨⟨Z181,Z3965,Z181,Z181⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z2896⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,Z1500,Z2369,Z3305⟩,⟨Z698,Z1734,(R Z2562 u58 58),Z3633⟩,⟨Z887,Z1957,Z2765,Z3826⟩⟩,⟨⟨⟨Z288,Z3998,Z288,Z288⟩,Z1195,Z2251,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z545 u91 91),Z4110,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1530,Z2392,Z3336⟩,⟨(R u71 Z740 71),Z1799,(R (R Z2641 u113 113) u123 123),Z3670⟩,⟨(R Z964 u91 91),Z2029,Z2791,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3905 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,(R u57 Z2074 57),Z2829⟩,⟨⟨(R u71 Z361 71),(R Z4035 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1347 28),(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨Z626,Z1588,Z2457,Z3481⟩,⟨Z795,Z1870,(R u60 Z2667 60),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1112,Z2170,Z2865⟩,⟨⟨Z444,Z4052,Z444,Z444⟩,(R u28 Z1415 28),Z2346,(R (R Z3259 u123 123) u125 125)⟩,⟨Z663,(R u37 (R u1 Z1677 1) 37),Z2485,Z3569⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z2722,Z3784⟩⟩,⟨⟨⟨Z185,(R Z3981 u90 90),Z185,Z185⟩,(R u7 Z1146 7),(R u60 Z2226 60),Z2906⟩,⟨⟨(R Z489 u90 90),Z4079,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1509,Z2373,(R Z3315 u124 124)⟩,⟨Z702,Z1752,(R Z2567 u58 58),Z3645⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),Z2769,Z3830⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4018 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1239 57),Z2258,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R u28 Z558 28),Z4129,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1540,Z2404,Z3352⟩,⟨(R u71 Z748 71),Z1818,(R (R Z2646 u113 113) u123 123),Z3691⟩,⟨Z999,Z2034,Z2795,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1021 u88 88) u92 92),Z2053,Z2803⟩,⟨⟨(R u71 Z319 71),(R Z4023 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),(R Z2270 u124 124),(R u57 Z3111 57)⟩,⟨⟨(R Z595 u92 92),Z4148,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1553,Z2414,Z3385⟩,⟨Z762,Z1839,(R u60 Z2652 60),Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),Z2126,Z2836⟩,⟨⟨(R u71 Z369 71),(R Z4040 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1397 28),Z2332,(R Z3208 u125 125)⟩,⟨Z635,(R Z1604 u91 91),Z2462,Z3501⟩,⟨Z800,(R u101 Z1891 101),Z2680,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u88 88),(R Z2195 u59 59),(R Z2885 u64 64)⟩,⟨⟨Z453,Z4061,Z453,Z453⟩,Z1473,Z2358,Z3292⟩,⟨Z680,Z1723,(R u57 Z2497 57),Z3591⟩,⟨Z873,(R u101 Z1935 101),Z2754,Z3805⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,(R u71 Z1171 71),(R u60 Z2231 60),(R Z2911 u88 88)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,Z1518,Z2380,Z3322⟩,⟨(R u7 Z720 7),Z1761,Z2597,Z3656⟩,⟨Z917,Z2011,Z2776,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z2057,Z2807⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4027 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1299 28),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1569,Z2421,Z3425⟩,⟨Z779,Z1851,(R u60 Z2656 60),Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1087,(R Z2141 u58 58),Z2843⟩,⟨⟨(R u1 Z392 1),(R Z4044 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u60 (R u28 Z1404 28) 60),Z2339,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z646 u69 69),(R (R Z1654 u88 88) u92 92),Z2473,Z3534⟩,⟨Z804,(R u101 Z1899 101),Z2689,Z3769⟩⟩,⟨⟨⟨Z162,(R Z3962 u90 90),Z162,Z162⟩,Z1129,(R (R Z2219 u105 105) u123 123),Z2890⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,(R Z1497 u125 125),Z2365,Z3299⟩,⟨Z693,Z1728,Z2544,Z3613⟩,⟨Z883,(R u101 Z1939 101),Z2760,Z3823⟩⟩,⟨⟨⟨Z284,Z3993,Z284,Z284⟩,(R Z1177 u88 88),(R u60 Z2240 60),(R u57 Z2926 57)⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,Z1524,Z2385,Z3328⟩,⟨(R u71 Z733 71),Z1787,(R Z2618 u59 59),Z3665⟩,⟨Z944,Z2025,Z2786,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,Z2061,Z2815⟩,⟨⟨(R u7 Z342 7),(R Z4032 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z1343 28),(R u37 Z2294 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z609,Z1581,Z2436,Z3458⟩,⟨Z790,Z1867,(R u60 Z2661 60),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3943 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1100,Z2161,Z2858⟩,⟨⟨(R u65 Z424 65),(R Z4049 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u60 (R u28 Z1412 28) 60),Z2343,Z3246⟩,⟨Z653,(R (R Z1658 u88 88) u92 92),Z2482,Z3564⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),(R u37 Z2703 37),Z3780⟩⟩,⟨⟨⟨Z182,Z3970,Z182,Z182⟩,(R u7 Z1139 7),Z2223,Z2897⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,Z1505,Z2370,Z3306⟩,⟨Z699,Z1735,(R Z2563 u58 58),Z3635⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),Z2766,Z3827⟩⟩,⟨⟨⟨Z290,(R Z3999 u90 90),Z290,Z290⟩,Z1198,Z2253,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,Z1534,Z2394,Z3337⟩,⟨(R u71 Z742 71),Z1813,(R (R Z2642 u113 113) u123 123),Z3674⟩,⟨(R Z969 u91 91),Z2030,Z2792,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3906 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,(R u57 Z2076 57),Z2830⟩,⟨⟨(R u71 Z362 71),(R Z4036 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1349 28),(R u101 Z2317 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z628,Z1589,(R Z2458 u64 64),Z3486⟩,⟨Z796,(R u37 Z1875 37),Z2674,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1120,Z2172,(R Z2880 u64 64)⟩,⟨⟨Z446,Z4055,Z446,Z446⟩,Z1447,Z2347,(R (R Z3260 u123 123) u125 125)⟩,⟨Z664,(R u37 (R u1 Z1678 1) 37),Z2486,Z3570⟩,⟨(R u65 Z849 65),Z1931,(R u101 Z2729 101),Z3786⟩⟩,⟨⟨⟨Z186,(R Z3982 u91 91),Z186,Z186⟩,(R u7 Z1148 7),Z2227,(R Z2907 u88 88)⟩,⟨⟨(R Z491 u90 90),Z4080,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1510,Z2375,Z3317⟩,⟨Z704,Z1753,(R u122 Z2581 122),Z3649⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),Z2770,Z3833⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4019 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1242 57),Z2260,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,Z1541,Z2408,Z3353⟩,⟨(R u71 Z749 71),Z1819,Z2647,Z3696⟩,⟨(R (R Z1017 u88 88) u92 92),Z2035,Z2798,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1022 u88 88) u92 92),Z2054,Z2804⟩,⟨⟨(R u71 Z320 71),(R Z4024 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),(R Z2272 u124 124),(R u57 Z3112 57)⟩,⟨⟨(R Z596 u92 92),Z4149,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1560,Z2415,Z3386⟩,⟨Z765,Z1842,Z2653,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1075 u69 69),Z2135,Z2837⟩,⟨⟨(R Z386 u88 88),(R Z4041 u91 91),(R Z386 u88 88),(R Z386 u88 88)⟩,(R u60 (R u28 Z1398 28) 60),Z2333,Z3211⟩,⟨Z637,(R Z1605 u91 91),Z2463,Z3505⟩,⟨Z801,(R u101 Z1892 101),Z2683,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1125 u88 88),Z2203,Z2886⟩,⟨⟨Z456,Z4066,Z456,Z456⟩,Z1487,Z2359,Z3293⟩,⟨Z687,Z1724,(R u57 Z2499 57),Z3593⟩,⟨Z877,(R u101 Z1936 101),Z2755,Z3816⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,(R u71 Z1172 71),Z2234,(R u57 Z2923 57)⟩,⟨⟨Z514,Z4091,Z514,Z514⟩,Z1519,Z2381,Z3324⟩,⟨(R u7 Z722 7),Z1763,Z2601,Z3658⟩,⟨Z932,Z2022,Z2780,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2058,Z2808⟩,⟨⟨Z334,(R Z4028 u90 90),Z334,Z334⟩,(R u28 Z1302 28),(R u37 Z2281 37),(R u57 Z3123 57)⟩,⟨Z602,Z1571,Z2432,Z3430⟩,⟨Z785,Z1861,(R u60 Z2658 60),Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1091,(R Z2142 u58 58),Z2845⟩,⟨⟨(R u1 Z405 1),(R Z4045 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u60 (R u28 Z1407 28) 60),Z2340,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z647 u69 69),(R Z1655 u92 92),Z2475,Z3545⟩,⟨Z811,(R u101 Z1901 101),Z2692,Z3775⟩⟩,⟨⟨⟨Z178,(R Z3963 u91 91),Z178,Z178⟩,(R u7 Z1132 7),(R (R Z2220 u105 105) u123 123),Z2891⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,(R (R Z1498 u89 89) u125 125),Z2366,Z3300⟩,⟨Z696,Z1729,Z2548,Z3620⟩,⟨Z884,(R u101 Z1940 101),Z2762,Z3824⟩⟩,⟨⟨⟨Z285,Z3994,Z285,Z285⟩,Z1186,(R u60 Z2242 60),(R u57 Z2927 57)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,Z1528,Z2388,Z3331⟩,⟨(R u71 Z736 71),Z1788,(R Z2619 u59 59),Z3666⟩,⟨Z947,Z2026,Z2788,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3903 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1053,(R u57 Z2067 57),Z2817⟩,⟨⟨(R u7 Z343 7),(R Z4033 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1344 28),Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z620 u5 5),Z1582,Z2440,Z3469⟩,⟨Z791,Z1868,(R u60 Z2662 60),Z3722⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,Z1101,(R u122 Z2162 122),Z2859⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4050,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u60 (R u28 Z1413 28) 60),Z2344,Z3257⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),Z2483,Z3566⟩,⟨Z833,(R u37 Z1907 37),(R u37 Z2712 37),Z3782⟩⟩,⟨⟨⟨Z183,Z3976,Z183,Z183⟩,(R u7 Z1141 7),Z2224,Z2899⟩,⟨⟨Z479,Z4075,Z479,Z479⟩,Z1507,Z2371,Z3310⟩,⟨Z700,Z1737,(R Z2565 u58 58),Z3642⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),Z2767,Z3828⟩⟩,⟨⟨⟨Z291,(R Z4000 u91 91),Z291,Z291⟩,Z1201,Z2254,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u28 Z549 28),Z4115,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1535,Z2398,Z3339⟩,⟨(R u71 Z745 71),Z1814,(R Z2643 u113 113),Z3675⟩,⟨Z970,Z2031,Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,(R u57 Z2080 57),Z2832⟩,⟨⟨(R u71 Z364 71),(R Z4037 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1358,(R (R Z2325 u105 105) u125 125),(R u122 Z3202 122)⟩,⟨Z629,Z1594,(R Z2459 u64 64),Z3488⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2676,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,(R Z2191 u59 59),(R Z2881 u64 64)⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,Z1469,Z2348,(R Z3261 u125 125)⟩,⟨Z670,(R u101 (R u65 Z1692 65) 101),Z2487,Z3572⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1932 101),(R u101 Z2742 101),Z3787⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,(R u7 Z1149 7),Z2228,(R Z2908 u88 88)⟩,⟨⟨(R Z492 u90 90),Z4084,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1512,Z2376,Z3318⟩,⟨(R u7 Z710 7),Z1754,(R u122 Z2585 122),Z3651⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),Z2771,Z3835⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4020 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1244 57),Z2262,(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z587,Z4136,Z587,Z587⟩,Z1542,Z2409,Z3359⟩,⟨(R u71 Z751 71),Z1823,Z2648,Z3699⟩,⟨(R (R Z1018 u88 88) u92 92),Z2049,Z2799,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2055,Z2805⟩,⟨⟨(R u71 Z321 71),(R Z4025 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨⟨(R Z597 u92 92),Z4152,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1566,Z2418,Z3388⟩,⟨Z773,Z1844,Z2654,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R Z2138 u58 58),Z2839⟩,⟨⟨Z387,(R Z4042 u91 91),Z387,Z387⟩,(R u60 (R u28 Z1401 28) 60),Z2335,Z3226⟩,⟨Z638,Z1606,Z2466,Z3519⟩,⟨Z802,(R u101 Z1895 101),Z2685,Z3763⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R Z1126 u88 88),Z2214,Z2887⟩,⟨⟨Z457,Z4067,Z457,Z457⟩,(R (R Z1495 u89 89) u125 125),Z2361,Z3294⟩,⟨Z688,Z1726,Z2511,Z3604⟩,⟨Z881,(R u101 Z1937 101),Z2757,Z3820⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,(R u71 Z1174 71),(R u60 Z2235 60),(R u57 Z2924 57)⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,Z1520,Z2382,Z3325⟩,⟨(R u7 Z723 7),Z1765,(R Z2615 u59 59),Z3661⟩,⟨Z935,Z2023,Z2781,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),Z2059,Z2811⟩,⟨⟨(R u7 Z340 7),(R Z4029 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1305,(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨Z605,Z1572,Z2434,Z3443⟩,⟨Z787,Z1865,Z2659,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1094,(R Z2143 u58 58),Z2850⟩,⟨⟨(R u65 Z415 65),(R Z4046 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 (R u28 Z1409 28) 60),Z2341,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z651 u69 69),(R Z1656 u88 88),Z2476,Z3546⟩,⟨(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),(R Z2694 u124 124),Z3776⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u7 Z1135 7),(R Z2221 u123 123),Z2893⟩,⟨⟨Z467,Z4072,Z467,Z467⟩,(R (R Z1499 u89 89) u125 125),Z2368,Z3304⟩,⟨Z697,Z1732,Z2557,Z3632⟩,⟨Z885,(R u101 Z1941 101),Z2764,Z3825⟩⟩,⟨⟨⟨Z287,Z3997,Z287,Z287⟩,Z1189,Z2250,(R u57 Z2928 57)⟩,⟨⟨(R Z540 u91 91),Z4109,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1529,Z2389,Z3333⟩,⟨(R u71 Z739 71),Z1791,Z2639,Z3668⟩,⟨Z950,Z2028,Z2790,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3904 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R u57 Z2070 57),Z2824⟩,⟨⟨(R u7 Z344 7),(R Z4034 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1346 28),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z621 u5 5),Z1583,(R Z2456 u64 64),Z3475⟩,⟨Z794,Z1869,(R u60 Z2664 60),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1102,(R Z2165 u105 105),Z2862⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R u60 (R u28 Z1414 28) 60),Z2345,(R (R Z3258 u123 123) u125 125)⟩,⟨Z657,(R u37 (R u1 Z1672 1) 37),Z2484,Z3568⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u37 Z2716 37),Z3783⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R u7 Z1145 7),Z2225,Z2902⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,Z1508,Z2372,(R Z3311 u124 124)⟩,⟨Z701,Z1750,(R Z2566 u58 58),Z3644⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),Z2768,Z3829⟩⟩,⟨⟨⟨Z293,(R (R Z4017 u90 90) u91 91),Z293,Z293⟩,Z1203,Z2256,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u28 Z552 28),Z4118,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1536,Z2401,Z3341⟩,⟨(R u71 Z746 71),Z1817,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z973,Z2033,Z2794,Z3873⟩⟩⟩,⟨⟨⟨⟨Z61,Z3910,Z61,Z61⟩,Z1064,Z2086,Z2833⟩,⟨⟨(R u71 Z365 71),(R Z4038 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1367 u59 59),Z2329,(R u122 Z3203 122)⟩,⟨Z631,Z1595,(R Z2460 u64 64),Z3495⟩,⟨Z798,(R u101 Z1889 101),Z2677,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1122,(R Z2193 u59 59),(R Z2883 u64 64)⟩,⟨⟨Z450,Z4057,Z450,Z450⟩,Z1470,Z2349,(R Z3262 u123 123)⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3586⟩,⟨Z864,(R u101 Z1933 101),(R (R Z2748 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,(R u71 Z1167 71),(R u60 Z2229 60),(R Z2909 u88 88)⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,Z1513,Z2377,Z3319⟩,⟨(R u7 Z713 7),Z1758,(R Z2590 u113 113),Z3652⟩,⟨Z909,(R u101 (R u71 Z1999 71) 101),Z2772,Z3837⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4021 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2264,(R u57 Z3106 57)⟩,⟨⟨(R Z593 u92 92),Z4140,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1546,Z2411,Z3382⟩,⟨Z754,Z1824,(R u60 Z2649 60),Z3706⟩,⟨(R Z1019 u88 88),Z2051,Z2800,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463107 ok2463107)
