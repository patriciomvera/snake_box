import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 3020201989) (lf 105015911309471) (lf 1908841)) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 119310502125765) (lf 62129722695729)) (node (node (lf 963870386419851410) (lf 1835104) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030833321) (lf 1531272257321074708) (lf 208914457788476)) (node (lf 4228112407) (lf 864792845495894168) (lf 123160135155916) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 35738221944865) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709974640019669132) (lf 1925339) (lf 8892402629997261095088)) (node (lf 88520954929289) (lf 3691405347) (lf 999917878962077846) (lf 1153061708313116862)) (node (lf 35736342749209) (lf 4094124061) (lf 140202833862875) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3359083) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663461) (lf 141300197695649) (lf 7315497005)) (node (node (lf 1946361877) (lf 139649252048936) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 13758931085) (lf 8523800663)) (node (lf 87421711769747) (lf 93696104730989123407855638) (lf 14564384969) (lf 3227907)) (node (lf 106113677910173) (lf 106115557073053) (lf 12986944728738332016672) (lf 3522871))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 56630687899719) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 132505178579089) (lf 140753059381432)) (node (lf 103914386137229) (lf 35737953558569) (lf 122060556427418) (lf 3244301)) (node (lf 8265006124671624773776) (lf 69823216705583) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (lf 94569275629730) (lf 140200551833775) (lf 62129453998121)) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (lf 90673421238059478307651596) (lf 119310502125705) (lf 13577312605488510795824)) (node (node (lf 31338296188951) (lf 1884262) (lf 31338296188951) (lf 31338296188951)) (lf 106114751733905) (lf 52232775721031) (lf 14093884496544902529118)) (node (lf 10805829783) (lf 94905178115550791936065562) (lf 1826911) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 11806208975238511067168) (lf 7315742763)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 7315529805) (lf 1007735)) (node (lf 119307280507017) (lf 3825508373) (lf 5973401673) (lf 17249067201)) (node (lf 53328528777241) (lf 4362575917) (lf 140202699612375) (lf 3178801))) (node (node (node (lf 110511187370117) (lf 3408241) (lf 110511187370117) (lf 110511187370117)) (lf 89462576903014139050622984) (lf 9445602264933595545760) (lf 131957302051020)) (node (node (lf 1946329093) (lf 126455380754476) (lf 1946329093) (lf 1946329093)) (lf 16040452263) (lf 1712209) (lf 7986667575)) (node (lf 102815008776339) (lf 105015777091735) (lf 123709622395033) (lf 3293443)) (node (lf 123708011454623) (lf 35738356244535) (lf 141302345490641) (lf 3211583))) (node (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 127008023060679) (lf 140203773485231)) (node (node (lf 10256777031044749778962) (lf 126456722931776) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62125695639569) (lf 132506252353681) (lf 1007675)) (node (lf 8117414157133615939732) (lf 3825541145) (lf 761947) (lf 3244303)) (node (lf 3422855203) (lf 96111964126363120197550110) (lf 108203214755541699262988326) (lf 3375433)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 9371810785588483047582) (lf 15638257865)) (node (node (lf 11879456909) (lf 126454038577176) (lf 11879456909) (lf 11879456909)) (lf 97318390292621) (lf 8560226109437932765320) (lf 141303419363565)) (node (node (lf 84628054252200188107210772) (lf 139653412798566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7084346957107568115856) (lf 103367511432038939215052822) (lf 14093884494345342271550)) (node (lf 12819095707) (lf 104466222637210) (lf 53332690001951) (lf 3211553))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427555) (lf 141300197744829) (lf 16040960235)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 7315628109) (lf 1007715)) (node (lf 7969822190145161576596) (lf 1387139474911428628) (lf 48934106505241) (lf 17248952545)) (node (lf 35736342700049) (lf 4362575917) (lf 1144037465621479582) (lf 3473717))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678565896) (lf 1613893) (lf 62129856929839)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 53331750363153) (lf 2105529)) (node (lf 981886983952621714) (lf 104465954168982) (lf 1794139) (lf 3449251)) (node (lf 106113677893777) (lf 35738356211759) (lf 8302034753247350751392) (lf 3375425))) (node (node (node (lf 385055) (lf 3506557) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 1646665) (lf 1144046262788374702)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 745555) (lf 8255266875)) (node (lf 1302559) (lf 12953526455) (lf 6510321693) (lf 3211543)) (node (lf 11476967587) (lf 106115691405471) (lf 131407277777063) (lf 3490121)))) (node (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (lf 56628003282983) (lf 35738356228145) (lf 16175145129)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 745549) (lf 141303419314353)) (node (lf 88520954929301) (lf 483379) (lf 122609976533143) (lf 140203773386943)) (node (lf 14966841503) (lf 1548349) (lf 12913153249393756520478) (lf 3408169))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 40134926016521) (lf 40134926016521)) (lf 1035923583082487970) (lf 141300197744801) (lf 7584194667)) (node (node (lf 1677893651) (lf 123156577386536) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 15906513101) (lf 811059)) (node (lf 1269787) (lf 34638307581975) (lf 53332287234073) (lf 1157564758318907584)) (node (lf 87045020344130017658339344) (lf 499741) (lf 53332690018385) (lf 3408183))) (node (node (node (lf 900812294115631236) (lf 3424627) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716705222823) (lf 13691846853) (lf 69826438324327)) (node (node (lf 85772108734596) (lf 131953610063926) (lf 85772108734596) (lf 85772108734596)) (lf 62126769446959) (lf 123709085556937) (lf 17248887001)) (node (lf 88521223397517) (lf 1515577) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 123705863905425) (lf 69823350956063) (lf 9445746396616225063072) (lf 3506497))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 99135754527527676485877828) (lf 62129856946281)) (node (node (lf 118209782145171) (lf 1753174) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849705) (lf 6241853461) (lf 208915397443644)) (node (lf 6375612447) (lf 106115288604825) (lf 761885) (lf 3424537)) (node (lf 2751766563) (lf 140200686117047) (lf 130857454854310) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (lf 10773096719422698307588) (lf 140200551866551) (lf 62129454243913)) (node (node (lf 2214731785) (lf 85772107743256) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 119311039013063) (lf 62129722499121)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 1531274456344330260) (lf 2089087)) (node (lf 6375596055) (lf 1531963) (lf 123160135155868) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253730) (lf 11806208975238779568176) (lf 7449976939)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 15705260236) (lf 9445818464107209818288)) (node (lf 101715631349911) (lf 3691405331) (lf 122060220711062) (lf 140203706269886)) (node (lf 53328528793625) (lf 499771) (lf 140202833862871) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (lf 31338833174565) (lf 141300197630113) (lf 13429734148749316948012)) (node (node (lf 1677893637) (lf 105564659515436) (lf 1677893637) (lf 1677893637)) (lf 12819226795) (lf 15906611405) (lf 8523800631)) (node (lf 102815008792731) (lf 93696104703966975552176150) (lf 119311441666201) (lf 3252619)) (node (lf 123705863954589) (lf 103916332482716) (lf 12986944727638820388896) (lf 3359035))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 179226167279687) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 132506252353737) (lf 1040507)) (node (lf 121508719730837) (lf 31339772715033) (lf 1810525) (lf 3326221)) (node (lf 1335331) (lf 69823216705567) (lf 61029808365607) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 92370051022980) (lf 140200551833759) (lf 16175145191)) (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307602444) (lf 128106595147913) (lf 13577312605488242360368)) (node (node (lf 31338296188949) (lf 1966192) (lf 31338296188949) (lf 31338296188949)) (lf 132504104607913) (lf 103367511432038939215151174) (lf 14093884496544902529086)) (node (lf 12819112095) (lf 105015911211163) (lf 53332690034775) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 11806208974138999439392) (lf 7449960491)) (node (node (lf 3422773267) (lf 139648446742556) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 6241755205) (lf 974947)) (node (lf 101715094446217) (lf 4093943829) (lf 5973401625) (lf 141304358904033)) (node (lf 35736342732817) (lf 4362575901) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826477860678582308) (lf 9445602264933595480224) (lf 130307833036972)) (node (node (lf 237589) (lf 102266795671606) (lf 237589) (lf 237589)) (lf 16040583343) (lf 62128917192781) (lf 13798732086115580952630)) (node (lf 120409073868947) (lf 101717107859607) (lf 15101272217) (lf 3326211)) (node (lf 88521223381137) (lf 35738356244527) (lf 123709622460577) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 14362935495) (lf 140203773452463)) (node (node (lf 10256777044239291965458) (lf 131954281152576) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62126769446929) (lf 1080987069898653896) (lf 8523833451)) (node (lf 8117414157133615939724) (lf 35737953443865) (lf 6241869853) (lf 3260687)) (node (lf 6644080675) (lf 96114251522628260181950494) (lf 108203214782563847118569510) (lf 3408201)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 9371806279240076607646) (lf 15638257833)) (node (node (lf 14026940557) (lf 139648178307096) (lf 14026940557) (lf 14026940557)) (lf 103915460059301) (lf 8560262138234951729288) (lf 132507192074449)) (node (lf 84628054252196339615170568) (lf 8855234388183685070992) (lf 122610110881991) (lf 115457101795695841518534718)) (node (lf 14966579355) (lf 855787295844155546) (lf 69825498701855) (lf 3178789))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 106115691389105) (lf 16040943787)) (node (node (lf 84672462880915) (lf 105564391079976) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 7315496973) (lf 1007699)) (node (lf 7969822186296669536392) (lf 1387141673934684180) (lf 6510288969) (lf 17248952513)) (node (lf 53328528744465) (lf 4362575901) (lf 1144036915530088606) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335525) (lf 5167980613) (lf 69826572574823)) (node (node (lf 85772108734610) (lf 123157516910646) (lf 85772108734610) (lf 85772108734610)) (lf 35737416622125) (lf 62128917192721) (lf 1908953)) (node (lf 1286173) (lf 101167352037526) (lf 6376104027) (lf 3482023)) (node (lf 123705863938193) (lf 35738356211743) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 148437157003280) (lf 3539325) (lf 148437157003280) (lf 148437157003280)) (lf 10994736874783114616866) (lf 44535120453701) (lf 1144046262788341934)) (node (node (lf 118208171548823) (lf 1638472) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 679955) (lf 8255135803)) (node (lf 2214846491) (lf 101717107875993) (lf 6510321741) (lf 3277079)) (node (lf 11476983971) (lf 140200686117051) (lf 128108608413863) (lf 3162443)))) (node (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 35738356228129) (lf 132506789159081)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 181426532859980) (lf 132506789224625)) (node (lf 84122774184073) (lf 417827) (lf 122060287959238) (lf 140754603065566)) (node (lf 1318945) (lf 4362575931) (lf 12913288357932669026334) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (lf 1035927981531660455) (lf 106115557171377) (lf 7315742765)) (node (node (lf 1946329107) (lf 1376296) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 14027432077) (lf 679987)) (node (lf 10404224882845128286226) (lf 65425170161703) (lf 123709622509769) (lf 3162371)) (node (lf 87046200935750735069642768) (lf 106115557187757) (lf 53332690018337) (lf 3424567))) (node (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (lf 128104984289447) (lf 13423386756) (lf 69826438291503)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 132505178579145) (lf 17248886969)) (node (lf 121506840682651) (lf 4362543159) (lf 14967087323) (lf 3211529)) (node (lf 123708011454617) (lf 34638576148527) (lf 7181492323) (lf 3522881))) (node (node (node (lf 11678236816) (lf 3441023) (lf 11678236816) (lf 11678236816)) (lf 102815948431523) (lf 99135164195684672269221896) (lf 62129856946257)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 6241689621) (lf 208915397312572)) (node (lf 2080595991) (lf 12953526441) (lf 6241755165) (lf 3473689)) (node (lf 3020202019) (lf 140200686117039) (lf 127558852591782) (lf 3293515))))) (node (node (node (node (node (lf 141839281831940) (lf 3391829) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 140200551866543) (lf 62129454243881)) (node (node (lf 5435957257) (lf 92369177608216) (lf 5435957257) (lf 5435957257)) (lf 90671650296583557193433100) (lf 128107132035271) (lf 13577312605488510992464)) (node (node (lf 31337759301653) (lf 131956428636256) (lf 31337759301653) (lf 31337759301653)) (lf 132504104607917) (lf 1531274456746983444) (lf 69827243663455)) (node (lf 6375858207) (lf 94905178124558541550665770) (lf 121510666272924) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 11806208975238779568160) (lf 7315742819)) (node (node (lf 1543675923) (lf 1277980) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1679437) (lf 9445818464106941382832)) (node (lf 119307817394327) (lf 4094107685) (lf 1777753) (lf 17249067249)) (node (lf 53330676293663) (lf 4094124077) (lf 123710025162911) (lf 3457325))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 22542605918217) (lf 7121298999747529801888) (lf 132507057873069)) (node (node (lf 1677893637) (lf 117659287601196) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 14832738445) (lf 7986798679)) (node (lf 102814874558611) (lf 93696104730989123407757334) (lf 14564384921) (lf 3260675)) (node (lf 106113677910169) (lf 105565801250972) (lf 123710025212121) (lf 3440955))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 179227241021511) (lf 140203907735727)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 123709085524113) (lf 1007723)) (node (lf 6936696433977169445004) (lf 4362543145) (lf 6510321755) (lf 3162383)) (node (lf 2617548835) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3227975)))) (node (node (node (node (lf 10872832132) (lf 3539285) (lf 10872832132) (lf 10872832132)) (lf 94569074278532) (lf 7084410014100092207262) (lf 132506789404873)) (node (node (lf 9731940489) (lf 123155503644696) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 8560262142083443769540) (lf 13577312604388730732592)) (node (node (lf 84626873552489231146975240) (lf 2080894) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030800529) (lf 103367511432038939215151126) (lf 14093884496544902398014)) (node (lf 14966595743) (lf 855787295844155546) (lf 69825498701915) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 106115691421881) (lf 7181459499)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 7315497029) (lf 974931)) (node (lf 6789122479188201341064) (lf 1387141674337452068) (lf 53332287348809) (lf 141304358904001)) (node (lf 53328528777233) (lf 532541) (lf 140202699579551) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826474012186542088) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 172037) (lf 105565330604086) (lf 172037) (lf 172037)) (lf 8781505959783715651750) (lf 62127843418129) (lf 2105577)) (node (lf 981871590655615122) (lf 105015642742935) (lf 14564270233) (lf 3350935)) (node (lf 106113677893785) (lf 35738356244511) (lf 141302345375905) (lf 3309887))) (node (node (node (lf 253969) (lf 3441021) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 15436677319) (lf 1144046262788374758)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 91880723694654925561987088) (lf 1080978823225868432) (lf 8523833435)) (node (lf 8117414155484147122316) (lf 106115288719529) (lf 6510321741) (lf 3293455)) (node (lf 6644129827) (lf 106115691405495) (lf 108203214782563297027211302) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 1581121) (lf 128108608430249)) (node (node (lf 10805715081) (lf 92369446043676) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 8560262142083443769480) (lf 132507192074417)) (node (lf 84628054252200188107210760) (lf 8855301943827497287824) (lf 122610110881943) (lf 141304358887615)) (node (lf 12819095703) (lf 103366643761306) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 3359079) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 141300197744825) (lf 130857723322538)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14027432133) (lf 1007667)) (node (lf 7969822190145161576584) (lf 1387141674337337364) (lf 6510288921) (lf 17248821441)) (node (lf 53330676293657) (lf 4094009373) (lf 1843297) (lf 3522869))) (node (node (node (lf 756688309946753156) (lf 3359091) (lf 756688309946753156) (lf 756688309946753156)) (lf 92919941079177) (lf 4899512325) (lf 62129856897071)) (node (node (lf 83572884127876) (lf 1490998) (lf 83572884127876) (lf 83572884127876)) (lf 35737416622121) (lf 12396644407632368042000) (lf 1908921)) (node (lf 85837127663781805736280084) (lf 855785096552431766) (lf 6241869851) (lf 3514795)) (node (lf 123708011454621) (lf 69823350956087) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 10994736881380318601250) (lf 40136939708425) (lf 1144045712696983726)) (node (node (lf 118209782161559) (lf 131954818023496) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 6107619411) (lf 8255283293)) (node (lf 2214846487) (lf 12416639145) (lf 6510321693) (lf 3375385)) (node (lf 93469629776035) (lf 106115691372719) (lf 131407143297191) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 30239724199971) (lf 35738356162593) (lf 15638012073)) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 1794253) (lf 9445818464107210014928)) (node (lf 101715094462613) (lf 417811) (lf 122060287959190) (lf 140754603065534)) (node (lf 35736342749213) (lf 4362575931) (lf 12913288357382577635358) (lf 3457321))) (node (node (node (lf 9740205143287027277828) (lf 3506535) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1035927981531652258) (lf 106115557171361) (lf 7584194637)) (node (node (lf 172051) (lf 126455112319016) (lf 172051) (lf 172051)) (lf 12819243183) (lf 14832738501) (lf 13651140118577370775602)) (node (lf 10404368998033204142098) (lf 93694038668630720082395158) (lf 15101272279) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 106115557187741) (lf 12986944728738600517712) (lf 3473719))) (node (node (node (lf 9887797112474236461060) (lf 3228023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289417) (lf 13691822212) (lf 132507192090855)) (node (node (lf 30238247673875) (lf 105565599039546) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 132506252353741) (lf 17248755897)) (node (lf 103914386186389) (lf 3825655849) (lf 14832853147) (lf 3178765)) (node (lf 123708011454609) (lf 34638576148511) (lf 6913024035) (lf 3547567))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 99135754527527676485877768) (lf 62129856946225)) (node (node (lf 819742003801809042) (lf 131955757547606) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751766697) (lf 1531274456747098180) (lf 1711434935858593852)) (node (lf 4228112411) (lf 12953526425) (lf 123709890977949) (lf 3490073)) (node (lf 3020234789) (lf 140200686117023) (lf 1071984270166769830) (lf 3342667))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 140200551866527) (lf 57731273269289)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651620) (lf 128107668906183) (lf 13577312605488510992432)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833297) (lf 1761367) (lf 69826438225983)) (node (lf 86441664369572614550798358) (lf 94905178124558541550665754) (lf 123160135041180) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 11806208975238779502624) (lf 8255283307)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 5436448837) (lf 9445818463007429755056)) (node (lf 101715094462601) (lf 4094107669) (lf 6510288983) (lf 17249067233)) (node (lf 35736342732825) (lf 4094124061) (lf 140202833862815) (lf 3522861))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (lf 31339370061861) (lf 9445602264933595545776) (lf 132507057627309)) (node (node (lf 204821) (lf 1409068) (lf 204821) (lf 204821)) (lf 12819226791) (lf 8707854109071898083468) (lf 7986798647)) (node (lf 120409073885339) (lf 105015777091751) (lf 15101272265) (lf 3285391)) (node (lf 123705863954585) (lf 1564735) (lf 123710025179297) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 179227241136199) (lf 140203773485287)) (node (node (lf 10256632915856673923090) (lf 1572928) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446953) (lf 132505178546321) (lf 1007707)) (node (lf 8117288054694580748428) (lf 4362543129) (lf 6510321755) (lf 3211535)) (node (lf 2885984291) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 94569275629700) (lf 9371810785588751483038) (lf 132506789404841)) (node (node (lf 10805715085) (lf 1245208) (lf 10805715085) (lf 10805715085)) (lf 103915728511147) (lf 7969930299079227113608) (lf 132507192107241)) (node (node (lf 84628054144109948558278664) (lf 131956831289446) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607889) (lf 103367511405016791359471638) (lf 14093884496544365527102)) (node (lf 10671579287) (lf 104466222637226) (lf 69825498701911) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 106115691421873) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 5167947789) (lf 974899)) (node (lf 7969714099905612644488) (lf 1387141674337452052) (lf 53332287348761) (lf 141304358772929)) (node (lf 53330676293661) (lf 35738221912093) (lf 1008928926708973726) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 9445602263833815416992) (lf 69826572574827)) (node (node (lf 86321931657363) (lf 109963377180726) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 62128917192777) (lf 2105561)) (node (lf 981886983952629915) (lf 104465954168998) (lf 1008925627905540248) (lf 3416479)) (node (lf 123705863938201) (lf 69823350956091) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 385041) (lf 3473789) (lf 385041) (lf 385041)) (lf 32438747488291) (lf 15436792007) (lf 1080995317913796782)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 712787) (lf 8523833403)) (node (lf 8117414157133615890572) (lf 106115288719513) (lf 794717) (lf 3326223)) (node (lf 11208532131) (lf 106115691405487) (lf 131407277777095) (lf 3457353)))) (node (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (lf 30239724216359) (lf 35738356260921) (lf 16175145161)) (node (node (lf 11879456905) (lf 94568469331996) (lf 11879456905) (lf 11879456905)) (lf 130304812884133) (lf 8560262142083443753096) (lf 141303419363505)) (node (lf 84628054252200188107194376) (lf 450611) (lf 119311441649815) (lf 141304358756543)) (node (lf 14966579351) (lf 104466155389082) (lf 69825364418591) (lf 3375401))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 22541666230281) (lf 22541666230281)) (lf 819750800968704162) (lf 141300197744817) (lf 1941613)) (node (node (lf 1677893651) (lf 117659019165736) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 14832771277) (lf 811091)) (node (lf 7969822190145161560200) (lf 1499191) (lf 5973286937) (lf 141303419248833)) (node (lf 53330676293649) (lf 499757) (lf 53332690051105) (lf 3359031))) (node (node (node (lf 900803498022609028) (lf 3391859) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104447402149) (lf 1459208065542299652) (lf 69826572574767)) (node (node (lf 85771907383428) (lf 126456051843126) (lf 85771907383428) (lf 85771907383428)) (lf 62125695688745) (lf 12396716465226405969936) (lf 1777849)) (node (lf 85837127663781805736230924) (lf 104465886920854) (lf 6376087579) (lf 3547567)) (node (lf 106113677861009) (lf 69823350956079) (lf 9445746397715736690848) (lf 3473729))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 57729796874309) (lf 1974385)) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 6241804309) (lf 208915397443676)) (node (lf 4228128799) (lf 12416639129) (lf 761933) (lf 3408153)) (node (lf 1351717) (lf 106115691372703) (lf 130857454854342) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3244383) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 35738222010417) (lf 1080992019110232232)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486540) (lf 1925325) (lf 9445818464107210014896)) (node (lf 119307280507029) (lf 3959873587) (lf 118761685827734) (lf 140754602934462)) (node (lf 53328528793629) (lf 4094124077) (lf 123710025195735) (lf 3522857))) (node (node (node (lf 9740205152083120300036) (lf 3539303) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1384489) (lf 106115288670369) (lf 7584194605)) (node (node (lf 1946361877) (lf 131952670539816) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 15906480325) (lf 8523800679)) (node (lf 10404369013426501148690) (lf 93696104730989123407855654) (lf 123709622509721) (lf 3195139)) (node (lf 88521357631641) (lf 103916399599773) (lf 12986944728738600517664) (lf 3506487))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6789194545579406164104) (lf 1630279) (lf 140203907735787)) (node (node (lf 47830433718291) (lf 1523770) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 123709085556881) (lf 15638143161)) (node (lf 121506572230797) (lf 3825655833) (lf 14967070875) (lf 3195149)) (node (lf 8264866511433774596240) (lf 69823216705591) (lf 1594332549051342882) (lf 3178821))) (node (node (node (lf 1140957193) (lf 3506559) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 99135754527527676485861384) (lf 62129856716849)) (node (node (lf 963857191877664914) (lf 139652339056726) (lf 963857191877664914) (lf 963857191877664914)) (lf 97318390276241) (lf 1531274456747098132) (lf 1711434935858593852)) (node (lf 6375596059) (lf 12416524441) (lf 123709890863261) (lf 3522841)) (node (lf 2751766533) (lf 105015911309487) (lf 130857387475110) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2076753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c32553c063154d2aa64f5880b154f072c0b74aa590c61cec00247e190be1f82551c22d0bf21c541a74aa1845a099c24485fa953f03740894a9d8a9a18740298496934319842fb48139342204a4d8c36d13612a6e48886c711b52a6647f86c911b52a5e29e851c952b0cbc549c95909fd2a4639c86e0951f1ba4546c5750df52a2e1d688ec8ffb1ff424d4a8992be0432543c535018e2a02542c21106ad2a0e1c086e09503045c4af832e94ff0c641cd832e89a3134423e49ad86a60d4416389ac94fb29cc3aa86fa94f70e8c4dc4a79873a247a53bc54d0c3a014c2494a758bb617744934a738ade13fa538c6170a8e1b82537c6b309fd29b618b8a1694d7038406e892c943f0e7450f4a69862e0cc249ec3a31279299e108835294cb0d9c19a4a638662298635d84fe935328643cec9a90f39297e37f8a5d8eaa13fa52dc6f914b325e43464a57844a260a52ac0e30d920d021c6c1430719294e18182f300f5246648c80728eff14e4523477990c21de23abc7570efd1d9e3b3807294a3257c08b4a4f878e1132526c7d50f76288a525c06b05411d4e3a9879c949308b41a7492f925e09423cdc8610f3524be497879a948f133c2e1495d81f20d4a3fbc7f7093520164ae8804948b03d428f45b78b6e0442516c0b11459290e1e48424948303d41a84a3f878e0d3a51ec5370076045a51dc0f514730dcc1a84a37818e140251ac12104bd28ce30d86a68ff308941a7474789361d1c3fc4a3180d60a8a517c21707b60cfa516c18f02a11df6417877c945724bc3bc4a29873e0c644a74955838e2552513c609099e11f2512c0f506a5288e363821b067d2886171863f143d274637483df0d86274437c494d8782111c22783fd1299287e37483c90df224e421149918d6a1abc4c84a1d8436181c1264a1b889a169c5044a19818e0cd2407c877101d083e1f6839084130824004820e942f0edc19647cb83ae0c241bc844c87d701cc1f5876b108a1f2a50ac18d013601ea131c5f504c5284e2cf851a942303c403d4a0f87aa108a4adc95b0f8528364a18a0090eb21d443b87aa85f30be403d4a0b845a17ea504c30f05f601ea503c4e700f51fce04d82bf00f51cf639e87f30935281618c839b065903961a0833f01ca088410f892c9407219439f461588de18542354a018dc61be24ffc31907460ccc4fec9430df127ee430886c93f318c433882cb058a0e3a48ac6c307aa194c302891493ef064c2af85b093eb13bc2864711818e14dc19786bb0a011c3e38886a90e1d27ce377838493e31abc35a870c9017018c4f548078cca0be435245cd8ade173419986b50d761bec281875590da1d4643088068b9b1ebc3d987510eaa21b440585cc83c306240f049ef8d860f7c1a049ed8d6a1bea4f5c9e100f627a60a184010721278613b89e093cf13c42b4850293cb194c34247f58fea126a4f1c31f07920e1a4f0c3ff071d277e202840700f527762d1871e93b709ec1ca49d988020d424d9c3ef1365275e2c7870c85e30bc403d49d588060d424e9c37f0c3a270a13ac285051618a413a44d989b217624e8c70d139f25cc43349cd87f60ff403d49cb84ce07bc13449c98ade170a4e3c3ed06a12716114807a9387153437049c1875a26fe21587ad93320cd23a7c7ad0e9e25ea4dec22d04c926ee234851e93731ba437d45cd8a061acc37d41e18b9a07824d3c28b134e1be24dbc22506a526d61fc871c93670fc403d49b184520fd41aa49af857a26b60c5807a93570bdc114826693531d4c3d8478b8eae1e2a4d3c86f0f4b213c3d249a585ee01ea4d1c3f3072112d624a8493096a11724d0c7511055267e2778500933b0ee42bc86fe933711a42fd478190ca1e024bec97d1009266648d87d28f4321943d0499791ce26560ed8900932722cc39988be8bc7178c385499192ea108a4c7c709131b25cc413498b832605324c4c3df0e191ede3db88770ee9261e039849b0ece21943fa4985832e1c7a4c1c34f06a6065407f4981927210aa3ecc7d9105b20bc416497f8b7e21a6434897d90d620a24bdc7d3085525e649b884892ef25cc42349758e16258e4b188749073218441c47c18eae1f024b9c87710e925c641c886110f525be0c780b101f925b62c785be92d7069c215496990f61eee43087ba92cf21ec4b2c8611025258e43b87d08f6b1d5c3da49618226257e3d6895d90d61dda42ac6bd0df621544adc87710cd25664a087b292af15e437d495583b201ea491c3f912451d6642a86bc807f01cc01f876510c61d624a9c1430721254636385e70d720d0a3f3c06305451dbe3f3874d80e61d343b7494f83fa0cb24a6c1d100f5252e0e481dd00f5248e1bc83fd061601ec02689229293031c197494786ce10924a2c3190dfe0cbc4a1c92110d925063aa880a927b0c6419741f185460a7c0f88280836b06d449e493f9272109249ec42512771bec49cc7d3126f21ac434493589d2175241ac877106924ce3e8893190ee1eda497c8610fa924b600280730e7e21943b34743800a1d063a1874092570c5c19747db8eae1f6a494c86b1009249e002849b0e82217c3fb492589421612491c26704d207bc11e49218ea21eba48fc6e90df12476274830d0d49246e43587ac92331d9443187a88387074c0e1807a922f183c1168266922b086c1b085e70d720cfa489c2e30845) (q (ReplayFast.packedGroup 6 0x25225e1c3c70e392f061f383e50ecd2efe42c87f6977b0c6c18e81ff17752a161e38a8497771d0c5c14bb9806e06c408b41ad835a170a5dbc24b002a093a328c73f0e861d9c32887f6976b12b42824501806a007c12844ab89fe12ac2804bb385aa0f2c2114bb1818e29fa2b2c4f10aca16342ac4baf8eca1d9c3ef873f09e613fc28084ab08ad2eb60bb81790e1906f63c781bc97331bbc2c98b9897571bbc1f08ba98cae1c2a5d3c3cf16ed2e9600580fe974708441a74ba18c122b025cfc589173b194c35f8708973713c42b284fe97330f8c3864b9780f201d418a497792ee1a1a5cac99906592e4e1e3864d0e392e461b88b8f889e11241fb8a52971b145c1a94b8b9432257c51e4b8983fa231a5c3c79d04a12e1653f839b0e9d2dee5bd851e97070f5c1ec87489703036c0894b7f815a03fa5bec80f0ee92dee07d85b10a352de629a80c10ae213fa5bbc6ef16dd2dd62fb85fb059219c25b9c0cd124d259e38489670a1515b62b2856d0ff92dc637783cf12c7108c4b18b6e93af1b044eb4b6f8d7e194c38545b781c613bc29a87ab0f66203c3be89410b6d1fc6063836306621ec43a9803b143a031c1b183310f661ec43be87f10ea60d8c29a8b670076182451e824d144e068c10b8b548b6f1f3c2db84fe96db18442fc4b6b90be0cc25b4c58d0b26261a5b3c0370366045a5b2c03b0c1209425b1c4f309fd18ae3158a268f471b0c10b8657067e1e364b4870a8ef71f4c48d894e8c571e343bd42738996261a002c62b000a1e8c1394b6192e61c2a5afc03b144d2d7601d8539144d084e10b821314d52d6e08987b713dd2d6622a850496af1e6c4254b558ede119a515ca2b022d0c4e03a831296a71b0c19f4b51831e02c40804b4f877e018c14d4b4185b218e44c34b0389d21cac3534ad3877e1f9a4ffc74d104927ae333863492470bfc1784877840a08941a9834f01e20ffc03d804d05fe097a435c3ed07760dbc2228ad314a5219617e83790889218e27280a090c30c5c426832f10bf246c3dc485d87760e2c21b829e90b7100c1cb485986360c743a14401828610041c9485788060e3a427c3bb05e60c0c1c6c9b3071a01ea426c3170681211618b833e8297052c0064841853e20ee32284a2906709f4251482f87f6248a411c72d1605206e1df89ea8feb1ba44ff47cf8d922d02348c2cb0d211d2e3e7874a8f131f3c3c447638f9e1d8a24dc823093501ce4118072800b208c002478790461e1a3a2c8450e891b2e42f86ca8bbf217c2ef47e590be1f923eec8650fe91cfe432873e8ebf21943af476590c61d920c3c7dd030d1e7e3ee879e8f4f1f743d3476d90c21db23f6c8610fd91da64358768902f20bc40b47f1905e1fc23fdc84f10991fbe427883a8f1b213c3f7462f90ee18ba2acc8770ab11b2e42e86ca8d7b216c35e476d90b21af23b4c8570d7918be420862e8bbf20cc2ef45599036156224dc7fb0935061e3c6818680e71db403947658eca01ca3a4c76900e500163a480048e8b1d14002474b8e960012348c7150c621a4433840e58d8a0392239c52d08e52aa61df8aa8938b0dcc4e2480b877e202a510c3b114412d062958b409563186c5584ab38a8226ea0f0c09d03c127be18f89ee93570db44d5460f8c1e2aca538c73114e12ae61628ab8969b139403d4b4b87f21cb42264b4994de1bea397c3f90e5e11325a3c72f168b168c2e94b4388d217da5a0c4ef01c61432501c7730ed71dac0394771800a280c3b84abd8af22af259fc31d063607fc3a1473f8e7e001259ec21b04992cee06d851e96731a14346864f05d2261a59bc12b01411f1e3ee87c68f8721dc3e149af813626ba59ac0f906a11cee00282030e76218c3c9475990ee1d62599c30705ea01ea598c27b071d1e0e0668741827a00143a08782965f0b2c03d4b2d8b12146a595c0fb06a12ca61a7822912952c9e2ad871e94c3298419744c58986131414f4b258df6250c19a4a5d94ba1bea591c053026d2c861df827d071d2c7e32f871c963312dc26186a296070ef458c8b0291370ee41d1889a963b05341c84b1b8b2e16544c34b1987e60ef44a98a08962f1cb4330869e8f1f1e3c03944738b7a11cc2854b1580e606e43c7c76510c61e3a209c07700ea104a589c6670e392af61dc80cb15792c4610d86530bd52c3e37186fa961b11a42904b0b81b604c23b5c8450ed52c2618b8a22960f018c0b24b0587762c0e1f9844a9603183433086a495ff0cc457ec79d04952bee3ce833095f303bc28e4af789de13fa4e2c351069e03c44e24af581ea04c2579cadf069d2bc6114834e8f5f1b8c3d74aef8d4a1a9c261863109452bb601580d695d7065403d4ae98ab6146a573c05302692b9606d850c95c712f425b848c95c3034409b4adf87ee0fd403d4add83fa22ea56dc317129d2b662d1851a95af27342d3872095ab0c244d24ad381e20d42568c409081601ea567c0f502692b3602680a0924b127c4924acb877a1122564c30900f52b1e277850e958b18fc4854ac389421602560c4cf0d19161e115866b0bf1160e2c3849d0b052afe35786ad15292af63d7832e93f7198438d47af8f5e27ec37d4abb81b6162428e4ab98c6609fa55bc20504f60a6a55ac205044e09ec0fa4ab38456198c2fc4ab1861a01441334aaf86320e8c1994aad89ea162c2854aab8dc6) (ReplayFast.packedGroup 6 0x33845034ce587f211242238ca90fe5338e2d1872b0e353386330871b03321c7266fca2304361ae42f34ad7861e282434a8ad699bb1b9431d86f899b70c2417b837b0e5227342248a150e3d336639a81d5089d335e2b785351525258629580e3062e031c4b0894897ef25cc5fb4b4185d618f45a04cd586f61cd43704cd387f6252a668c5670ae61f72667c2450225333623489bb1826146c0058ccb832e03f261bc6c701c614c423088150a1e1aec35b8343186e17a240ac6c7103220543e087ef06861ae42f44cc98c162682663c5350ade16fa191c3230ecd33162a3873109c6123424a802500aa025404b8c0f0bae330e2ad8aee931b1c344c685be9983044c05c80c50e7d32fe2b4898692ef2dbc3298976949b086c1ea86c30dc60d8418b83ad108a293412087b910e6220448d86f90df61c2c555894f096219642a9849a84830c5c1b087db0f6a1f0412084228f1b1b0c2fd85f7042219343c688449967203c5634aad8dce2ab465986fa997b186439986e099771b9c37d4cb98c7a1c02120c33f04820cb24bcc6e30dee25e44f24cb7884610ac62583d1036e261a65ac2e5036e10aa659c9371021204e40985bc996316442c58986984b16246124caf87f226d42f8834e94b30b7c52c4a8986ce2a245324cad94ca0cb40618858816f1d9c3a4873f10b202dc1974cab8d2a26d2654c18906a131de0e881c115be31da52cca590e01329e3098a0a9527031c549887310da1ed43a88a609527031c4f686fb12921acc5494a1b87f21c7c2e38a1a994b0fe4651c71f0a2a0d422cac0b5026d13d627a85950d82194c230896699430f5c64fc3d9130d327630286550d15326631c8c9899370b645a0898719331b9437c4c978cae193c4c34c95866a2cfc1974a7d89de15bc53e4c9389de031c539497f92fe1bea434c8690df53246010802b04c9323e30985fc991b1c54165840e8d0b133c2b786e30dee21b443788710ea21fec4168685180a170c32b864f0216068c60c4c4d88a611e24d4c9a91899322e434870081cf02940734c89905a11cc27e4c878dee21a42de48139026142a642c0f519070d4438b851c943b00ec18b86c7043628743db81ff03f229aa640c653185531fe2b7870098fb122c0eb813498f70ec42114c7984660d5a63bca53088d170626785c098eb03440b24c738a3e146c0cb8c71815a03f2637cb6f0d621792636c79b0ef2045c195825098d711bc2a0846c98d3145c2fd497d92fa13f2632c6eb18c9319e277850a98cb1bb44c34c638dda1c22139c4d304e52e2e0638b8a8a23117c2884c61862e031c2db894898bf162438d4c03899e182434540d98bca20f441c881710f6142c3598c1e81a7034c00380d8934b0dec62e8c0315be07044d2844698bb0744184844e8f6f0d0c3db811298b713bc27f850b18b324a44084c57818e218262ac79d16c920160d384ff100a0442629c7590f55293617383d5149a283a5bec50d16fa0442617c461185d314640b883c989f25a45b74c4d86d60b9c5b24c25984a1c6a497c92f08551bf637e89790d111db63b6886c98970f4c624c1a50849311629a8c44988f04d409981cb01ad311618b80c706be310e5398959065d31061b3842513322f1246ec3a311b930fe16382c90e3928ae06189bf08560054515427f858209fa5efc14507211efe52a87bf0f9d09fe0f9827e85f30c3417c4b299652113256cc31707aa0d023afc53d15b11c4648d89290e2105f60ff8bde80bf05540ab817d00be1d7c3b34c3d88c61f943fb4c3b8bce179410c876f8ede118a61cc21b144617ac61bc7ef0f792d362e985d90b4e2d3261ac36f15be30ce1a78351046a2842191c32106461cfa618c6650b46252c2eb4c2f8d8e181c61786b90d6e288c3df850a985f1b1c10d83610bd220fc41e87c1102e288c35d850a985b26043804c2b940225e43434c2987a21d9a613c7791055309632685e49847253c0fe87b10ea62872610c3c10895307e360858f0e1130764bc86849837250c1964c198a6614145cd8453130d305e1b8835098030e8c6008c15928629ea609c5fb0bee0b2411b4c11900a044a607c73109c6151c2ec4c0d870e02a43c4c385070e18a409e87890ff92d16393853d1689302e31f82df14b51efe40b87be931f263c2de4c09818e13fa4cfc52b133d2fee29a856f17f61bda4b5c2e712d5301e2958af6980b14d426981b313912dee23485f70bf62dec16484a10ce1300e1b88adf089130061b48bc497ff14d453941b58ade06d25fec31f07be288c4b48b7697f721b43a8850497f321b43a884fc8fcf0c0c3f34be797ba2f9a5fbc58915552fd60ba81830b7d2fc61e68bf108490ad615a82ad04952fce37483a712ad2fc60b9838697df05d40894a2f863e28ba1eec31f01c20f725f6c6b70bd12fae32f871a97472e8c1254be98fba2f045d4898697cf2f944c381a107b210925f2c2d507ae108a5f1c2330bf12f8601d845697bf1d9c421c1f90e7d190e1ef870a8937190c24d884297bb0b945edc1b108552f660d180e102292f5e327870a97ab11145958a5297a70fe41a84bd182f60e1a5e7c5770c7a1bda5c2c1b11709084e19f821306811bce0d887488de31acc37886f309561ff25e6c06b098d0f761ee834097970f3c173839b08452f2626485d0978f0b741284a67849a036c5334bc58632))) (q (ReplayFast.packedGroup 6 0xd641f6820f06a134961ac8c59111e187437085250a8235e46ba88df07da305c0638d730732083e10780b1816234926bcc7cd1a8d35d630e83590dc215042928c591aea223a6bbc30915bd35d61d180c71ae729f447c4d67818e15bc6b04d2b86ce23a2646c22d0bf20d3c1a98195191931664478c591201063e1f683bd06a20d3c1148d71061201ec0c7820e98b318742a38cd51a75196e35f83d70cb61c2a193c6e30ade0c9a194c22d09110c962b7832506521c043aa8a729543187455086e0930b2b4403d898506a12bce25f86a695cb149c2b7858f0dc621b4415887b0dee16f433d8c1e8f9b1b043e6410b8c3a042a3e6c58f0209042e2a38cd4821303042bc8a5c820b13bc082810b0212316453941058a5e15bc2df88271052203c49489f5020a301a3c3c4bf08b9062647382e3118d04fe5448189111e34ac1b388e71ace0d9c1ac87351ad22bcc063890103ee04fc557892110da15bc53d413f83ee2b941678901066e237c1a78229027e35c4452413f8ca61afc37181a90aea0ee437d886710e625cc3da878b16de1c241998155055606142c6831d027e0fa43c387cc9ae30ef4673844495cb1b8c1e383ed16de237c572888095e70b3c39a861d1ae22bcc4814d7183ee031c29a856f1ad6237c1f6834f1adf08b44844d6d8d7635826b5caaf0746345a6b4c72912192bce116826700a22bca6b3c3671ac53596398873511d5358e47387331215358668b83329abf14d42c78c9318b331644fa4d5591c61ccc47e4d2f86be236a544cd43111d228e22282cd19cd06261ac861d059e223c69581f70dc2151c45181891512237c2928d2f07463442697c35f11a534462b780c718bb345c5574a899a5a0d641de8c5d1366111a0c4c61d06b21b842a0888f1a560b3c54488df031234ea5bcc22d18d52a2630e83590dc2151c292888f1a5607dc06383a3155e24042b78d16914718741ac86e10a82151c292888f1a5607dc1678d2f034e2a2447b88a309de0d9c063857911ca13fc0c4880d11be2b963da8aae95130d64370854103ee0b3c5448ae511be06242778d4695cb0d64370854109de34444504a8983ee2a220c4c3ed069e305c226844703de062407f83bb000e0832544c3590dc214945bc8a89114e2284401880d06ce031c362880f0f6a22745578d5511be22ac1f6858f15ca305a5bcc0c116f220343a887b510da0ee468f86b5066535761f684469a5f34bc44c861d06b21b842a388d3111e150446884ef16f21d44436880d0f6a03042b78d2b03ee0ee44f683329ab70fe41a7844d0452339a6acc3fb1aaf199438e4d5587f21c7c60b858915c9354e568834e9aa31b0c5e087670b261c326a7c35b111119fe31b86a6864f29cc19386fa8cfb1b8c2c78d4f183e19fc33e8c869a9f21e443f8937105a1bdc34185bc9a9b1ba453e4d2b9a56223a6a5c8e50e6624126a4c36711d534ae6958d3a9a8f0d9c4714d2b86b21874167826904c2349c69582251a8535161af88d09a57012c00683591a56350e1af88d49a5708a456f8d2a9a8308941148d3f95be34ac0064d3d86ce23b2696c3671a5934ae695807a9a770d9c4734d3980f62734226818d0e3d34de1af88d89a6b1a9c35282c91a6718c433a4d2d9a5a2332698cd310a6a14ac47b4d31911a149c4454d2f86be223a696c35f111134ae07b83509a53187402982689a4f1874153c05104d1079e0db841d070a079c153892c9a4b063c07f4d238b421c7a690c05902690086098802102692d862f9846c88331b8c35f8653140230ac433841916c1347e2b786fa9a3b34744598367110934761b283691111346e5ba88b306b622ba5bac36506ba23322e4c02508b901162348b430a3617ec5ba82c90b4a172424f807b092a1234022845c9a3322d41b288e09a2f1ecc490894110da2d2268ac4e5092d344e29b8a929a1b15e46034c4187363102544c8a11926220a44bc0070016082a0d3c613045a282c2fc8353069e0b2c0ca807b036a07dc0d380ed01ea013423582670a9a26bc5768136836b098404b8264834f184c1168a0b069e17e41658353032a01ec24486e115460f1c68988df07da069c17f8ab504c2099c0118051001a03e423541a781b60f1468a86710e621a5c1338033034e220c451889d1156225c1b383a90dc606d20d3c3b90196069c44785351a19069e44688e5034e2a2268ac4a10c660e54058814c89130d4c28b848913060994133800700160bfc1064d13870608b41a786130bf20b2c1a9819500f62a8c3488c8d0e6a1ccc21884370ce2099c319808d053e344c4808d1186323442689c8831152225c063863f0fe934461d080cb066624844368a8e9a1f06bc2c783b30dc625fe2ba897e9a1b0ee40d480bf021e1ddc3bc89370faa06a44a388ed1a171b8c5464d09845a184c2fc4489891211aa683c91b126e0cb435a86fe92fb25f42de4d05875a340e17383650845036623086c10a5a163c06c86b10d6e259a680c03b0a72045a67fc2c3058e07d267ec0af0ac1333e667834299f729bc37b4cf98e5a0fe42234cf7899e16f267ac6530bcd33ce1bc830905ee2b7c03d8cbb81e20d522b5c56b197533c633583fb0e3933be04b8136937b0dcc4de4ced86e603c409a4ceb826e06240994ce9855a0aa42f340bb81760cba673c1d119cd197632e85f899cf070403d4a079602) (q (ReplayFast.packedGroup 6 0x18643704815812a0162404c39b079221820f0c053026e12540f081328f930d0c40a87bd0a1e1fbc5f647a98c321cc437044878436121a342c9430e01145e03a804d020204d2243c607186d0a5629a856f075a2a4a149c36b12d50a36337846d09ca175c2e781d31249056e0308007005e008c149828d052a0e4405084c702b605321f4c089010e1a22193c3ed069d0c2629184870a390bb62c7858d1879083e1b488bb1a760d646a1820f05da286c1a9834f171a11c42da86770e06040c1fa89090c26069c2fd8ce700f60c245cc846b034e184c1fa83ed12ba2a243388517093e12843708581145a10c406a816885db0da45c68d4310720d9c17680c7066e2ffc35984f30a72031c5cd86030ca61afc1b384cf0ade0c9c34286390c7a14144c782b30fba1ff422a85930f921d2c1f481e51ad50bb63018653099e14e440487510ff620ac4f2868b055227240d181b30eca1ea431f82ec90732e341078d431356036430183670a720d6441c88f911ce25741938685078e18fc3fc88c7001a0bf45cc483981b2180c1b384cf0a7211c41ac88f911ce20e418482f715be01ec07d83549073178423688f911ce194c35f80c717fe1acc35b85e7107a20e4416887b0e121c2c2c483c70a361b64226819b139126ae5c686030ca61afc1078d4306b2200c41a89730bce1ac451f870a841f34ec3718d43045a2e34238846d044a08a4267853906b215bc48486bf0ca6180c4c789790b1218fc46389ab041e23e24d5c0f90a36003436988c91655015e4d5822905ee015c01182609a571ed4418405780ee015c4d54b2b95be2cac03d4d2784520ffc1a74b8d971a334a5bdc54116f5334e1b488ba971b040c02588f296f30a8c14e83bb05010c9e2b786e3099e14e435f86530c062dbc4bc898f10f221fc43e86390c7a24a449b882d0fde1fec1938c050d161adc6748b6896ef0d7c1b488ae965322ec1ae88d481b3180c32980d8939f273c5bb4ac9844e17e252bc00b14ad03e607c8522951308b42fc4a1b86a606541a7491d994e08b45c6846a911334b4693476f875a222214bc2971ae5144e3718708852f0d64069804b1512186418587330dc20a5c29e8b2908d62b7c653876f09d234d41a942978c320c2c39986e10a9e0a5c28985170ede03ec653844d069e34d4114809d00f51dbe18583f515be0d3413385fb013214563538d330d49144e1a98b790a450a5e30c830b0e661b8428a85131362305c1a98ca707ee2b7c69a85b10132138404e84a104d2113c33a869f052e192a069c88f1a7624741ac876f0096034c30c830b1ab21b8469c8d410a9e34ac2368a1b0d4e1a9456483f90e3e145460b4ac9959208f41308267052e008c1064ac980ea002c4e580fd012a148c38c844c94370c2c04c809d04ce272c5a5823c923b35cc6a7888f0ede0d6448e8d3707f234441a78b291592096c370491d86b218641858d590dc2252c69c8525143614f4669844d123a13a45818d4507320fcc38c85d50c6e13bc46f85630dd2031c52f4d739a76223a6b6c4030e39359e27785790182297a62fc64d18bd2b261fc871f0b8e169c564872e9ac70a741e14d4f8cee034e3b7888f06b2012c69d835f11aa34441fc89b50e3e1fe41a8834f032e08b403d866f0612127c250844d1652356c22c85af011e0254069851501f21b8400682570061349629c84cf1a4935361e3871e9a8f17bc38d4d419342198423585130e3534fe35486f89a57186466d8cf91ab2113c69c809d012a1a9413389cb0cc208f2669ccdb088e334c2274d279a9e221a645c575035e322a3b7c76f111d34960d485751917322c2e14d11845210241a74c5986ce23825ccc2610046099a464c2ff008623161038268820b2fb4287404b9512012c447861d06b20d9c0828b990f9a232447286e107f215044624b999a7a042c48348c98f9a1ca4472410586b2223c025861d020a1b84486876f8e5234ea082c04b121a1504292888f06b22a245cc87290e4a351c0638c930ade23243a8886d14f6237c1a78351045a02c469583910d8a0e640828a7d0b121dba5ccc5410b6a223c1b38359151223141fc88e6918b1874462871e91930d9c1fc840311be23740638d4c918b0d3c1a8871d187e08b40cb807b08de03fc2d78051000e1274250845d0cde139c24847cd8a8e1c9c370476f8dd21c8c46f834f06a208b411480b10cde18cc1cb404b8dc6223c0258d42841f14bc3e6404b911e012c69d41099ada2972025cd2518b2223c084820f07460d6430e804b0ede07dc1308d271a81012e1ac861d009609a40fb83a30edf14d4688420f882a0bf421b876f0746083a3b7c2f706120d641a782251a7d083e30e8d630a6a15bc37d8871105a219c4b988350f9a012c2388359180a083c35f865317322eac18c80c71ace29740fb86b704ca08443b785ec841f012c007856f0df621c44168c050a6a219c4b98319018e359c52e81f70d5a13cc1328b99175608b44648749027f07ec3a1410f8c7e2802084cc59111e14d446f835907da0d3c62c888f021e2cac0848229159104261f6834f0452063c03d88a51a4e0ee408481f70d76359a087c35907da0d4406d834f045a349430e841518b2223c09f846f041e0e641de83bb0ade1f3437d8d5511f623144508873018e194c31f81a90eae2fec37e810f08a213240198490841f) (ReplayFast.packedGroup 6 0x7dc4848daf10ae277c5ba807d1b4e158c0b780b501aa040c20a8b7511aa15bc1d689c10d8e085a1a2c3bf00d609ec4ed84a3072a050c6d886451076366420a863716620f1c4d7829b03ee24246d7885716ea369c202856f0386240219ec3450d5e0cf241dc3ff09d62ad41df827b00d6346c4d481f70542239c46a8637075a0c5c6dd883a9353367c4d484eb156a0ffc68d83bf13f20eb448588d5062e0cb449087d51b7634124fcc4eb11cd26a655a88ba90770a6c0fa82cf0422108c3e887d3126224dc69f833e87ff13ac55a83bf04f6215c200823307fe2ccc41d8b6d0c220afc2fd831508d2025c04f8db892eb11746d64863875a119241dc3bf04f610041ff8b33046607d40fb885709d62ad445d890b11ce243447983ad1352223c1bb8771069e11ac47c83c70bfe1b0432686918dc625d468243ff89d60ffc0cd8691107611ac119877110c520ee13d806b077e0a7c4ed82331076215c4fc85fe90c72ad413d823303ea07dc45d88e7111e23cc1d68b8a8d230efc4ed827b046601ac41d829f10ae36fa1ffcab5077e276c13d806b053e0ffc26284a30c6208cc41d8dc3103617fc3488b31078e158c31b84eb1a3a22ec485827b046607d40fb84eb11ce0b9c6d046918d221dc42354691809e218a1ffc3bf0012276c13d823300d620ec14f840110ae002c0b780d5023a0ffc03d89f917c617fc1bb835301ea046c2358485014104761198c79023a0d3a275c27b00d60efc4ed884f107613ac14f8d931b0633644fc86d50bf113ae1df827b1b0613ac371890c89d709ec1df806b109e276c41d890b1b820024005827b077e01ac42789db1b8605bc06a829f1b2613ac25c8a271aea1a4436685f8944f112c2278b37136513ae6e08009001609ec1df806b109e276c6e1816f01aa2ad441d829f0c6e364c2518b310c6226cc51380a116da13aa513c033009e17fc22f88bb120237243f588f30a66289a6e4c9371b8f15bc37b4dc590f21c2a6e1c4c50b0137061df8ce707de2cc2531c0c70ade14d437b887310da1ed43a88a6292bf257c0884d758012002c0b78d75088936fe30889f90bf1365e13d806b077e0a7c4ed84a3166227ac6cb432786e20c9a6dec4c302d51aae35c86ab067d36ee1e38b309b7309ec1df838f0012002c6cb8db5093e117424b86d70a9a260a6dbc93112e62b6455dcabb0e1936d615f8670944b1c6c2ff85af0a323644097477186ee2892073c0cd017a1dc40734db3875a2332035c3bf00d62cc26d8c923156d36be6d78dab11d936be371897705ce239a526c90f149a23626d6c497091e18442374dab9a0a1f444b9890d1b531b8c5b74da7875a1c0443987b51b4b0cb46d1c31711a936861d684231a0e1f4a6cfc27b077e0e3c1ca819100d6276c599883a9b3b1b8c4eb44118cee365445d4299862e2952035c27b13b60efc0358063094626cc4ef83950322206c2088cff05960a6431a4d9b91aa242452688e69b2f0af46cb4d9991762424302890a9b2f213c2084d95921618244794d9383de07cc1188b4f071936462a2854d08d52396476872711c9363e46d872711a536364868d8b8e4a242a268c03909a136261ef8b529b0f246c49b89ed065d0326064885893b70efc0a389da9b0b02e45b146ed85d20b5c5b4467b8dda1634384867b0b79360e1f9838e9b030fbc1c94d7f8ade30026bec6a509721a7a41dc29f0c8e20ea6bdc7b5143135e610088589aeb0df406a4d738ade1412506ca0d066935960d980370229356e2278449061e27326acc37d0a961b82561c49f158533ee494893719f5353e4948a62955f1ba455789430dfd352e0a3839088b3082422c803095d7113c22482bd012e2baa075c77301d5351648683d511a932b61d68cac8ae715cc3804d438ace261a550c3751542247648e86e09a6f15e4277852914b90b0e50d834f03ea0b0c2074d35873a2dc2667c1ff03f21d0a64dc36f06a1085e49587ab12620c5c430833f02ea085c3c7c78f0375318600380fc95b31b0c56c4c5780aa12d2617c6650d3d308e2a5837f0f5115860a3856097d31b0c5f4428d80ee0a3260fc36d1ab52016060880497970d746114bb186c230ba3b2c35f18ad135e1af8c60894f0d945e5447386ce2ec2232c56f0dc61bec4338973183e149c40784ef0d82163c285886d0ea213f4438882d08e6275c15b89f5030216fc2de80890e921f9423284a70eca1ffc32984d697cf0bac64d40458a76011250ec36314390dae1b58be699570d8c667421386c6084a3f8c3170fe11f2636487c898db0da463646998d3232aa618c7371861308e18b8c2293530d9c4d44c77878231da66fc6c719bd30e63638c3894570d9c51549678d82259a5b5c35f16d520261ad8808831f0db40c74c8b8766322a53ec52714f92e2e1b48b8a95af1a6456b44f58dda13d243bc37310ed0e361de838c80af0db402b4a8f874e2a3a64ec2d7193925861af89609953102c6544c938a6a324a662c61719892f761b58bdc97730dac5dc448786c6121a699c72d1ab1069e1ba81a69a530dfc69448dd875a23722b2c6ed0ac91f9e1e087e69a5b35946a54c3d884610ac1e581b70e91218e0318862986f07cc11c4bed8c0a0b9c1254323806e00d41914b6b862e031c5b58342900b15e44024b8d84ee0e3a544c55b0b6526ae3ce832c92d720fc3cf824a9073)))) (q (q (ReplayFast.packedGroup 6 0x2b4c2d489fb0c91010e2d4871f0e36101c4ef80fd05fe010c131852290630eb447442598cce09f412c85f88eab0eb446686c911c5170629c803b0c120e64529807b089601f40cd85c1106220ac3ab87ed18da2f645af82d716a9122644c86c911410d2e1d683b71185063e1dc83ad1139015e36188d500ae14941a586c10d7e122445e88fb0a7a240c06386bf0d5a1aa42b78a5d075a0ee41d188e9114e063c46f448980ae0d2c36084890a7a08ec65388b68913015c081875506ea184c1168a0b0bf20d3c50d8489165d1d5602b852506961b0435686a9116e22e4063856f14ba0e641d683b907460edc4598895116222b41b8832707da08d46738bd480af1b0c46a86bf00ae24222e8c75517fd015e1a586c1020631a402b88e119fe0dd46538613045a069c66a87a90dc211a464688eb11ea35241a982cd075a14dc28c81d315862a4c2b185d091c3015c08186c1069631a438188e106ea329c6848613045a1b841a7835314360b2c06d807b036a07dc47889050e72031c2b78535064e35ac46f48f183ee0dd411684690c26342408186af052e1a5c1338033018e0cc43d9877d022614d429b88f091c30d2c02b86ad0d5222fc45c860b018e14d42b78a5d075a22cc4c983710dc1015e08186c1069631a4381867700ae011445d8375194e3424309822d034e335448e834f06a632341658519059a070c0da81f7158617442b188e11a761abc06386210d5a14dc60448e191c231645bdc3ad0f5d2b0e04c809f04cd015e33b81030d820d2c634870319fe0dd46848613045a069c5bd86e115220d3c4ae8a1b15aa015c218843915be099c5cc8671011a0354561816e99ff0d2c45d4c69916e0dd46538613045a295c4c1c46b13062db41a78a1b000e0b2c03d81b500a2083417f826694cf184c45d48b58c26184445a47af8d5e11063d7832c86d7110421c835086971afc484823f0d821b0c381810318d20dac47c88d5069624021b5ca670cee3654063836b06d21b0c35486af11aa240447983710e6a00ec29b895917122af445281d507822e42634c36b14ce19dc36086c30e0616d447c88d506e22dec479803b06d215bc6bf8c6896f718445bd436b86d6239a533c36b11ce1afc533890899b3185c3704a678d862354533890a98d333fc46f80db138d299e1b883690d82040c399860b0dc2149447c853d14ce08d4595830f025624042b78c01157e237c1cc8d5c94cf31a41a9495986d21abc19887b30f621df43a98a67022518864ac833086d7336448086c111f214f469f803b075a0da408186af02560cbc29b836b12422a4c540890b0faa158c2bb8569033606c40d0873117ca261c2e985d90c42167c26e84a29a7f1afc48486c111f21b0c66c8901047e1c0c08188d5069623ca1b5c3ad06d21aa4357894912421f544368b0f19322f3c1b5434b9a7e0116308853d13360114370834b13750116308804486d715a41b54d3f88d233124d5c6af1356094267fc6ad018e14dc6088c0899b30da414a4c798d5e2e565ca842a933718444cd491d86ea2472489c3a91225313e0db82eb085506b626981ac97db07344324979899e180c2b7897897c7038c3b2425984b20a6a5bac2e30c7e30aa285c4610a1524b60f2892c96a701a40b64b3f85ce108a2bdc63d0af61c0259bc63f0df12c260e684448193032419a4adb989e19ca513cccf0fed1d563aa86f693f3066c224455383e608da02ac6e3108e21244b989370e12154c37d4025804a01524edcb3f143127060fe8334935306dc3a6493384360cf2451c31f1b11215e1f68448909f0eb4500467386ba2c22336c2e1130d13ae1ad831707aa2d4a25cc2db03fa0a1a200ca0f127228021c6c35d15b50d1618b835b06590b3650d8d2700f508ee2a3853d08d501ae41d806a842f0604088412b818e223a035c3bf04f601ac10b823b08020b346dd812a859b2ccc323829e82570efc035827b047610046d88857042e127c336812b1176239c4d4890a82570fb4095423b842e127c1df827b00d608ec4278d83156e0a7c14d84c50c8e07dc336812b078e26cc0e8816f016a235445d8b291216242418b8331068a1eaa095c27b077e01ac427829b03de085c14f84b9098a002400588a3059a0e3467380a102de04ac06a423b842e0efc13d806b047613ac33989af126608146d882a1028636f2499c23b117519ce55b88ba89d70efc598423b8476367c485423b877e09ec03584eb047624245ba88d5071e0f1c6828933161113ae5ba88e7075a2354484821b062e26ac5f64217877e276c13d806b09462cc41ca83c70286085c150829f0c6a07dc4278b33057a13ac4e0867310ae2dd448588e7075a34143e9891b1b49270610b827b077e0e540a183ff1b2d13ae13d83bf072a050c0358db11175085e1df806b04f60e540a18db1042e22ea11dc3bf03ee0a6c42788e6842f085c473823b077e01ac13d8395028636c459883c71b0613ac1f68b2911aa24244868b090dc6313a1a2c97312622c246d488da8477276c25186451215085e4ed84a30c8a242c1df806b04f60e540a18db11176276c25186450c6e0efc035827b072a050c6d88b31078e20ec6cc821703ea33fc11d8857068926a66d58908868b10546d78908842f0d141df806b04f600244ed84a3072a050c6d886451076366417384150c6e2cc41e3800b02a6) (q (ReplayFast.packedGroup 6 0x1504244425396be010c129846d06521d7c255425381262d7c39480430fbe149436b854113f6151c12947df81262d7c394804309560ca44ee85a3139a146c38d84e518620a32255c90101262d7c39480430d5a1abc06385350ade2ffc54a880d07320ee41d187b511be0cc41f98d83114a20cc38e863304ee339c411866e8913024c5af8729082a010c08188b111c234c4129c4891811024e02b81030126094c68e40938086024c2368b5f095614c63af88b2812714c42a080930fbe239a2e8c56f0ba11f7e30e80430fbe1b841ba88e88fbf015c546479d86ea1ea2298c0930c3a010c02b88e3122222741ba82950f9a2382049c04316be024c23683290ebe12aa194c0431165024e19485410652024c30b8b5f0e4a040c54185310dc110b6332807a8653024c021810308de238c662829511c1024e5af804311ce22cc487853d0b46024c236851a8127239c5af8043121e1c9c04989dd0ebe168c54b871b032a0b2c146807a81270eb44878727008623ac67288f48087015c08183290126184c021837b085a1b842a0891d0f3a034c697479d8652024c021837b0c2610b4370853d0a4a015c48680c70b822f8448045c186f60e641d188df07e6336c223442d80861ca45af40438126015c081804304a7034c69e40438126010c36786130652150448e853d04a5010e02180930c261b845af87271546094e66a85c08087024c309832902061ab4368837516be161c3ce866119c217e4671871d05f210341298d7d085a0e640c783ad076e010c461479d8652024c309837516be161c3688cd50b8227742d183c7152e065403d807d11ce1abc4a489210faa21b448586a9084a108c5e786fb1932068416c8cbe8b831ab4216c901121e311446640938652015c081809306b20da45bb8d1d18d223046578ca50dc1024e1948093085a10545af87290b8214f42a08ca50d5a22ec46a88f3120227e462245c1885a2d7c394809306521ab435786e10c16184445d890b11e600ec65785c111a910b6049842d0652239c3ce86e10a7a243a3cec42d11ce2d7c194890f0aa71d7c2d18d46885b2d7c39384aa81270ca402b86a90d5e1b4436a879d06e2243467887df0cc233842fc8ce30e361c74504807b0aa624042d4842d07e61a9434f8d7d11be024c31b83a3108220cc196892110da15bc37f47df82060ca436b86d50f3a0dc46668057121a1b4435686af11aa22ec48588f3007617062e080c70a6e31145408abf0fbe24022e0ccf10a0e17841cc83a3076e237c1f9839113ba1c7c0c9858912021704463479d8da20ca402b810307022434298c8f10957243c473432980ae040c4c1832906b212ac06988ed1a7912ae66983299306015c08184ab0c2614c43ce832911db184c54c81a7045a2a844d2842f069d1e7629884ab0c26260c081879d0653161c47b86130dc226141948ca68f3b12ac30989830a621b8402b8a9911da0a54653823b120d14c6255837511ed12ae45d89830f3a2d7c24184ab19e22e4c28088f91b2a23cc364803b0a6223541fc80c712961c7c4ac844d0b4e294c4194b938912040c48086a9025629f447c448987322e6424444838c1619844d08ce10dc21c6c23584830a8e16bc580869d0eab12742508b330c9512ae081879d16be1d5447388bb0f3a12ac48545018c221f32255c98302061abc173812b11f20cbc2958abf09561ecc3d889210aee15a4370877d12821d4c3ea886d0c022e4c51e8bb91a0a32640d08500921f0a54480479d921e2d7c36a898302060e04665866111ce2d7c62c8cd51202040c1c088bb0daa1abc69f846b121636542fd82e711e6084401d89490f3a093a69fc6d70daa260c67288fd018e14ac55f85630af222a469f8347081217e438c81c30ba534fe38e866b19ff070c5a64ce582061abc173812b11f20cbc29587b31242345c3be87d510da158c2bb8569177234142158c990fba05dc0cd8767054a2d3266ac3ad11cd31664878cd489130e641d183b911be12241f98c5899ab040c2da8d3116be260c1c08c6d1811332e2fc8c77868e1c72636c39911ba063c2018c5987221c7c0a381430b5d260e02b81030da21b3462c836918d2034c4c14c699a3a1ca4460498391fe1b2446d8a57045a260c6534c5980ae2d7c39488e7151b0a54597475587321d5454688dc9813031c5f0c56f157d2f6663b8b9093f30e6435680c717fe239c1d1880d11be1d5c1f989f91a012e6667289b4972718444794b899096300a472cb4711c92d7e02b890c965f2434393890092232cbc4884b478e6a1ca44834b2f8d8a23fa546c40306a202c41c846cb8d961d22255c6ad0d5e031c2928a950ad215bc4a487b30efa2ee44a084ab124221b43ea87b10ea619dc17389010856108c64c85470342365428049fb8a82151c47049938cc217e23efc19b0ac62d1a280c6ad146e261c280873d05661f7c5f0824e91d3242436388d49163238c1b8889d913a22c2471c8e30d8a23a2487c37111ed240e3d889210ff61f543458b93084523de46a86c911f123d648786c511f923c62d189dd06922a5a475c8bd0d8a22da470c9030d8a23da459c8f90d8a242244ec6c7113922c646b86c911f5227636288d090672b745c488ac84c7332c28d42598d522a32021c61306ea098c003806904b2010c251426380d600345ef8145072a277c13e883305fe) (ReplayFast.packedGroup 6 0x49e12988e911ce011412983ad024e22ec47b8259121619846718900856b1c94393890484b3346c6c5825905ca0b5419e88730fb61ed446a8c4b09061d9a12ccd1b0d5e096415a8921065a20cc48588a50cc2182c2fc871d19c230fc11b883b08190ad6436833c824f22ec0228253075a23dc1a58d1b0d521abc2b081271202168c6a68d050fa624dc37d8563168a073c55e88a4824f01141298127075a346c47b856111e619dc6ca82e70bc2141c38186a9099e0ad40fb883311aa296c31e863904b218dc45286cb0d5e346c1a588f70b160cbc05a88d50b6a0b9c33b833b077e20ec2a884a3149628c413b8b97062a08dc0e58097067a2894437864d0ff622c22b0c0450e062cbc0228253024e0eb468d88f711e619dc6ca82e70bc2141c1a587030d521abc26782b503ee20cc46a8a5b0c7a18e431b858b065e02d412c88a50ac21b2e46f83c91a0a1f4c49b833c8ac3151419d83bf0aa2128c5258a310da209dc18a81cb19dd154635485510b52158465b8563127509660d7898104b10cee13e89ea856b0b9c357832d135631e43d88921007206943a987fb0faa092c6018423056a0cec365412784a6049c474433d8d52347a093c25311ee266c473804504a623dc1a58d1b0e060eb40938b2f042211a466488d511760cf4485412788d218442a286e11826147c004812709690cf62a286a91376036c2b786fb10ce21cc49887db0f6a0cf46278c4b090630a2280c69d013e1a7a129c04504a60dd428088cd069615143ef860f0dc12336280837506961514642484395a22712280c8b306960c26309830913a62472184c61306ea2a8a129c04504a60c241a584ab8a7a168c07a851c861322cc473804504a60c241a583770a020eb423582c306ee1c9c2a588cd0dc2180445d81d90d521abc48582e7157a2294421832f016a04c409b80ed0082026400685d70bb208cc2d0857f0956128a421c6a91242240c43684c90df6158c2ec43098c160c2423589a08613182c330872719961f32129c04504a622cc1a587df061211b23efc54514890c2607a854506ee1dc41a8840915a21f7c11c425384a6210c308834b0a8a0c22461c54507fd210e022825306960ddc2a280f519061b82241c6af065e0cb400e80bd1085094e47384830c22182c02286cd18da094a3ecc7d90855162e17383650d521ec449087fb0faa21b44588d03189e10ac37d82b702ee350a241c8e7008a162c39286610bf231dc241458b808a162c1d682538586094c48088b98a4e14cc477458b86960ddc46686a90a9a0eb44618365116e22e453e80cb016a162c44a48cd95a230ca2c5c04f0b15230e485854d06ee230c45d41e7834a079a461c6a905ce240447c856f14fa1bec05a88730fb6340c21583c703360d3c1a88137046a23060788651809e01ea2c5c1cb026d094e480890b11e6104445d84cf0d521abc17388f914b615bc53e863d0df6094c06680bd10e621bc43881a5036e1ed43fd882d065a22c42de81f90b161942458c2e7180501160228868911b2a6c35f86c311ad21a648686c311a9063e44986c3110d01160c780448d2f011c0108133135e00ac12f418f86ea063c1a5854b0d2e03d4367876f8ee22914114846d12aa2b9a367c22d0ee11a5e1ba854b18461ab4309822d034e329c0e7846b0a620d3c50d8053059601ec4de81370ce22b0c015840f893e117454e418f86ea010c207818f0a8a03d428f860f15221dc41a8851d045208b40cc846d0b6201ec17c84a109ce34a433a8a9d005e1e1c350460f8c261874236418f8086103c3338613031e1504367891c831f010c1ba86670c2634241168893111a1b8454882970d2e063c130856f0edd103e3568613081e17cc6c88a0a8be708b43098375194e2a44307846b14362ac403d448b88462a1412443098ee22d845224045861221a41a5854b008a1b84486854b0d7e1b0448488f907ff1dc42f98a44808b239c48686bf12120114161c3651175011645d830910d20d2c2a58731075a1b0447c80451b2a03d435486af12162af424588a503ee20cc0e781310042033c006823307fe0b0a245c2e70d5e2dec1968c79135615a42bb892101061f544368d0517ca326464f440f91261b044454309881e21a41a588b10d5a151407a86e10a3e11b43b883510612122c16382390332002c0048c4700f522c645887af8f5e2432458c54501ea1dc437085f30a3d21a6021884186ee223a207c0430da2103c33386ad0a8a03d428f846d0ee20d4428e82c7033208e403d87df801600240278c46881f1ce433b8d8d0da2063c1a587af0a8a03d428f84690ee20d4428e8235033216c4207855b11ce22ec1b289010d521abc3ef883311e62af42b78533114a2afc05a8aa88fbf15bc5bd47af8d8223e23b7c1f70f5d0d2e021888e831f1ce433b804307322a2c46e818f06961b043b787df0a8a03d44ec880b103614740e589f70b62156c0b547df875a3552356c9110d7e1b0447d466791261afc4484615817a333a2e0c1a1016d14c62ff86150bf112ae33385fe8913100c1ab432980f616b428e42538d5221a4523410b8cc2338a049c4c908f9015e330860d0d39010e02b81030086024c069890c8127334c021c04316be042c23685311202094c0498b5f0e521ab435780c70a6a15bc2e08a948217024c129837b16be1ca430e810b0dc2))) (q (ReplayFast.packedGroup 6 0x1b4486456d803a2134052835b084610944228087055224b2298c7db0f6a10ac05d88b080db01b448044eb87aa24c44b984eb0e160844298442986b61b8c18b8abd075a15b43d587d110ce0d144958429161e007405e85690aee1cec53a81e50d7a1f04275456d862e0f5449889730eb2178c27544f98f56219c49584f9161d10a61ea842510fe05d45d6896915b1088e329883512e631ba10ec6ef07362e9c5b8888105d60b643ed87b50f8e10941978bf101961e3a0f0c89f114101c646c88d101b2233a036c8e703c201b41ea835b0ade0eb4587886710e625cc3ed85bb155501b60f081030ade0f5418b835b10c60eb40458b0f10ce21cc438893112e61f6c3da882d15b213ac0388c4b1256033403640e983ca088a045c0bd11d501b603680e9043a280a038c1b70852022c2e1406d8e961d1439f877301d201c40368bf51aa21bac2b6470f8752253a382c36107aa1c14387490f8b1e14b467b4907926225cc55d884c8fdf0e3c3f78394920b1bbc55d89ee92070f546db48fb8f72213406d851c91ef2d5462648f5992e319438548f1817a2d8a476c049006121f62998a468fdf06440a647058e0a1fbc35a8a228fdf194c3028b6f0e0a25c466f47bd87aa09044408aaa8e0b1eec43d87bd0fde086c302870516dd1c3e1ea86530e1e220443e87c10fde24520f0c1e111a909ce139868a91d713cc54a48e38436228a249c4b5005e124a45cc0d116a5094e0678252914f032c495477b834a26a2120c3ad0481094e07782528d970ea43bd86ca8be702243c744ab99a21d9a241c2350cc62db20f0c1e1121910c605a8b0a84672ecc0be41e191ce120c453823303c22402119c2330be5078624188a703c2014c2368a45086222e425541e18862229c24188eb06e6238c23788b913a6187453b81e1005a12d2475c8a7090610c425588e386e603d452281350c1e11b44d6851d00ea026c04e85b104d22a7424e802f08b910c624188a711c610c2474c61911d114c63268530846708b41b980f512ba08cc4db86970019238e1b988b3019e238a474c2f904cd238630d88e091c70dcc07a88b3136e0daa454c0ed019e04ca453c8a7120103261b280c8914f238c473489f914e22a406c889e91c710c4241837701ea22cc1a8851d078e162445d80b506ca0eb42b78aab1b0e21e2470c4e7092907d613581f4919b060428640c98fb61ed406447ad86ca0ea40fe87ad0d951cbe03e881a8b17050c39740c98756162c05dc0c9063a02ea2c5cbe50b0e10942c5842a916703d40998131012a26b2458c2e50e9116ee2dd8424911b0814491825e82830504059487f884a108c04382d30f1d21a602681cb02591c1635887050bcd1da62ed86590ed2371219ec579067920ee48d892914c11fd61c7834f0f5f0b0461b477188461094172878e8e5f06fc0b244b9875212e2368c145160e01ea365c3a905b6108a357c1af076625fa333c57101962bda2c5c2e51705161e0ce81ab0e91032666780c88ac30c6c18e8b728aa7185453f40c981920cb2241c545090515463718d36895723e468788a4894f119445b4483921a120c480448586ca129c4cc8a04890710c4473445989de21e443f8929102e3222218c3ad06950ffe067836b81a200321a5c46511f1029e0fe82db06ca1eac3e8894f066a108c053831b019a2eea19ec0cb0dc62af435d8a5c84b72f446064253828a02ca093c1270e3d08ce1b9822d06a9076e2738b00831f16b439041278b5a01ea08fc22d19e6099a048c64d059e1bf2022c1d7038a01ea021c0450086063c048811f0696049c2a58d5903b608cc44e85a30ebe175c242846c84670df42a581db1ab20fe4255872f193626d41a7825b15ae0afc078861f0cde08e403d84e5093e00240278974824f01140c7834b0122049c2a288b2824f0d2c1be80430122047c37088e907f2326c4da834f0e3e03d407882c90b5e01ec25081d70cde1a64226411f824e199c356888d0a8a03d43708c9b148a2b7c63e846c8123094c1a5837d01221514370855306960df404885450dc2184430586130c02094c19e86a90d5e23cc45d890b12022ca4299856f099e2af445281cd06122afc60580b5118e04dc09883c115d50246129834b04660dac47b854b06fa0fe467889b50e3e17c41938355023e04940788b99089a01ec2d78a530122156c2af816707850dae129833d11ed0c261cc83a308920fcc46f42338696094c47b837d0dc236442fd8cf1138635641fc8309130a08cc38f8c1700ea075c076811f025216bc226849d001a294c0488458867b0dc465786e084a7010c3d782530f5e010c09386e106960ffc434418f808a010c3948127031e199c356888d0a8a03d428f846d19360dac56f804f0269063e02180450e52063c3d782538a8a223a0c7c045031e010c3948127111e21a439487330e6a1b3c07a82530ee230d464d836b0a3a237c11a8075086e10c409881350b6202d4046849d094219240f8883306771fd456288c684a703d44e3418f8e521eba093c37d06e2063a090c5a90e35011612988e911ce049c3098253008a0eb447b812106960ca61bf85450dc1048647b86130e060d2c1bf854511aa0d6c2c3812110e60cf459741218d5e1f6c3da832f065a02d40fb8315033610ac1678269009a04841944315826204dc079804d00f509661e882d90845) (q (ReplayFast.packedGroup 6 0x7e00f8858822f1b8c00d87730b6a22141bb88af07aa02262148b6f110221e43da8937125613dc37d405580aa242a01ac03509621eb44a48a19063607fc458894717ca2f742e04035875a1b8c00d87730b6a0f5c1ec81410aee15a401a82e5083a2e0c650874d0fc219642ed88250802031c371833517161eac3d989730efa250438485990a56267c08b8456806b006c0a085690aee0f641eb83ad0dc6022416181b1170632843a685db104a00d4200c1ff03f2333c42c80b709e6314a01ac0c7075a1b8c00d87730b6a0cd43d587b30f6224843da89730efa1d4c3ea87090b3213bc29586bd10b200d41e2cb8109150b0e00d81410ad20f641eb80c7075a1b8c3b985b5085626fc3e887d30faa07fc0fc897312361de405b870912922ee442c852b103e1662044c1410aee196438380888283031c1d686e30df6361c43987d301571ed45ee8949177a2862044c3d907ae0f3c06380c9075a1b8c02f81b119421d9c2b484f10f021bec43388730ab21ed409d80ab1291017e1d6842b137e1f4c0ff886280ab1b8c13f801b082a017c1bb8055112220c4042c0c7010a12c43488d051432193c3e981ff126e2f3c431408585ce0f5c1ec889e80ab0eb402a82e70c0a194c615801b0dc605041eb83d905ce0b0a02ac2e70c0a194c615863d0c72006c371814100aa1f4c3eb89370ff61bec345856919421fdc0448085078a24ba13fc27f00361b8c20088af117e22f41ea8b6f11021f6c3da87c1075a0d144268425125605d42b6440184fe293402fc6e300361054173805f11ae0f5418b883104823414348840110e61f4c327863d0df6246c2b48345065e18543fb405f85ce105438286050ca636cc3488c2b07ae0f64161870501922264329860505ce1b8c3b988870a96073c02a87d10fa61f5c4b989370ff62e7402f86fa80ab0b9c615863d0c72032400d87730b6a10ac15d808901061a2c429884900aa1e7c3fb8251078b07fc66780bd05250be65f2842502f21dc213fc27f11750b3629b8a930aee031c3888455052509fe13f8908852724dc64c886284ff242c13f801b05ce34d414988de85871f1c0ff81f910fd0a4e302865305821b8c1498703114a231c6d583bf078e1fd2160c3b116e90a4e1d982931272055a10ec319079e087215dc2e717ca340c21583d90f1d0a9e311858912cd09fe45d89091b32242c00d87730e060b9c3298d3511be223c2a58dab075a0f1c6158351069e18fc06d80f501da084446388f912b223cc06488a500d600340e7826580922b82064c6e3019221cc0ab414185ce258a07bc0f7028108be30d82f9054e01ea00dc3670035088e22e848e8037006c1ad88d48377013409b401b8586223c1ac87730e06105400d815d845a152c61186cf194e069c309846b039e270c0298b6d026e32341338db519220b3404f840e80370b0c447877300360d6408e846f11e605562a5861d00a629dc24984b51a52099401682bb02b904762a580f50edd006e238846d111e1dcc00d854b1489006e48486e30ee6223c1618c23003616d447c890b075a13bc29484610ca6180c0aa84f5023a088c4b3863d0f221f4442388670b2e055c5f384270d1602240dd415d8a92255409888c1026d043e1d8810e82af0ecc4ab41558dc6106420f8976827313bc294850a823b1b8c3018b6f083221e431e8639126e1f7408cc5690df5017e34585890ac62f2200dc3d511aa223c1ac83c70ee6152c00d8351069e03b40f7800d005625a200dc3c70ee6006c02f836506b2152c4a588ba80bf0f3c46f8359078e0d4407880ed01ea0d3c20b836500be1fe41ac835101da0474006405f8236046405a854b01a2009c016838f058201ec09c8c2300be09fc17f82a3159a137c32441398582105445b8895186e154445a8d151a31047608e87f480bf128458e401b879e237c1ac83c706a203c407680f5069e1dcc2a586e3082e106c1eb841512e204e44a58365115a22dc1df84ef112a15e406586fb0aa221cc4368d190f161d440ab850300b6114400d84af00be01f403d822f11da003209cc3c7079e237c1ac835101e203b407a87730a961b8c20b841b082a02d408d815d078a035c01683650272248c69488f90dc623cc69b88a48273225445b85791a6e1bec68c88731b5a1e2c272815500f604e413b839692e30d641e387730a96105414183c502ba25a64a582c283e718fc640415d879e237c1ac83c706a203b41a780d102ba07ca3fcc7f9001907ce00681f3072d25662948461158e31442f5494b938a01340ec81368ee71c0c20a8772927706c43b34117818a045a496c9ff0b3124661628674922b00e412847738ee6239a488c535018e2e6c6c28a268cdb337433648eb926e337443148b1875a1b8c3e887d312e624dc6c3870b109e15a42bb8659093512c61d686e306ce1eac49089730faa21b4385894717ca2f744278b0f03421d9c25886230ad21f7208bc035022d1dce3b98900913f1f1c0fc81ff10fe213c43987db0f6a2f7405b487f875a031c1b3863d0c72218c3e98bdd016e261c490856910da2c3a431c91b1b0e0cbc2b48bbe8f8f0eb437180c706ce28644df8921036221b45878bcf193232fa3b9c29500da223a14ac36705291d66309891c8e9713c4279813c8e8b25246bc8a1885df246417745e39236353a045c31d011516ee42c832c80db) (ReplayFast.packedGroup 6 0xb4c1e743c586ca0f120adc49d02b50f562938666879f0ec433643c5875614c20f3c42103cd0dae021890682b701d40ad43578a5a116219ec567155909060218240823f0db408f42e586ce32b2161c3e50f450b063628958854f0ee419e427f86ca1b2a138c3bf0da108ee3608d5e845b010c430421d86ca1c3a0d5c6c917c50576021880882ab010c5b5414b8e5a356a0a0c3a3155d04e60218764823b1b1409c40eb80a22382053c043109902260218844810b11c42084055817a0c74197403581f601ea00dc1ab0855000601a801b0ee61c0c0008c23111e1b8c1d680c700aa2424044808480ab1dcc01a80011846223c06383ad0dc6006c3818055010b23546a2892b17c61eac47c853d120d01561d686e30ee600d40008c23111e1864398867700361c0c1ba8a710f5223cc292853d067a2a4c47c8a57114a158c2bb856909de11840758055109e0214463849b014e1da4086c31911bd02161d686e319ba1f743fb87450f5624844b987d50cb6021421240eb8ee600d400083750f5214f447c84ef0036308c44783ad0a4a2a4c2bb8563067a229452b8a7111e61cc438180c70c320f1c1e7835111be036c053850f118e204447584550e21029e69383bf1016206c0e189e9126a23240b5814b0b65022630c873106ea29c448e4001921600d400d87730b6a1b8c1d68089018e00044848613014e2354161892b047603ac3d540a78c260dd4116834f143617e41e382cb00f6193438581b5110207dc3da8a6480030eb405383d50001029e1d686e3014e2dbc43a8bc481130eb4371803500361dcc3818415111e152c1bf80891212184c0ae88d5058603ac22f87ab0fa21fa443384f912560d14507884f161e13ec0fb82cf0d021a0c694847911e5022644783ad0dc600d411f801b0ee616d4381821d11be043446a8d450111043632985e106fe152c1d6811d1a4e23e4237895502aa23cc301852905820cf446388a500d6206c02688a906d604da075c90309d503265fb88fa814f031c1d686e30ca62dbc44088790fb624dc6c3842301d61092042c1a11275017e18b894880ab219c439880f12e61f6c09c865b0e16251c32c81b1163500d645d877300aa10540428a7100be040c6628381075a006c3b9803508d2120c47c80c90a56229454981c30281017e3b98a71075a006c2da8703082a029c1c0810d1a8a032402f410d89c6185c3988a01161e18dc2b186a70d3a303c15f8954814f185c13f408580aa029c47982a70c16040c37187730e62006c20a8085150608ec172408580360eb429b8a930ac60cf406387730e62043429e88a5010a1eb425888c708e6237c40d84e903a61762042c03b0a6e031c1d683d7010a0be435d84f303fe07e41388a80821b006c1d68537152615a42bb86e30ee623e427780850962252408687f706ae2804311870b1322220416a87db021e251a1abc86710e625cc3ed8aab17ba2f942cb8748810b0eb429b833d114a2a4c2b183c7079e021446f880d10e628dc50084510c6e0be441983bf1642352c25184dd17990be601d8537018e28645c587b30f62248420e877d0ea61f541e242a7882a366c01ac677018e0eb400d80351211029e479805500361dcc053860b054e0d5c29e83ad0dc6006c3b985b50e0623546a287bd120603243e882f886af1b8c23582e591aa0b0e1ea878c854f182c3b9827f8e6209fc44740a7882a366c3b9888f0a9611b452280550ee61cc444780a704ff152c1bb86e0814f01541d686e30ee61cc433b801b0b6a1b54369888f014e23e42778529067a2424452846100be073c5008b0f0ac615dc2b485d304fe0a9c24d40a7875a006c1e383cf11be1fd447c8529067a242445280a705770efc463427f875a1eb43658cdd0ac1029e303801b05b607f413f8819101e1e7c48a80a684ff0f1c23086070a5213bc09c850f0e0e036c1ab821112d617aa138c743021d055e24388d48283158c607410f83421bca055cd031332286202ac055121502163ed80aa80bf219c43989730fb60be4555405591760154371801b075a021202ac8bb00aa223c1d682e70dc6006c21187d10fa625cc48d89370e162aac0878157179e1bec64c86570ad2229446387fd0fee050446f805f11aa08d649586150689017e3b9854b06ee017a0a0c5530909017e39786e300361d3458d8bad11f2017c05a88b280ab0eb41ea88d500aa1dcc00d884107b20f5c1e382e70b6a0d441a78235111e03c403d807d019205043c785770c7a30b20a0c0c90dc60aec3e989370df632642b48ca0822f00ec127410d93b6252202ac27f00361dcc2da84150dc6015445f88bd0ca60eb408b8103018e0e0419b800116de220443c87db0f6a24dc6c38423084a11cc075cbcf0ad20b640d0810c8003194c37183cf07ae0f6400082eb17061d3441280eb16820434427857710ce2a4c4b9852b0b322e72086cb4105d61d9c3d082e317ce1f7443388730bb618bc3da827106362522075c0c70ad20504592400187b20f5c06386530dc6000424c85770c7a2a4c6c386fd0a5621e4266892d173900061ec83d70f8e031c16181b108561f4c3ea89370526361c3bc8c99000228ac00a85690e8e14ac075810c85870f641eb87c70ca61b8c5c1874d100205046508639193230ac43786030ff613543444141818e15a437d887310da1ed43a8894913ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19a445d84a302ee066c26c401f81d60a3439580c70086042c01688f909de14ac101801f0806237c3748473063202dc17c87ab0ac615a42bc85770f86203c452838503a607b431682cd126a1fdc4798589023a177a00fc10b11f214ac277872b02061c7c38e85890cc211bc48482e5198a23cc08e88190fb6007a172c72b1a461c7432f84a30e3e040c1ba879d06a2171406d839d100a2292146c10b005a0a32156caf30b910a3647c81ab11a907a603d89df1aad042e075810b005a168c27c875f0e4e14f454b81950e36036c165807b051a17bc3708349018e08b446a410b81d6040c39585a30216338c4ee866503d2065403d875f0a7a13a423685d714e2185c4d780950692125c58180fd097e001c22e40c181823432154c4e71465080e568842c83d3148c200851c83630c5c18c88ca834300b462088de821f1c741a38b6c820f062c20640df80a2124205bc6e909d5024e23084ef033620443f5811d0a1e162408380930ba9007e33b85b511e600b421281b10342108c2958a930aee15a41e7801f12361c4402a8a19129211540f48aa5016e1e4c16a8202803f1ddc016842503620684211852b152615dc2b480c709de00041e782a900760b54089810f130e037c64a801f0dca333c3d986f91282189451b845505c90aa640888370a562a4c2b48043117a0bbc230811d055a0aa42cd85ed103e007c24c44df8b12047224cc1190d62176c37d84990df11226201834e88b324fc37c430789ea04645f342f986322a52166c54709ca1762162c4d30b850aae31982c50cdd0a5627884fe83030004486402d800200b4486417785ce0eb421589bf0fa607fc49b84f5052500b601680ea81631384183845880df328c370402d875a0d9c0378337078e00b417c85070a562a4c2b187271a461c7c38e85890b4e05dc15282ab0796154446f819b00f602c458981810a8e2d320c0c8f306ce14ac1d680430aa2066c5498563059a20444fa80db13aa128c39384df052902c632687270cee040c337863310b602c424489d506ea1b5c11c8d990bb2002c0f784c9013e13543458b4f10a620cc6bd417780860d9c06384ef0a5606041d68367152615a42a98176830306140c04427859a204408e417780020fac0bb892108e50be61e384f911f10196393837500ca1d6210bc3751a2105de1d683670faa21b4297415182ee085a016c02d1215019630e87cc805b0eb41b383c70e56348c38e865f09f614ac5498579094622941e3806f06ce14ac1d68a930ac615e439589dd0e3a198423781030a06331447983c700de0d9c29583ad1526158c2bc872b13ba1c74330846f0206140c66286650e3e169c2c48d23085a070c032802d084e20cc50c87ab101e047417c88bc805b116c0038009005a03fc11c816709120542281c72b0e3a197c69184a3073a229227dc72b13ba23e21cec72b0e3e169c4ee861906ea1b842e3842d06a201940588b7f02cd0a5636b85d880df0f1c03783cb079a0f24239892110da0c6406382950a060e7420a8103111229ec08c857709f632645f38b85130d13ee46c84fb09de14ea281c29511a501be03780eb852a2402037c0eb0a620eb437386e50d661aa435a85b5082a040c44483c70002140c6c780c7129213e438f87b30f622484468858912821fec436852b133e301c27a81810dea156439e8be70ffe01ba281c415020622241e883d300be24843ea886d09ea1b9c37285028ab31b9c3728553130d14c61d680eb082a040c444853111a9007e063887310da1ed43a88949003e267a2a8ca930aee031c2a8418182ee06045be4553952615dc06381b105d61546515842b05261f4a298c3d107a614c464c84f502321be44c38b4100be06c43a7453b8e56277438e866108de197c38f85891a4616d427d84a311ae252429584dd0f561ecc4078941023a28dc46784510a8e185c24642b5818e017c29580e312bd03ae1d680eb07a22352075c5b5082a040c1e3853b0a4a14dc29584f90aa60ad4477866114e211bc1c080eb085914ee2da8415020622241e385530e56277438f871d0b12198444e853b07a605dc0c084fb018e13bc5be453b8aa610540818889078e000429d872b0e3e16244ee805f0aa223e22a9c415020622241e388d909f21c9c0638d4d11fa24ac2c485518f56203c3e7453b87d601f4216453190e61ed402f442d8e561c7c38e85a7085914be64c84f50a07261c5f38bda89ab157c4c542898aee140a00cc289050e006402e447795721c72037c06f056e1a24343847709a913ee27d88d08a07190438042b5856a1c7227dc2b513b913e639389dc89eb15dc65c41198dce046200fc01f143113ae18c8c531279133611084b1819a080419a42218e8621640fd8a16843f0cfc1a08221043e29aa257c52f12d912662bb849a879f251c21181a103620b4c1e7874910e61ed43a2448f80d6237a245ca51066912162b384838c8218ec3fe44798ad213c452e44598c8e1a9a22bc375149110a64b989311209032602187ab12360322213c4dd0c8e2f32172c04305ca2164629442186ca0eb402182db03fa092c3cb8799106a246c2f486b90659107e42f8672883b266405d441988da291220bc54b008601b2208cccf0659103e2b18c06880314ec2364001808600021ecc5f30d190f5e06583ab125505ee4b9893102fe05ec4f88340879f) (q (ReplayFast.packedGroup 6 0xeb448d893700aa0d1408c84f51932289a2ddcc95199e03342dd477999661eaa1a3c5610aa2165c324871d0c461b841a3840c82971cb40a5461588d2098e30a800b04c51dce39483f908991dc60228229146a26c2093cd33024d1dbe37181c285cb0eec172476988d231ca002c31907461ba40218a7b01d6110443389310f8625cc002476581da27523acc6e9143e044422c8173056114c63968d330eb214c23afc239069d06ee0eb81ba8297052c22381d7139918ce50486328eb3339c4114757897a12dc24b474f8a0e11ba3a2c0cb0af22a52397c2110b051c9e2b0871c8e230ee42bc87008e1f03c4010470d8746247a384c137025a065c2a281008e0b0d8c47146fd8512237a1fac3f50deb071450446f38ac21c6a2f2c45f0bc91b4602681348a031c7438d869f0a0206644ef82bd15a210322a9cd6f0aa60d4c0198b808d9f26cc1c843f5883a111c1fa80448b0f2b7c226441d86de1124227830f15bd092e16f824a878b0de421b8cbb15a90eae1d0833284830eac12083d307a20f144398c990ad615ec00d841d0fed0f161d587b5078a02ec2c346cb8772342a082c80f106a0412364c607043600ec18b836900861ae454087ab0f6206cc41a8753143a33a408b46c194e634b235ec49103ca071452946bb801609ec03587ee8d730d7449543b5876a270230dc593175a16fa06fc61b09ce037a356c0bf077224aa131c2630a3d1aa62c487128d3b19941fd87208d2315e406583b90bc20ccc3d98921128221b4341ca6f0dfd178635a86bb14bd14be2f0852e89f7178427d46818bc224621d7c5e1075d0aae2f082aa879f0f3c484467593262422087c10f1211115e22b89088cdf2b2448441e18bc207820edc1db121119b62f086ac80af015c484466b9186242208fc11f121119a653389088ccf17843d74663961a2422330cb6d121119763ac89088cb717846cc4659956a2422324cd411211069e0d389088c8717846354633940e2422317cb43121118b632e89088c4b323c484462399c2242230fccc91211185660989088c2730d44844611962e2422306cb011211182e4d089088bff2acc48445fd93762422118c231121108ae11589088beb17d44844227844e2422234c469121117ee33189088be317c448445f98cd624222fbc5e10c3d17be2f0882e8bbf184c48445c98c2224222e2c60d121108e62f082388b831784337423d8bc208f22cdc5ff121116662fe89088b2f17e448445838bf624222b6c5f712111586330890888df178423745598bc219d2236c5e108d9154e48b89088aa3182c48440e987e603a214ac569052914ee01d8b3c8a470dbc42b42418482341443987d30ad632642bd891b0a4514c638e871f0a622ae41c74531801613541c842f585ea30ba14cc6e9053114be16586748a4702ec3fb451580a603d424c89b1008914362da858286d70f1c1b545038b1e203c4b9850d1b3a036c1e38c9a89f70c9c1f683bb0f5e0e3a1cec3f90f962712183cc4b060e0e7227ccd17125513ae06681e689b31f6452344c18ade26e2257c1cd06f2014c2a1813689570f341e584ab14f5049602281251361054617381508933150c5674491889e112418189b2890b0dc45ec44798dce11e2240c3b70c7e296223bc31907460cb2032c3c113660b940324289877a11cc0e88ce713660a22239c449089e10b618789b2884f0df400e441986f20792093c9cd024d0a4e673829304ee056414f438986320e22119ccb504650e961e38340873b326427a8119196d0bee01180a085671bbc4c44299874a2cda144c2fb088d09162278d770891085e3a8839c82a306bc1d5842a82230e1c4ad86f881d31ca438f40738df6121437c406d99ba0a2408c87f6807f010c28d8a130b5201b2014c0290982117200ac0e3018e0c5c0218803101a24c440787b50eae0a641a18ac70662044c0888151056632ac00a8083007e01cc230879501d10796227844703ae26ca010c0211a4102961be87330dc2305c09280f11412113200ec6171385001610b801d07be27bc45189f30e1602940f28004803732642b5857b130e2f9c00d40e9848a03a2200c655043217aa1f1c039049f0ba412743e18dde190a125c1fd04950f3e3308d6c81a7034c68e40c5818a2d6208bc607022d0a3e1c8828f072d064e4ef81e90e3e064c1c843af812e01dc2738514873b20ac257436786ee1514370860b0c2e1062057c0af07210b5e17482d7130d0bc6494893716910bbe0fe831706ba086c57e8a1683eb08440fa42e587de2e32166c3e3070e05fc38642b185d60b643c7419d8ad6108c212819d17cd0a4e1df8ce704ee3602146c1af075e10aa130c001003e224a10bc3e1070a0ac43854203876e28320f6c49d0942192a0e9c8351262194c302821b12a1070e18b8abc836b089444641a18306029a0c0c1d9008a01b20bbc3d105a631ea0b6c47710b5042e0da82f104c103ae53d8943127902de0f2873a81570b8c31f8686812705b4047816880cb254c03d402d8a3a1204291401f875a06041b380eb003e0a34063810b11f214ac016890b152615dc049890900ca22ec59f80ab0fa607fc14940938a562a4c2bc88a50ac61c9c02180b70812100c56881c311be0684166847311e6246c3018092816f14ac5498579114a158c06387270e3e348c38e8589084e23cc2a38cff042e) (ReplayFast.packedGroup 6 0x321a12bc4a10b8108be0fb82570cfe1a42114c9cf0531083635286a70c6214ba0f0c44d088e07541e141918c9a0b020a7c64d0b2d00be06f802f045d03e65fc84c081ef01340ec8134816723e42a288f906e603d44db80f7001a02cc51d86971ade11b452240b386e6011c24c80b3005629044d78d2881ef23e402180f506e62cd407b80530a86060428e871713a503de47c837312ba35bc23687de81670dcc07a89b701ee00344ae8b35116608a46b7854308da02ca07bc0f506e6011c2a2813281670dcc459853f01ea03dc05980f90322157c1d989d5029d04a602388c4823f228423288aa82131b8c0844071823e01c4479411f873a047c02985150c3a15342378492824b0c641d5407186e601c407a89b103c201141e2407186e601c4078820d024a04a419d811f15aa1cb42a580d911f10cee56a873311d209561a6844c841b208c10681d71031036648680d912150836106839d06e604dc01580b500e203c456a80ed03ee095412b832706aa0ffc102833a86ab0e74015807101da035a12ac37313960ffc06b420d86e632f2038c373136201140f081350a4a0784038854a83c30e741b98255009a2b7c1aa4071873a26c402281e106e6271c46f89b703ee04b405a802b00e21ccc1fa8399041a12144868465114215c462e407180e207861fc8c1680e30dcc4e388df136e243408f847107fe07842b8866d016a1bbc03884610b1e316a0f0c1e1115501c62b8839d08e207dc08f810311fa23fc3018070873b0e7447c8373099a140c41183c58a8a04d21cec503099a0dcc41181350a960e741e28503048a0dcc2cc8adf085e013413486191215166651c84cd899a08a41e28598899b0f14281824506e6133456a842f19751666078834d0f9601ea1cec39d078a047c4e9890d01b223ca281c5990c110e761ce83c58e52243439a811f10160f141148825008a1b4447c86c50fd202d420a852709de1b0428188028fd3202c1e28229008a1b4447c811f01b223cc0298d2919da2b52368c37301ea1b443f44825808a0dcc0dd8a1102610f161b983c504be208e026881995be2712405c37310322b7c21b804d101520661b98a3901e204a456a880b8db209a2404c57905e1047e08f804d0c250cee19d88de823f177c08f458791be231c562870c899b0dcc12f8609009a161a0e3c1d9038e01ea036c937099a01b2169c2d318790efe272807a820f1c6c38f8ad113be0b2c08342e183b213942eb42d385c20b4c3a44271877e033c5ef89df080a101c0e58270900b1524591459985ee0112288c211067214442cc48018e6e265422647938b921e4a3ffc3a311bd08ae1338269045607dc022859506651ff6472854b0dc1030e0ff80c314d11fe639a85b68d9f1b3c0a4807a8c4314d42b780c714c61ad43108a6e8feb0da41db8cd6849f00dc12747ef89c6151c2ec47e995be2bc459545cb8e6e172a0c0c49901ea06044d640f781da033c43480f700f5133602a84cc85ab312c65a874905aa0f4421147e18b461f6629e851a8e8b185c3a247d78e3a13a456847a98cbe2fac2d387a88ae7120c2b947cf93660e3a3e6c6f30c4616ba1f8c1c107e2112a3e3c1c90b4a175a3dec61d0a8e1b823d7cad508990f361e68c4886030c0451947ad88d22ba23d4cb330d450ebe0e481dd00f50096271848d092a0ebc01246a98b2e193406d83390d5214723d1c3bd03aa112a2e5c4e90b96161a242c3c109091e765d282388d331a645a5406780ce131c22d802f00122de2387c6e9128917560ea857d0ba91a862d1871e8bcf1a9c38a86a08b6f0eec248844703ba26ca2d8c5470a7a11aa27fc0750e1d0f6e07a836f132a04d40278adf14810ece2af85b0865f1cdc0ee81c9076500c60208030856b010c18c832f0f5624c41ee85b714aa0ad44b083db010606f21d0c4ef0a5213fa038c31900860e8406583330f561ecc41a897312820f5427f888b11fa1adc1be86530bce0f845b78211147e01c20f7c1ef04711e5e0ee8ade883b031c1b48c5506650c4e21e85d880f301e418943f587ea10723b9c4e503ba175a3b8c5a317d51d1627186a6876701ec50485fb0d4906761d9819c843f1b1c10f44298d8610a200ac35f002904463748110859b1bbc166473987721d1229dc6070a7505461b2815082f71b0c0bd460986f21dc2298c3f30a610fd61b783f487af0d6c1eb450b8d8a142a200c60508010f8e30483e282db100c0b642b586be0ad2396c3710ee506ee1bc81ba87c31b0c1f042b38d860aca28ac36f0a2909161b6824480bf0d7c02f469d8e5a1a72213c733084d060603b818087070e0c44d45b58b6a1ce20efc5b503bd16062da85808a9f16d42a745b18b6a16c22d7c5b50b5d175e2eb89008bab175448045d38ba624022e7c5cf120117662ec890083b3076448041dd83ba24020e3c1c7120107260e489008b3f167c480457d8afa24022e3c5c7120114fe29f89008a93152448045cb8b962402274c4e912011396272890089c7138c48045a58b4a24022d3c5a7120116862d089008b47168c48044dd89ba24022bfc57f12011cae3958900839f073c48047378e6e2402398c7311201152e2a589008e6b1cd4480453d8a7a24020eac1d5120118562e485410c29151e2a389008f2b1544392861f1b221b823c9c37d0e52270a3c6c3b713f91af61dd86bc8f17))) (q (ReplayFast.packedGroup 6 0x273438c88f3011e01bc022808d025a0584013850d0786019c052406f8aa20df430b8045089a0fcc1fe89cd11e6023c0eb80330082116c03786c10a1a131c05286d30265002e005889701bf0a0414e40a581ae33f4251408f866e0404005889705021b4c0568033011a0a74037cbcb117500d647388d506e2037c48683f9006a26d407f8665014a011434c403580de15441b88bd300de0dc407d8a09169633e44da86650d1e00d4673808f07f20dc459a871f09aa0d3c33381ef10b6358a037c3f906e201ba07fc1df07f20dc423589b50c3e19941548bd301fe065c38f42a980161d7a0efc3f906e2007429f8c170e3e328c3048197069e34cc3ce40df91ce23544868371073a0c2c03883f90c122d2c6998ca3183e190c65481df0a9e00be03a82a901be00bc3c3420d841a113210bc217180d1f7e3bf8c271a0112ae30384aa80bb0174473468d8a8e14fa2ccc68d118d15ce2b988c6850b0a1446343438b32231a172c343118d04a609488c685070b9446341e185060782033c067118d161e141858684e309c446347d78ff2231a191c323118d16de2db88c686030c044634079850601e235ec6bd118d14c614185308d771aec463428f851e231a3e5c923118d1ea65c788c68cb31964463406580ca231a17ac2f5118d0a4e14988c689f713ec46344918922231a0f6c28303d906d60da88c682db0a0c0b6410b8216231a3d0c8b9118d01ae03588c68f1b2cc4463415b82b6231a3c1c8c9118d062614181888ee32e44463476397aa231a3aec7e7118d1cf643288c68e6f294c463472d90ee231a395c85d118d131626288c68e2f2b4c46346eb90d6231a373cab7118d1b9658288c68da32ccc46346c7954e231a360c94d118d1abe4f088c68d57206c463406380c6231a030c061118d09e613c88c685230a4446342f385e6231a13ec27d118d192e141864a80d301a4463427b84f6231a17ec2fd118d0c46141831083e307c446342a18542231a14ec29d118d0a7e14f88c684130a0c10442a38546231a1e1c2830785191632288c68c8f191c4634207840e231a102c205118d0bfe17f88c686070c0c46343c18782231a01bc037178d02e605c8a9e8c83190411084ac8d1b0f045f6448f891e231a342c0bd0f0518ee2a585d70ba612dc27640ef839a033c2a280ef0261176e2f487aa8b8b0da41da427784ee231a0d0c18503410a6e14d88c68b7f1bac5eb457394a63082056c135015a04da269c045089902ee49b80ba85d334cc1d74039899e134417480390d1912ce56f8446895714a42308bb118be30e2189c4e30a8e0c4c29f432f89c6171419744018aea06bc35785bf0d66209c407850a81cb01f4072432189ce013c24b42ed89c60c8216bc6050ca6133c26984cb0b1e164c61d85db16d20bb4200403988ce2d543f1803908fe1f72139c63905ae09ca23bc103025510fe13088e6887b24341f5c00111cd0cd666185d6851b18fc3c68a16850b10f421f829e84eb18fc1db868514d901ce60a847680bb007c447401387623374009401185b60ec43ed842b034a32d421187b514520e341f5400380060b6c1d68365196a108c14681fd055e004443787b1065a15bc4f6401183fa1e941428287002212cc31d805d0ec21d743b1885918361cf4373807280070b6c1d683650856069465a842303fa1d9c3a487a100062164196892110da00041d68423085606943bd8cdd09560fac009c0730dce15cc65b4003875a000c0098011066a1ec449087a510da09d466e84aa8d532d5c6014697818e23c406e8c1083e70b7c0f9467f939608f233ac01f110911f62c888cc8643071c2eb426381ea0dbc64d8bd30302013c56f4083899e1f744c387e308ce11f404189c8842b177410a8cf4822f0f1c4eb41158ade0e8c37d4087807614dc131851f0436036c08b8321010e0452336c6c3126225cc38289ef1146084435445e98d8e24c441a85eb0bd219345e186aa8c931b14230880f106a309408e4197832e2f4a12bc2570b5d18ce699833a8c131c942a88d330c4618cc3244305860a231a266c7250ac2187c266871a8b33197c3eb83228ad70b3c16f844b07770eec463454990f621b436183df15561bdc2c485630ba50d1e2a88727068e0b1c33a454380ea07140cb80208687169c2ad871916662c642c243238c8a1ea2058c0b1118d0af633286a5057a1c72172c4e30c2e1ccc18287450d4a18c417285588643086c363834312660c841f283e717820c8c660453f8e66336217bc3790a7e01141fd82f7088d12a639a84a88a7f112422783fd15a914562c68c628333197c0cc8bea8a03188c2b0869f14121402099c131102a04ca281c3e5175105ee0d183e702f50efe2a48995026d0b161d785d30bb2169c1df41b78e561dc20c3c1b7058905ee070817b0b26061a0ccc71d033216ba0ebc1d7061e0282266c5a308d512b637286e70fed12a60ea844e89272f0410944858aee2ed2014c029092d072639b84490392111a1fbc9950a920f6c224844f07f20fdc56f809f05c22a242ec41c98392282223fc4ad095211fa05dc57b077215ac05d8c990fed10be3028b1087ff2d9c6138c04878b083c66b43b38a6a005464943ab8c7224421cec37b10710d561b8873507f22d2c50485a70e3d0d360d7887c86771cdc1d7844c85830e641d1844507da237a14cc51b0b12) (q (ReplayFast.packedGroup 6 0x26e18c86e9013613042b7886710e603ac3e187db0f6a033405e8a05007e079c52188ae812b002c392809480af002c3928057012b007402e40578c2e1c9435386d102e20b3c1808029004e002c4738359012a0ddc02b88df01370eb426088730fb6108c01f83c9115d015e36889df03260a3c38f82bb00ad02561ac817111ce0e0433a8ad1007e237c14786ab0e3e015e0a484d4807f15bc1d684c101d621cc05e87db0f6a08cc502402980521534016c00b00b900a603a80770016029439280570e3e0f1c013861700ea00fc37083590016239c24a849708de00b406d8349075a00a416784230fa224c405388d48053125c03a86a700521e1c0918c6080af1c9430b8057012a026c07d84970d4a1a9c2d484bf0cbe128a02bc61700ea01dc005805700520296328805c805300a405040578e4a009c30b8075007e002c473830d0da2025c1d48add092a125c237851908a2017409780b50b9900fe2b0862f0c1a015c3aa87cc804f002c39280270c2e151c27186e1057a00fc05280e50b46168407d85d915de0c3404b8381092a11bc2b0810e81f7025404d849508de1832072c7250016009c2a384e30c2e0af40528075007e1b84379871f0bae26bc04a8745092a125c3c3846f005a001c1a480fc814b01ec2d381070bad00fe39280270c2e138c15e8547007e029403d85a705d9029602782e1092a168c237403f8e4a009c30b85470dc20ddc4e984e30016158433087270c1a188c61f8237135e10340f4865100121764190875708b9009e005805d0e4a00fc05284cd11e6181c01383770086235410d86a10e3a1c7c47c864d0b1211842f5883d102e047201fc0a50a961334479846d0e4a009c1bb83590016239c01f80fb17d6169c0db865f0c0e23e446a8461062e086c2f487ab043a0c8c32284e901ca18d201fc3c7007e168438d8665038e175c27489df036223e407fc4ab11a903ee07d84dd094503ee479854b099a1c940138377014a002c47380fb038e26bc16586d50d4903ee1e385d70b12168c47c88d50a522ec2072c27900f50296013800b014a017206fc3171262203c08e858903421c7c6a680e513bd02961bf88ba805f186445d40278e4a009c3708619117623cc266846d0fc223e400588e706ca1c9401384cd0dc2186402e86010086118429483ad014a037c46a802f08420844244835311be036c3bc8a0481bf0d9410d85db068902963928027099a1b84300800b0c32239c02e852909de11841b281f715ba00bc46a831704361f2439c84ab01b622941e383c9039e1c7446f80210d2a1a3c38b402f80860d0c0178c3f038e13fc03d84e90bae17642c485a10ac6128c62d857f01962292017c34f1aa6076427485d90bae156c172857f0945009e005854b00b9002e20a87251a66002c1878a09139a049c38f8a150b4e00bc21380df08920e6401387250149037e017842700161c9418789cd14121c7c2d38127060a10ec29880df11be0e7c01340df8e4a1054052c703006900be01788f2808b23e40ab888e805f002c022837b06fa0dc4238843314120c1405288bb15ba00ba052c7250c3e15840c7846a808b1c94022800b059e0c3c50483050616273445d86070e3e065c17788d4813b19fc133406f8a8214fa022c7250aa21824370402f91aa04ac18b888f06d22bec29d400b805e10543928703001600d446a83710c65002e03780451176002c447836900861c940178b1f01be128c07f821b013a185c26d8aef1afa1a9c32686650c6e191c25f82c515ba0edc246856f1a0e311422f88370d6e17b204ec04511761c940178b1f00de223c00580df094603fc10d831702560da402188f308da121c01d853711f22cec3db400b8e4a00bc58f806f111e027406f800b0945027620a87250e0600d446a837106aa02742e3869c801703fc07d806f008a22ec4478369005e1c9418b80a50016185c36f88f3088e113401d839903362a1c174400b8c8e011439282f50d4e137425d8127001503fe39285610aa235f207dc725005e2c7c022806f111e01dc04e83710dbe235406f84a3016235f4052856081bf1c7c2d085a9076623e2052c8bb04360c5c1b48add076e253c0aa87b101c61d4c47c853b0a8223ca04ec06f0256149402288bb005e223c20a87250e06111c304833b073200d462280270d6e150436488f2808b00bc392837b073a18642268d331a7214946738095013a2294134822f04cd00be037888f0e4a0f1c1f989cd07f20fec46f807d11aa0c7c02288bb06f60e7414b85250c12190c1d1802f02562f140d588f30f561ecc47c8931128214f410f84551ae501161f988df139a01bc392823f014a15842a880450c2235f435281210c6e13a425186450ade04ac56e8140814b0fe446a83f311be0c7c1e3888f06c6288c3dc891b025624f2037c37d0f2a052c1cc806f078e037c1fc88bb014a235206fc37d0f2a18642f740a5883e0292037c7251a6601ba052c35d071a1ae4182812b06fa052c453808f87822292037c37d09a5011630f81db08d5002e182800b01d20eec372818d0b5e157c4d1400b91be0e8c005802791f2135c447400b80ce0c140f883c1066e0df4022844d07fa273400580990bce009c351406789420662005c00b020204b406b8aed0012037a013c61706fa154432f86650d2a1a3c349804502960c2422683f307fa) (ReplayFast.packedGroup 6 0xdc47c80c7014a229414481d511be02f446a80e511760c2c069865c81cb0c6401d860706d207f45148a810b061ecc3d882110efa1d4c124811305ba0b440ba81bc81bf007414b8b76806f029401688e70e6601bc370853d0b62010401a801d000623e4452828903aa237c05e88d5006e0a5c6694037818e14dc49e87b30f621df43a980370616154c069c5cb041900de29b88bb15ba00ec12680370e5d02f6063835f05690296063802d11ce1ccc03786e10a7a00d429b804100ae1b8c47c80c11ace203400a86370f6a235404a830b0b8a22ea037c0350a6e010401686010c32154445d803b00de00de063836915ba122c50c87b30f621df44a0875302260a54126803702ea08643a681bd09061a42037c0350c3222ec01d86010a6e010402b8677005a239c399830500b202843eb88a5018e0da446f85790e7220ec4a48a810e1e13c43f587ab033611fc24d87c3089a18a41e389f2808300b4473873307320e8c0e488df136607742394035805a239c399801d000623cc0378041014a224c47f83b30069029601688e711e614fc020856f0a4a01bc399801d0006029406380bd11be034c1dc82a7052e0da425340d38512228408f82170732066c23940bd818e15bc00e83a3180203ac14b84a6814b00b4473804100de1ccc00e888b08ca0e8c1dc88df0512220a050c02d11ce0c141e084a8812b172c3534059805a239c39983050b6e0432020c02d0d1a239a016c01d0006098200ec01d0c32015c00088e70e660e7418583290a960d2c1cc83a30832237a00ec003003a109c21e40138ef6004a00ec00300820074001802d00b2237c4868067874615bc37783df066e119437d88f910ce1514594842880b302341be802d003a000c35e806700b22432033c067085a079202cc33707320c5c56e8b290ade1102017c6fd114900b6001843d0a96007419b800306fa26543708551012a200401684e90826175c2ec82890ab624942c2852f163100b61be854b0dc2025440083c7132a113c1cc8551003a0cdc01080db11762ca4339822d0f72032c48d88a5071a0f02003c00700b202b200ec02d0e62152c00e808d06fa0e74370809510020284016854b0e620074046837d132a0e7437080951002026c00184e90bae17642ad802f0b65028656f88d4813701d40ca8020812b2654504869b0a86175a049c2af09710236001843c80cf112437a81e480af000c486402d800600b4020c733087900b601688f9005f0d9c46a402d8006243400088e711aa009c1cc83f4803b000c213801d11ce0ddc00088da80530e8c232402788ca2432005c39b0632010c374856f10a9000e021802d0052009c33b800b11ce1c944798533012a000c45d802f06fe0ca43ca88f908c20eb42b7833d09de010446a835b09f2022c06680df0f56200c43384fd0e021bec22986410c4e126a020c76513aa1224201884301e2089438f830d001a16bc2af816d0251000e04a802911e600b43928003062e23541bb8367079e27542448d6d11f2181c06d82110321000e02b8095005223cc01680270016239c3928365157a000c4528271057601ac00680d100d201042c586c703d1015e00588e706ca009c01488f30a661ad43598057075a310a02bc6b5012a00a4479802d004e002c4738725016a032c452806711f2094c02b804180060aec035800d00d2162c0f486d1039601040b280a1028e13842c04057812a00b42a2802911e6009c00588e70e4a015c0a181e900060aec363400386ca000c13f8607078e1c9a02bc36500ae16b40f481cb0126059c15d808d000604bc30086070a32182a02bc71f1a9a277c13f805680cf032c45280bd0d6a002c4738365012a00a4479802d004e1c942838067075a029424e809b01a6000c32586010c0e1402069c14704e20aec03587a10019029628380670d621ad43e684a30c0e129432484ad0f56104204dcb270ab60f1c20180ff0de5025601680950a8a23e4277800b11ce237c1cd8319004e00a4479853300861c941a384610dd215bc19e885514fa03e406680bd08a629d204ac00b11ce237c1cd8027005223cc2998043005a040c39283470dd21304433880f012a23541bb83670dc223e430084ef08c204743248a7d0a1e16442ee80e6812b15bc1cd84c110da1d4447888730f6a1f6c43387c30dd20c641ad83c9068a13e421184eb0849000e0fe82db142e1ec449087530faa000c12840578576024a014c02d0052136c2738617004e002c4738725003a274c1bb835900ae025446f83ad0362029403d866505ea1c7431b83c70dd2044422c81730135015e392801d06b2274c01484db09ce002c47383ad00ae237c04ac9df03d22c7c072405795ba009c00588e7140a248443684c08053185c00588e70e4a00a402b809511be034c00e89d306b22b7450282bd12420c4443686a70c6e1c32069c0570016239c04a83b111be00a430b80270e4a1ba40698297100e01ec2b7811502e203ac43980cd017a1f6c3da822105a5034e00588e7004e015c04a83b111be034c33a80fb0fa6246c51440fb879a00fa04ac02d0e4a00a44ef872703d21c7c2d6846f0c2e0af402b800b13a615341888495055a123202bc0290e4a015c3228647012a277c0f480e58e3e16ac25140958052185c013800b11ce1c9446f88dd012a0d6401689d306ee0af403d80a582e2)))) (q (q (ReplayFast.packedGroup 6 0x4001846d0ca6239c4cb837d0e6a1b842fb80650002239c001837d0e6a1b842fb8071132e23cc47c84ef0a5211844b385890c760134056851680cb1b8c28d85890b4a2e7456a8879089e24dc1cc86f9161e18fc2bc808e808f1b8c1ae8adb03862ff41e388a51596237a003c43d0ade000c48686e302060df403386cd121623cc02184cf0a66029405080070dee321c433887310da21bc43885890b26163c49887b50fda1d443fd882d11f223c44e4851d15f2146c06d80f508be235402388bb010a2ca40698707014d011e07a88d5062e03cc56a8065076e08ac019811b008e11ec18a800d08aa0a940f1866f0e8619341f4874880cb04a40068227040a042a003c8f30a66000c48584cf014a010c366837d0ade1b8c31f863d0c72001c03882fd02522354032886710e225cc41680830c3619ec33c8be90e1606b41e385991149019653d86cb11be22940328659009a02b400640838c721b8c433808312e6140a003c003121618e431f863711e614cc26780a500860df42b781031176021400380d30cae020a003c6e30df629ec365839911be2294035800700ee1d7403183031ae2082c3958c74800f01ac4d98007088a003439b80d10119020e31e86e310ce21b443889730fda20b4487861b0cf6020a01cc533099e15bc37186f7190e21b443785930b1e16343f687fb167200e447b40d3899e15bc37180d3183a1bda069c533099e15bc37180010c7a18e4021898f0b26163c2c686ed0fba1a2c3f187911092212c4288467126e1fb441684d10d9606e44e440bb993a18f413940b187321b8c56d83b9076e0f1c4528737161102960cd81cd1392229441489370d95019e1be86e10c0215bc001890d0dc6242c4798533099e010c05085df0cd2120435e88df001e019c33588d48143242c47984cf121a11b406c865311f22cb44c7409585820edc39b408d80d2162a00dc7d510da09642bd801b07a60672012c37b0049021e001890a80df071c09b8131009a284202cc3190dd20a3202bc937005d011616f863f174101061dc891b017500de0ea88a4806b0e9c4dc402f80aa046427a8c990b761fda016cb5516ba2c52014c2c70479009617e87d6803b194c36186e30c0a086c1b1868712ee211c42983e5106a074c3da879f042a030c1278a6a801f23e4014890c8007023401b88a5005a00940178535018e0d641b8803511aa1ccc00e8003008229a43d9877d16ce1eac4988da300860dec3fa83bd060a01ac1f882930ae60f1c4d982130eba003c1054041877a07dc0fe875d060a26cc149844a800718dc012802f0a6a00b4063800306e200d446a8da300860d642b7890d00821b8c01d8a6319f61a5c0fc81ff0f721ddc39f8b6709250106012856f005e14d401680c700060dc401a88d51b46010c1ac890d0dc6298c37b8cfb03f207fc433887310da1ee43bb817b0ea22d9c10983e5175d0076001801d004a00b41b8803511aa368c1ac88df0082224c2b7800503fa0e8c220404191be00940168371006a00dc46a804306b2031c29a87ff00be1eac3d989310efa250451783dd16ce1d9c3a687810de2009429a80c700be1ecc4a08b9b008600b41ac87ab12620f74490886d0f8615bc62286830e9612141c48629130d00de0128003003a00b41ac8371006e0ee466b403791261dbc4434035805a0dec45d4025804a011427185470c2e00dc04683050e620cbc19a8034804b00dc04683050e6201143a2861709c6191c32286370a8e01040168359003a000c012846f094604ac141859f11be17542e783830ac61c3a022c0411176023401788f30a6e00ec01b802d06e2235418b8003121a031c0218359003a011406d896f16b6044c46f8775077624c41d28390808b00b436a80450a7a00dc04683050e62147c28e846d0b4a167c02b85f50d3e35f432284a280af00dc39885970c5a17ec25180b100f5011602088bb005e00b4046837106b2010c06388f90a5611ac46a88f3062e121c071803b0f6e15443974037800600dc48640358006007413088e7065e00d201bc02d0dae00dc1db802f06b2010456e8003003a09844738a190f66250406383710e620114479861509c60cbc47c840f0bb101160168003003a00dc13088e706e2235402088bb0dc61b5c1db802f06b22b7450c892110da1ec43a987b312821df43d589731262031c02185510e6200ec29b8b8b12c2044c14a817511f2036c336851d11be16242d28a09008a02243898211029d011637183c707ca0ce43d18249114a0b744ce874d090500de01b8041805a0074001837b087d00de016801d000600dc1b8843e806f00b436a801d005a0e0456e83b7005e1cc41ac8003006e14f450c87ab0f661ec449089310efa1d4c436804109c61f1c50487450d4a18dc0f6863115de15643408035062601dc3e781d511be1ba44ce88a4808322ec236890d11e6021c46a4037803a11bc01288bb008a23ca012c731003a000c2a38024806b1cc43f7402d805a00be00e888e805b015c01b80350a7200b447387330ade00bc600836911be0a9c14488a4805f015c01b80350a7200b44738733003a22ec2b78297018e0a9c075802e806f00dc0508059005a239c182873300de1b8429e80350a6e010402b86e311f222942778d670e7218dc04a80de806f00b4473873300de1b8429e85b1006a14dc02084710006) (q (ReplayFast.packedGroup 6 0x22920bcc1d1114905d60e588a482e70734452416f877a2292067c0cf1149051e0a388a482bf057c4524143828622920acc159114905160a288a482db1c0c2da41618e0616ca0abc7231219055638f890c82a31c74486414f8b4e24320a5c40512190526203890c827f0ff4486413d87f62432099c409121904be205890c825316b448641278bf22432091c3f3121904861fc890c823f1c54486411b88062432016c02d037904663748548822f1afc16b411586ba1e2a036c3b700d902f600f80bc821f14b4200410d86c20b52013c6c5004d042e30281f2820f000c31d410580e213ea080c3a30e1d0056295801481ff0d7c356409b8316026a037c37300dd03ce35f842e81870da406140e587761242062c5370189001e3c9800681772b041ec40a9875a03cc4894081862e007c1d6804307921ba404087d1017610945f881750f8a1eec1a040818dd20f2418b83ad008624c43e180e5068202a44f14013875a0d1449087d504b221b43d887a5062e007c171891305162e541e9808100261e3a077c3ad068a248443687ab0f8624c418b804307921ba403989e314f20d042aa863d04b503960728a21016d006e1d683d71242006a074c35b01dd002e1d684c110e220b4436875110ce1f0c2b786e90632133c299887d0b7a061c47881a50016106c1c383850aae04f43c287810ed62074137859d0d0a29f2005c56f075a1304438882d10fa069443687510a6623c426785bd10e61f6c43387c30dd20c640758073007e03340f3873b084607ac1e580e90015015e48d805681fb0eb42b888a71a560d3207dc5a1121903e62968a4681df03bc1d480f380da1f4a077c0ef0006244c48540ef8006242c17183a908560f4418b83d3189e1d24077892110da004a077c4b100aa04fc19640e989e213bc27b859d030e27fa072c3c9067d038e15d88a481bf18fc3ea884b003610ac0bb85f30d1101061b2815100821f4a014c26904be00a42ef40d98eda1be206bc5a3121902ee37487d110ce109421186fb0e1a0ac42b38b408163239c0d7805d0aea242c1788d170fa620a44e484c902a60f5c0a888d51176153430e80b3034e014c3a78494814f029c31e8639019615d4003870300ce1ca41dd89d311be23cc3748a8f0a66133c69b887108f220b43a389c90b7a20840bc859c814f032c2ba80070e0221cc43687b50ea20f5447c80b30a8a235418b83d70666239c0fb806705fa1ca469483bb065223cc46f860f0a66133c37482988123242c033807111aa0c5c1bc8103082a2b14003872913a623cc2b78533099e1c0443388710f8620b44e485bd02f2162407488df07861ba40a98091078e27341c2807d04da2c52033c067121a1ca417b40918b7a170c2c4819b0e42024422640a582de2292050c5d70bb216242b18c5a813318fc101409586de0efa049c6e303fa0a32046c0031b2902161db838c81070dec3d740198e920abc15b801909961a22036c91b00d900460fe863f05c615bc3808d0710e61f4c3d38011012631ea03bc0c70a5613bc2f08a9480d7242c46a82e70f1625ea033c703000d011e0cd877e804f1184082402186fa1af2007c1cf1149001e001890b000e152c4868021047e1514021841706fa15342928003020623cc47c8d95001e133c27780d90b1e009c371856f0cfa2b9405288df01a60e641db8357102625f43cd875112ca193424886eb13ae11d453986d911aa2ca4288832b0491008600385450086105c2a5854d0a4a000c486890b11e623e445d84cf0b1e009c371856f014a0e641db8357022e1cf2003c43d000e2434010802f810e0df439a89c30b92194c35f87bd117618044ca86e3008e23541fb83db073223e427781f30d7a0f0446f88a506322fcc0658579157a219c4398a5d106a25cc3da8b9d024a142412185ea80432434003808706fa010c01088f9005e229406586cb0772219c43989730f6a019c2c48af900d6014c02488bb01ae1ae445988d480d72be4452890d06fa1b8c021800700ee07140c083b90196235418b81c306662ca40fb806a80ef22941be8499026e04d446a8aed01e6070c594806b95aa34a2017c08706fa15bc3718043000603bc0e68265001a01dc05a808310ce21cc436886f106a25cc3da87510ff6019c0178499026a235407980850ca62dbc1f083c711be0ef40358445076e2b5435c88ba810b172423484b4805f164c2c48053023622ec01785b90cc6194c32d851501762792041c56f1b8e29ec31f848e80ef0df407781cd04ca00340988137095e036c07a80f30ca222ec59488d500ee074c0588867161d01de2e484690462160a033c6e3173a144c2e484690c9a15b2017c1350262014c05a8a730d6e17f428f86530cb61792010c043121a13bc293858f004e2b941dc875112ca229453989f5039a10c2003c003121610f4033890d000e1b8c001837d132a1cd437088f30bbe19a4010861309fe19ac03b809508d623e42778529005e16cc250855b0ce217642cd8099013e095409a402f8ba6175c2b180990b2a2972010c04306fa1cd43708601132a1b8c00188d51652070c4528021010a16242e985d70c76158c264809f09020f042274021910221e404187b5126e036c017813500420e6404b844e810b0acc55588df078e2b2a041c88110f21ed43e0893713de00bc46f83b70d79019e48680070dc6) (ReplayFast.packedGroup 6 0x1594401406b8a6a1b8c2b785d119f62fec278887908a623d2027c4cf0dc615bc3298b6f12f2263c43c86390b2624a460c404d911e23541d988f9062e000c485820f0dc607a41618adb005623cc2a08768805714d40354029814a05942ae838b098a1602002c003121600942b7808f008605cc1be802911be0c641d18a7b08ca019c433886d11f21f0c4b987510a8a0b345d58005165203d41a8813502620f1c56f804f016a16fc03e8c1911e500160758005016a2bd446a402986fa05cc04786eb009a10dc4d9802b00c600a4594404d82e6023c222873702860e4c13d829102ca00e606880cf001900ae0b986eb06fa023c21b89b300c600ac45d80298dce01340148207001a033c0e8402b9366018c21b83c702e61bac46a83170206000c48580250dc6023c11f82c315b6001c479808d01a6193c01c86370e560a8c14f8165112e00ac037c27b00190076001890b004a017c2b788e7003a237c1d18a7b08ca219c47c806f078a223a037c6e3011e05cc1be80670a8a1dc42248b2906d6235200ec0031216009402f88e7011e0084447820f003a05e40bd89b30e6e01ec223827707260564142829b005b18dc0fb8620803b00944738021111e14d4001890b00be083c09586e30ade023c021877101ca23541bd8317076622ec47c82c300de112c2b5873702e2026c01688f30c2a196c00e821b0c7218f457f819903f21ddc3cc882910f22edc33d81d4805b1b8c18b82c3076614d42b78043032e133c3ef819d036600b438387ed1711026e46a80031216223c10786e3062e22ec16183b311f214d42b78adb0c2a23cc01d87df0fe206cc0ff81f903d229ac089406f91aa000c485888f041e1b8c18b88bb05860ecc47c8535078e26cc56d807d0c2a07a4479806b807606543f880b902f9017e47380250ade023c6b4806b11be0e8c53d88730f6a01bc4478cd700be0d640e788d480df35a4047817306fa113c224813f0e6d01ae001890b1ad200942b7808f0246031c0aa85890042223c095853500d6066c0bd87f3198e111c414835906f624a467d85e3117612141d5406b9ad20084447812302aa1dc422588d50e6e0ecc09488f880d302bc0b5404981c605a4052814503a500960128b2f0e6a0faa012c02511be01ac4738001003e223c2a5800f0006242c04d806911aa0ddc52086e106a20d3c0a880f1059217c42e0807b00de17dc237849f09ca0124328822280d30f24034409b803e223c1d1800312160f1c03488d5025e04cc03788bb06ca0202037c07b06ee152c037804d01a2033c0da800c81032cfc02b87d280d3007c1d186e906320d6c03480ef0eb2020431e80cd14fe057407587ab0ad21f0c12d406b91be023c01b877111aa0e8c03581cd08960df41bd83030e6e223c45d80bd00be23e43d581e50b4a24c430a870502a901ae04780370ee223541d186e906320f1c035809b111e04ac1af80bd00be04e407588f90f56248406e80e10ad215dc29e87c30f12046204dc0670a960df4017844f01361cda035c3c7011e00dc3b888d5074604fc39b844f06b20df41bd888f11762f1405e81390f5623e406d89310a7a035c339866303721482012c00301c6009400f8001111e152c03588d506ee069408d86e1071e0d3c15585f080d700941ad8337003e223c001890b075a038c056815102aa19340a7818b047e0b9c035811500d221241e983d10f1e17cc03e868b00f6196c093418b8a96000c45d837f0dc2068433440ad803e223c2a5800f01c6000c48583c70292052c03d806300d222ec1bf87cb009a1b9c09b80ad02d70344006406986b60eb459f81150fa5009607188e7006e1dc446a831701ca0df41ac80251176000c48581e30dc60b0c0de81e708961e34181873705e61b3c0a1800d072601a413e816b030e062c25141e78a8e1b8c46a8317111e22ec001890b078e26cc56d87730c2a16243df88f8837b239c01b80e506fa04ac44780e30ee223541ac8025117623cc0f383c7136601f40f48195037a28f20f4c31700861dd43bb89311236030c10941e781c600dc22581c90e6d079601b80030a7a16943e385d3031613b20f1c12302aa112c0a7873683bf04f42264083829e020a063c12302a10056063801483bb19340e241db8246055200ac015180d076607d81b683af1ea43cb81cc83ab261c49380dd1ac9074e034800c83a305140b241cf8f5205ec0bc873709650736223844905e60eba0e5c11b06a106fe0a581be8393038c0e3c14307210716090815083570aac0d5418d826e33ac0ba818c80c3018426184b705f60a8a0e0c121168e11320dfc277071d04f609f813d00f506e628e846a836f04840aa40098012315a0d8c0d70ba506ae0a68396834f193432981a5823605420d0c2ab071d05b6071827b0d76051c1ca411f800619746b7845702da047c3124199818e06620cec56f018e16f464388290c7a18e40ccc9291222178a0cbc4cf0a6615bc10d89790ca61b8c161863d0c72263c5b486ed0d520f8a0cac53700762fbc51e40498092034409b41938a7a035c47286e10c1e146a0c8c3df0451063e06b87d8831b2714099807a82a7054c1e1414d82a605320b2c165114905ae0b588a482cf059c452416982d222920c5c57f1149061e2be88a4830306fc452417b83822292031c063114901a603488a481a30344452416382c6))) (q (ReplayFast.packedGroup 6 0x1ba452d400d8236072c1a780db0422009a005c00d001600460048005076e010c2b7806d19ae1f4c4088849111e01c40598003010e239c2778527158a06243808913189e022c439847d0f6a1e9c25882210ec20062006c00515ba22ec0058009076e15bc3fa8073111e237c08d800306ee242c00888e702e605bc6b4844880170024005800d00272d1c01b812106da113456a814f02a90036473805d0012002c1b980b3003e00141db804300062cbc043854b158a274c17186e111e6197403686010a5211843e98811109202ac6338913085619540c280ba801700240058121168e001456e88bb076e000c1b8890b158a009416f88df0dd228a43d587b11242203c3a987a510da0a2c37f805b0ac600344478b6511e6151c3708601174500360048371004a000c4858037168e10542a5800d0ba604c40b380fb1459002e473801f111e001456e88bb00120edc0018b2f0a960ddc48586e100b2015c30088df109202ac32681a4801300141db88d5005200241ad8b2906be239c44780030121002600288d5001600a400983eb076e00ac66b8008805300a44478005001623541af8317076e2524490886d000600b61db8ac5140100a600588d5000a00a41ac835b1652239c0338735010e152c0b786e111be06442ef40298016001401483eb00ce00ae00583eb02de237c00188d500160f7c18b8005076e242c562805914022744088820103f621cc2ab817f0f6a01543a0402991aa004e18b88bb0126021a005c8d5000a0edc005835906b62ca41af88e7111e05cc0018d6900ce02442a587fd0c1e063c00980cf02c6145c2e9813d0105004e09b81bb04ba077a005c8d5000a0edc005888f19ae223c00283b7062e2524490886d0f662504095801f11ce00dc5a38003158a004c1bd87bd11e614dc3418563004a237c05e88f90a7a06c2012c037168e048c0b78448802700140018ac51216223c1db831712921ec43d2812b003e239c01b8b4711762b7416f841d050e23cc13585470026237c08080bd0ac606c447c4013824605bc1c7400b8206235400283b70016009400980b5125624843ea83b700062cbc48582e312260f1c1e981510c9a037a012c0e911a9004e00588d5001e040c00283b700062cbc2a5890b158a0b8c009806d15ba1f4c424837f100a02a421581770dc223cc1e986010175002e46a8005076e002c05a892b124221b4012856f0e02000c5624025810e00141db80b512561ec43d287530f56203c006c8e7168e0344067800d02e600141be854b0ffa1804011806713a6177c307816311e6063c2e984df11f1008e31f83b711762b7410482df049607d4143400b91aa239c00283b70006242c005856f0122007656e82748017000c48588e706fa35a40b980050a961ff409b81310c0200cc575816f001606ec12e813d03c1002e45d8add010a0b7c5c34005800a00741b288bb010e007c447835b11aa02cc0008359075a009401188df0dd2002c53e88f3016a1534029818c8047001400e800106b623541b288bb003e223c01280e30e5a046c0e48069138a1f2c0ba804e803b0014000802311be1ba418c801d0336000c4858005003e223c1d680250ade002c260807311e6219c43981f70f861f6c5f8842b007e0b3c69488ba8047001400f888f003a05d40c0807b01c606fa00ec0031216001400f888f075a00942b7801d0046237c18c86e90016130407588f310ce21cc05a854d0f861f6c09b8bf100a600fc45d4023800a007c447816d007205b40718025000a0074001890b003e223c01480490076051c0a2814302be160400684bd096e008c357838f00f6056c01840238076051c2c084c302be050c0a280e3005600b403d82bf0572055c15080230e1100ee0718390805b038c0a381430b0201ec13b84c48057038c031804f02ca025c09b812d0a8a2d42014c0e3000a0eb401283c70292052c040807b11760bfc027401d8006242c00f888f075a0ddc1bf88d5117604543e9810d060e21cc3da82348013019c4474005804a017c2b788e7011e000c485801d000a223c095820f01d6237c0048439088605e40bd807b04ee0e4c0ac829b005a0a7a004c005111e023c012802900120dc44e3876301b608ec47c40098052023c0048445038e1cda004c025000a223c46a83b311f20c5c02885350006242c107812b0dc615bc1bd86db0dba22ec1618061009a0f9c3a4802b0fca23cc231803b01e611a4639802508d201ac004804880d711a43d68ae30b01018629a83fe80a300a40128005111e14d4001890b041e04ac371856f011e01f403a8303088a0dc41bd86dd11aa22ec18b83b3058623e402683e70e921f94027802b11e6118c63885ff01e600ee41f88370f6a24a42f180c303f22eba015c6e3062e0b0c1d985350086065c01d802b16aa18aa027c063014a05940a381450b021314030806e809b1b8c18b82c3076614d42b78043013607a401580c901860cc410981f90f7224a45d74029800a04ac44780031216023c01283c7086a10dc4d983ef07da01f403188d5076623e4014804d1176013c479861d0a82014404e8768809f15bc10780eb0a6a1b8c021804f0cae1c2c44088790f8224a42f180891b0a031405b404f8ade1b8c29a809b00fa013c035866901461e0c06a409b8346164c4c6406b8ade1dac3c2813b00d618e431e8c19130e) (q (ReplayFast.packedGroup 6 0xc00080050772003604880a680170024003800500020ee400588d500e20092005c009000200141dc8d69004a000c0038001000a0ee4048800a8013239c00f888f000e000400283b90006021c00480cb0162149c059801111a90026473801f111e001c1bf8087000a00040d7857511e600241ad88d50166141c29680f908d6209c414811f126e180c006803511bd00260008007010e23cc26788e7003e223c00281af0aea0ee400488d50166141c296846b1916136408f863d0c720bac16c8cb1021d00264798087000203f40024007800a000400786cb10de1fec43987b510ce25cc41a86e3001222ec1dc80031216004c479801516520da44478007021618143298b9d020a032c08b88df0d16091c0924015800a00041dc8025002623cc001890b000a000400786cb10ce25cc371800907720df40038b6f08ca070c1e388f914822352009c00312160014000800f0d9621c4416886f0ff621b43a8886712e61b8c45d85750772010c0658533052a141415381090c3606b42298247192e300a007c0091176000400283b9008635a40078013002a223c1b48cd6802b0dc40908d690006001c1318c9b069e07140db80f10592095a009c00312160024002800107722354594801300160092009cb2911aa001400085750039003e001890b11760014000857511e6003c44781a9017e0da43ef400f8002000c48588bb011a00142ba88f3099e12040048d690772008446f80cb0a661ba4404847914ba35ac53e882909e6333c2e185bd103e067c2ce4009800a000445d88e70082021a000c013001e0024000801711cd004e45d8015001e004c00480050772000c1b887350a8e242c37085c90af200bc085888f03ae300400cc3bb11bd00561f58008801f0014009800f002a239c038888f017e23cc00486e30772021c39a865d08da34dc29b88f9101214f428d8879173d00560008008801f22ec4798015111e0da40078004802b0014004800111ce004c1b788f30dc60ee400187350a961b840658d370bee19ac47c401380120fac0098015002f1cd41bd87bc802b004c46a88f300120fac0028015111e0d7c00740158012021c1bd8735082a1b8c00283b9132e152c37080cb1a6e177c307806511f1004e594800911aa1b8c0e180048013005400480050086021c1ba8b2f0f7a23cc32e85790196004c0388017111e23e429b846118b616240db40138c06001406585790772017405983a10a5234dc0098802802b2354004800500862cbc00c88e706f61ef42bc80cb11e6064c47c8015074214a44478803132e152c3fe880f0bbe04742308589158e041c06d80f68033021c002801186b6006a004c009002204845a38415117600141b8801906d2223c4cb87fd038211241a78c9b03b2071407880ed0be21cdc0a68667072e054a00cc0090022005c47c8005168e032c2bc800312160dc445d83b900322b7456283b50d22050403b8d070f62149429488df111e1e643d286e111e60c9c0038601038a0b240118238803300440048b47002e23e42778005019615e41b88121082a0ee40eb83bb11be0be4295888f132e326c0e080f10e6d005e5a380d7036d004600188d5117600140088085158a2484436871080232ca446a8009168e002c447800501fe248443687b312822d1c0608bf311f2237c06b81da801f0ee42bc8d128017001401088df0dd2070a004c8bb11ce002400f888f06ca00141dc8003165e0ddc2a5890b0dc215e4065808101d60f1c46f815102aa0d441a7814f01f603b40d585f08013239c45d800511aa021c1b28240800b00240058011001e001400088e700e2223c1078086800b003c008800b0012001400b80710242223c0258003010e35a44798ac50cba04ac29c84cf0c0615bc67d80191052011a00bc00f0022002c1ac8009000a0edc69d888f0166000c56280170a9a014c0c6856f0a4e13bc05a85e1064a358200bc0050022002c043818900062b140048d3b111e02cc283800f06b20edc479846b099e14b408f86031582296c42380138dd2003446f400f8022002c1ac8009000a0edc00786e30002239c03880370096000c043873511e61974562802d0c06219c6408973059e293c5b7400f8022002c1ac8009066e00141db80430026239c69d888f0166003c2a58003010e2cbc56281890f7a1b8427788f30cba18042948461002e237c2c383190dd2219c52d80d9101e13242ee850f0a1602840c180e6802f069c0068847015500460058009000a0edc45d836506d2239c447800312162b1416f801118fe21bc3fd804511e6001c08586051ad207743434011800a22ec005800312160b7c1b288e706d2223c562817300120d641db87350a961b8430080110dc6042c0178a5b0cd613fc26485d90bae061c0b0401182e6070409081c500f211241a782bf00f617c404f80970bee17640b180948017002c0088016804b335c447400b802e002c0048005076e000400188e7005a00dc038873510e6223c12287b502de2f1446f4017804a009c0028add1176002c3718009076e000c4858ac5005a024c16f809900b2269c439886f06360c7446f80170f3e1fec193873f008a08443ad824908ee01fc01e4027800a2b7401280370016002400280030e6a242c04c80590256237c0b78522804b0fac005401980120db400283b7048a11340b782cf11be) (ReplayFast.packedGroup 2 0x141dc8001000e0024005800f0006021c107800d111d003e002800107720094005800500121b8c003807103862352005c3eb0013001c00280010aea0ee4004800b06b2000c0438d69001e223c02581a906be23cc46a8d250efe0484562882905fa24dc22380350031003e0038009010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076753 : (runProg 6 (evenMask 217) (s2076753,get4 s2076753 0) p2076753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h50 h58 h64 h90 h122 h123 h124
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u26 := (R (R (R Z4028 u50 50) u90 90) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u62 := (R (R (R Z4156 u50 50) u114 114) u126 126)
  have good : Claims4 f s2076753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z881 26),Z1591,Z2647⟩,⟨⟨(R u7 Z336 7),Z3886,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),Z1846,Z2872⟩,⟨⟨(R Z545 u67 67),(R (R Z4147 u50 50) u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1221,(R (R u42 Z2141 42) u58 58),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u7 Z722 7),(R Z1441 u90 90),(R (R Z2376 u106 106) u126 126),Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,Z1620,Z2700⟩,⟨⟨Z386,Z3972,Z386,Z386⟩,Z1127,(R u101 Z1901 101),Z2908⟩,⟨Z577,(R u57 Z1250 57),(R Z2221 u123 123),(R Z3262 u123 123)⟩,⟨Z764,(R u26 Z1506 26),Z2411,Z3519⟩⟩,⟨⟨⟨Z178,Z3801,Z178,Z178⟩,Z971,Z1651,(R u62 Z2773 62)⟩,⟨⟨(R u42 Z453 42),Z3998,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1167 71),(R u101 Z1938 101),(R u57 Z3011 57)⟩,⟨Z626,Z1364,(R u124 Z2257 124),Z3321⟩,⟨Z787,Z1540,(R Z2460 u64 64),Z3579⟩⟩,⟨⟨⟨Z285,Z3861,Z285,Z285⟩,Z1018,Z1773,Z2837⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,Z1196,Z2053,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z695,Z1399,(R (R Z2325 u105 105) u125 125),Z3375⟩,⟨Z808,Z1568,Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z912 u90 90) u114 114),Z1597,Z2666⟩,⟨⟨(R u7 Z343 7),Z3945,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1100,Z1853,(R Z2883 u64 64)⟩,⟨⟨Z552,(R (R Z4153 u50 50) u114 114),Z552,Z552⟩,Z1225,Z2175,(R Z3232 u64 64)⟩,⟨(R u71 Z736 71),Z1472,Z2382,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R Z1631 u64 64),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z398 1),Z3976,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨Z581,(R u26 Z1302 26),(R u42 Z2225 42),(R u124 Z3297 124)⟩,⟨Z771,(R u26 Z1511 26),Z2420,Z3545⟩⟩,⟨⟨⟨Z182,Z3827,Z182,Z182⟩,Z991,Z1655,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u26 Z457 26),Z4012,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1174 71),Z2011,(R u57 Z3015 57)⟩,⟨Z637,Z1373,Z2267,Z3325⟩,⟨Z794,Z1554,Z2469,Z3608⟩⟩,⟨⟨⟨Z290,Z3874,Z290,Z290⟩,Z1022,Z1799,Z2847⟩,⟨⟨(R Z515 u3 3),Z4074,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1201,Z2057,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z701,(R u26 Z1408 26),(R u62 (R u42 Z2335 42) 62),Z3385⟩,⟨(R u1 Z819 1),Z1574,Z2618,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1604,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z363 71),Z3955,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1105,Z1867,Z2887⟩,⟨⟨Z569,Z4161,Z569,Z569⟩,Z1229,Z2195,(R Z3236 u64 64)⟩,⟨(R u71 Z745 71),(R (R Z1496 u89 89) u125 125),Z2389,Z3470⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,Z956,Z1636,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z424 65),Z3983,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨Z595,(R (R u26 Z1312 26) u58 58),Z2232,(R u124 Z3307 124)⟩,⟨Z775,(R u62 Z1515 62),(R Z2432 u103 103),Z3568⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,Z996,Z1712,Z2810⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,Z1183,Z2029,(R u124 (R u122 Z3091 122) 124)⟩,⟨(R Z651 u69 69),(R (R Z1390 u89 89) u123 123),Z2276,Z3333⟩,⟨Z798,Z1558,Z2483,Z3614⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3878,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1044 u5 5),Z1818,(R Z2856 u103 103)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,Z1209,(R u57 (R u42 Z2070 42) 57),(R u57 Z3123 57)⟩,⟨Z705,(R u124 Z1427 124),(R u42 Z2342 42),Z3424⟩,⟨(R u65 Z843 65),Z1582,Z2627,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,Z924,Z1611,(R u124 Z2691 124)⟩,⟨⟨(R u71 Z367 71),Z3963,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,(R u37 Z1875 37),Z2903⟩,⟨Z573,(R u57 (R u26 Z1242 26) 57),Z2214,Z3257⟩,⟨(R u71 Z751 71),Z1500,(R Z2404 u39 39),Z3509⟩⟩,⟨⟨⟨Z160,Z3787,Z160,Z160⟩,(R Z966 u67 67),Z1642,(R u62 Z2755 62)⟩,⟨⟨(R u42 Z444 42),Z3992,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1158 71),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨Z599,Z1358,Z2241,(R Z3314 u126 126)⟩,⟨Z779,(R u62 (R u26 Z1519 26) 62),Z2440,Z3574⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3837,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1001,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2817⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4046,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1191,Z2048,(R u124 Z3095 124)⟩,⟨Z680,Z1394,Z2299,Z3351⟩,⟨Z802,Z1563,Z2487,Z3618⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,Z1839,Z2860⟩,⟨⟨Z535,(R (R Z4141 u50 50) u114 114),Z535,Z535⟩,Z1215,(R u42 Z2130 42),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R u7 Z714 7),Z1437,(R u62 (R u42 Z2348 42) 62),Z3434⟩,⟨(R u26 Z866 26),Z1586,(R (R Z2642 u113 113) u123 123),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z887 u50 50),Z1592,Z2653⟩,⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z1849,Z2875⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,Z1222,(R (R u42 Z2142 42) u58 58),Z3211⟩,⟨(R u7 Z723 7),Z1447,(R (R Z2378 u106 106) u126 126),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u3 3),(R Z1628 u64 64),(R u37 Z2703 37)⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,Z1128,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2909⟩,⟨Z578,(R u57 Z1251 57),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z765,(R u62 (R u26 Z1507 26) 62),Z2414,Z3524⟩⟩,⟨⟨⟨Z179,Z3816,Z179,Z179⟩,Z972,Z1652,(R Z2776 u50 50)⟩,⟨⟨(R u26 Z454 26),Z4002,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1169 71),(R u101 Z1939 101),(R u57 Z3012 57)⟩,⟨Z628,Z1365,Z2258,Z3322⟩,⟨Z788,(R (R Z1551 u90 90) u126 126),(R Z2461 u64 64),Z3589⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,Z1019,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2839⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,Z1197,Z2054,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z697,Z1402,Z2329,Z3380⟩,⟨Z811,Z1569,Z2607,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z914 u90 90) u114 114),Z1598,(R u124 Z2678 124)⟩,⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1102,Z1854,(R Z2884 u64 64)⟩,⟨⟨Z558,(R (R Z4154 u50 50) u114 114),Z558,Z558⟩,Z1226,Z2191,(R Z3233 u64 64)⟩,⟨(R u71 Z739 71),Z1487,Z2383,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R Z1632 u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z404 1),Z3979,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1137 7),(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨Z586,(R u26 Z1305 26),(R u42 Z2227 42),Z3298⟩,⟨Z772,(R u26 Z1512 26),Z2424,Z3563⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,Z992,Z1656,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4034,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u71 Z1175 71),Z2025,(R Z3024 u60 60)⟩,⟨Z644,Z1375,(R u124 Z2268 124),Z3327⟩,⟨Z795,Z1555,Z2479,Z3610⟩⟩,⟨⟨⟨Z293,Z3875,Z293,Z293⟩,Z1023,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2850⟩,⟨⟨(R Z519 u3 3),Z4075,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1202,(R Z2058 u103 103),(R u57 Z3116 57)⟩,⟨Z702,Z1411,(R u62 Z2339 62),Z3386⟩,⟨(R u1 Z821 1),Z1579,Z2619,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,Z1605,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z364 71),Z3959,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1107,Z1868,Z2891⟩,⟨Z570,Z1231,Z2201,Z3237⟩,⟨(R u71 Z746 71),(R Z1497 u125 125),Z2392,Z3488⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,Z958,Z1637,(R u101 Z2742 101)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3984,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1146 7),(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨Z596,(R (R u26 Z1313 26) u58 58),(R u42 Z2234 42),(R u124 Z3308 124)⟩,⟨Z776,(R u62 Z1516 62),(R Z2434 u103 103),Z3569⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,Z998,(R u42 Z1723 42),Z2811⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4043,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1184,Z2031,(R u124 (R u122 Z3092 122) 124)⟩,⟨Z652,(R (R Z1391 u89 89) u123 123),(R u37 Z2278 37),Z3335⟩,⟨Z799,Z1559,Z2484,Z3615⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3879,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1046 u5 5),Z1819,(R Z2857 u103 103)⟩,⟨⟨Z526,(R (R Z4108 u50 50) u114 114),Z526,Z526⟩,Z1210,(R u57 (R u42 Z2074 42) 57),(R u57 Z3124 57)⟩,⟨(R u7 Z707 7),Z1428,(R u62 Z2343 62),Z3427⟩,⟨(R u65 Z849 65),Z1583,Z2630,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,Z1612,Z2692⟩,⟨⟨(R u71 Z368 71),Z3964,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2904⟩,⟨Z574,(R u57 (R u26 Z1244 26) 57),(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z758,(R u26 Z1501 26),(R Z2406 u39 39),Z3510⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,(R Z968 u67 67),Z1643,(R u62 Z2762 62)⟩,⟨⟨(R u26 Z446 26),(R (R Z3993 u50 50) u114 114),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1161 71),(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨(R Z620 u5 5),Z1359,Z2254,Z3317⟩,⟨Z780,Z1528,Z2442,Z3575⟩⟩,⟨⟨⟨Z247,Z3841,Z247,Z247⟩,Z1003,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2824⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1193,Z2049,(R u124 Z3096 124)⟩,⟨Z682,(R u26 Z1395 26),(R u101 Z2304 101),Z3352⟩,⟨Z803,Z1564,(R u57 Z2499 57),Z3619⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3883,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1054,Z1840,Z2862⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,Z1217,(R u42 Z2135 42),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u7 Z716 7),(R u124 Z1438 124),(R u62 Z2349 62),Z3436⟩,⟨(R u26 Z869 26),Z1588,(R (R Z2644 u113 113) u123 123),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3708,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,Z1594,Z2654⟩,⟨⟨(R u7 Z341 7),Z3940,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1097,Z1850,(R Z2880 u64 64)⟩,⟨⟨Z549,Z4149,Z549,Z549⟩,Z1223,(R (R u42 Z2143 42) u58 58),Z3225⟩,⟨(R u7 Z725 7),Z1469,(R (R Z2380 u106 106) u126 126),Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R Z1629 u64 64),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),(R (R Z3974 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z1905,Z2910⟩,⟨Z579,(R u26 Z1299 26),Z2223,(R u124 Z3295 124)⟩,⟨Z768,(R u62 Z1509 62),Z2415,Z3531⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,Z973,Z1653,Z2783⟩,⟨⟨(R u42 Z455 42),Z4009,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1171 71),(R u101 Z1940 101),(R u57 Z3013 57)⟩,⟨Z631,Z1366,(R u124 Z2259 124),Z3323⟩,⟨Z790,(R (R Z1552 u90 90) u126 126),Z2462,Z3593⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,Z1020,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2841⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,Z1199,Z2055,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z699,(R u26 Z1405 26),(R u42 Z2330 42),Z3382⟩,⟨(R u1 Z814 1),Z1571,Z2615,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3715,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R (R Z915 u90 90) u114 114),Z1600,Z2679⟩,⟨⟨(R u71 Z361 71),Z3953,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,Z1865,(R Z2885 u64 64)⟩,⟨⟨Z567,(R (R Z4157 u50 50) u114 114),Z567,Z567⟩,Z1227,Z2193,(R Z3234 u64 64)⟩,⟨(R u71 Z740 71),(R Z1494 u89 89),Z2385,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,Z1633,(R u37 Z2719 37)⟩,⟨⟨(R u65 Z415 65),Z3980,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨Z593,(R (R u26 Z1310 26) u58 58),Z2228,Z3299⟩,⟨Z773,(R u62 (R u26 Z1513 26) 62),Z2427,Z3564⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,Z994,Z1657,Z2806⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4035,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1177,Z2027,(R u124 (R u122 Z3089 122) 124)⟩,⟨(R Z647 u69 69),Z1384,(R u124 Z2269 124),Z3328⟩,⟨Z796,Z1556,Z2481,Z3611⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3876,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2853 u103 103)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1203,(R Z2060 u103 103),(R u57 Z3117 57)⟩,⟨Z703,Z1425,(R u42 Z2340 42),Z3388⟩,⟨(R u1 Z830 1),Z1580,Z2620,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1606,Z2683⟩,⟨⟨(R u71 Z365 71),Z3960,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,Z1869,Z2892⟩,⟨Z571,Z1233,Z2203,Z3246⟩,⟨(R u71 Z748 71),(R (R Z1498 u89 89) u125 125),Z2394,Z3505⟩⟩,⟨⟨⟨Z155,Z3784,Z155,Z155⟩,Z961,Z1639,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z440,Z3987,Z440,Z440⟩,(R u7 Z1148 7),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨Z597,(R (R u26 Z1314 26) u58 58),(R u42 Z2236 42),(R u124 Z3309 124)⟩,⟨Z777,(R u26 Z1517 26),Z2435,Z3570⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3833,(R Z188 u67 67),(R Z188 u67 67)⟩,Z999,(R u42 Z1727 42),Z2813⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4044 u50 50) u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1187,(R Z2033 u39 39),(R u124 (R u122 Z3093 122) 124)⟩,⟨Z675,(R Z1392 u123 123),(R u37 Z2285 37),Z3337⟩,⟨Z800,Z1560,Z2485,Z3616⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1049 u5 5),Z1822,(R Z2858 u103 103)⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,Z1212,(R u57 Z2076 57),(R u62 Z3166 62)⟩,⟨(R u7 Z710 7),(R u124 Z1429 124),(R u62 Z2345 62),Z3432⟩,⟨(R (R Z859 u89 89) u113 113),Z1584,Z2639,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,Z1614,(R u124 Z2693 124)⟩,⟨⟨(R u71 Z369 71),Z3965,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R u101 Z1891 101),Z2906⟩,⟨Z575,(R u57 (R u26 Z1245 26) 57),(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z761,(R u62 Z1504 62),(R Z2408 u39 39),Z3512⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3791,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z969 u67 67),Z1644,(R u62 Z2767 62)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3994,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1163 71),(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z621 u5 5),Z1362,(R u124 Z2255 124),Z3318⟩,⟨Z782,Z1529,(R Z2456 u64 64),Z3577⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3853,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1015,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2833⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,Z1194,Z2051,(R u124 Z3097 124)⟩,⟨Z684,(R u26 Z1396 26),(R u101 Z2311 101),Z3372⟩,⟨Z804,Z1565,(R u57 Z2503 57),Z3620⟩⟩,⟨⟨⟨Z334,Z3884,Z334,Z334⟩,Z1058,Z1843,Z2863⟩,⟨⟨(R Z540 u67 67),Z4143,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1219,(R (R u42 Z2138 42) u58 58),(R (R u62 Z3182 62) u64 64)⟩,⟨(R u7 Z719 7),(R u124 Z1439 124),Z2359,Z3437⟩,⟨(R u26 Z875 26),Z1589,(R Z2645 u123 123),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1595,Z2657⟩,⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1098,Z1852,(R Z2881 u64 64)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1224,Z2170,Z3231⟩,⟨Z728,Z1470,(R (R Z2381 u106 106) u126 126),Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R Z1630 u64 64),(R u37 Z2708 37)⟩,⟨⟨(R u1 Z395 1),Z3975,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1132 7),(R u37 Z1906 37),Z2911⟩,⟨Z580,(R u26 Z1300 26),(R u42 Z2224 42),(R u124 Z3296 124)⟩,⟨Z770,(R u62 Z1510 62),Z2418,Z3534⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,Z981,Z1654,Z2795⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R (R Z4011 u50 50) u114 114),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u71 Z1172 71),Z1957,(R u57 Z3014 57)⟩,⟨Z635,Z1372,(R u124 Z2266 124),Z3324⟩,⟨Z791,Z1553,Z2468,Z3596⟩⟩,⟨⟨⟨Z289,Z3873,Z289,Z289⟩,Z1021,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2843⟩,⟨⟨(R Z514 u3 3),(R (R Z4073 u50 50) u114 114),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1200,Z2056,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z700,(R u26 Z1406 26),(R u62 Z2332 62),Z3384⟩,⟨(R u1 Z817 1),Z1572,Z2616,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,(R (R Z916 u90 90) u114 114),Z1603,Z2680⟩,⟨⟨(R u71 Z362 71),(R (R Z3954 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1104,Z1866,Z2886⟩,⟨⟨Z568,Z4158,Z568,Z568⟩,Z1228,Z2194,(R Z3235 u64 64)⟩,⟨(R u71 Z742 71),(R (R Z1495 u89 89) u125 125),Z2388,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,Z1634,Z2722⟩,⟨⟨(R u65 Z418 65),Z3982,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),(R u37 Z1912 37),(R u57 Z2922 57)⟩,⟨Z594,(R (R u26 Z1311 26) u58 58),Z2230,Z3300⟩,⟨Z774,Z1514,(R Z2430 u103 103),Z3566⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,Z995,Z1658,Z2808⟩,⟨⟨Z467,Z4038,Z467,Z467⟩,Z1182,Z2028,(R u124 (R u122 Z3090 122) 124)⟩,⟨(R Z649 u69 69),(R (R Z1389 u89 89) u123 123),(R Z2271 u106 106),Z3331⟩,⟨Z797,Z1557,Z2482,Z3613⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3877,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1034,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2855 u103 103)⟩,⟨⟨Z523,Z4106,Z523,Z523⟩,Z1205,(R u57 (R u42 Z2067 42) 57),(R u57 Z3118 57)⟩,⟨Z704,Z1426,(R u62 (R u42 Z2341 42) 62),Z3390⟩,⟨(R u65 Z840 65),Z1581,Z2626,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,Z922,Z1607,(R u124 Z2690 124)⟩,⟨⟨(R u71 Z366 71),Z3961,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1120,Z1870,Z2894⟩,⟨Z572,(R u57 (R u26 Z1239 26) 57),Z2205,Z3247⟩,⟨(R u71 Z749 71),(R (R Z1499 u89 89) u125 125),Z2401,Z3508⟩⟩,⟨⟨⟨Z158,Z3786,Z158,Z158⟩,(R Z964 u67 67),Z1641,Z2753⟩,⟨⟨(R u26 Z443 26),Z3991,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨Z598,Z1341,(R u42 Z2238 42),Z3310⟩,⟨Z778,(R u62 (R u26 Z1518 26) 62),Z2439,Z3572⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3835,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1000,(R (R Z1735 u33 33) u50 50),Z2815⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4045,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1189,(R Z2034 u39 39),(R u124 (R u122 Z3094 122) 124)⟩,⟨Z678,(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),Z3339⟩,⟨Z801,Z1562,Z2486,Z3617⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,Z1830,Z2859⟩,⟨⟨Z531,Z4140,Z531,Z531⟩,Z1213,(R u42 Z2124 42),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R u7 Z713 7),(R u124 Z1430 124),(R u62 (R u42 Z2346 42) 62),Z3433⟩,⟨Z864,Z1585,(R (R Z2641 u113 113) u123 123),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3753,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,Z1617,(R Z2696 u114 114)⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1126,(R u101 Z1892 101),Z2907⟩,⟨Z576,(R u57 Z1248 57),(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z762,(R u26 Z1505 26),Z2409,Z3515⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3792,(R Z164 u3 3),(R Z164 u3 3)⟩,Z970,Z1649,(R u62 Z2768 62)⟩,⟨⟨(R u26 Z452 26),Z3995,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1165 71),(R u101 Z1937 101),(R u57 Z3010 57)⟩,⟨(R Z625 u5 5),Z1363,Z2256,Z3319⟩,⟨Z785,Z1534,(R Z2458 u64 64),Z3578⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1017,Z1765,Z2834⟩,⟨⟨Z497,(R (R Z4059 u50 50) u114 114),Z497,Z497⟩,Z1195,Z2052,(R u124 Z3098 124)⟩,⟨Z687,(R u26 Z1397 26),(R u101 Z2317 101),Z3373⟩,⟨Z806,Z1566,(R (R Z2511 u33 33) u50 50),Z3632⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3885,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),Z1844,Z2869⟩,⟨⟨(R Z541 u67 67),Z4146,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1220,(R (R u42 Z2140 42) u58 58),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u7 Z720 7),(R u124 Z1440 124),Z2370,Z3439⟩,⟨(R u26 Z878 26),Z1590,(R (R Z2646 u113 113) u123 123),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076753 ok2076753)
