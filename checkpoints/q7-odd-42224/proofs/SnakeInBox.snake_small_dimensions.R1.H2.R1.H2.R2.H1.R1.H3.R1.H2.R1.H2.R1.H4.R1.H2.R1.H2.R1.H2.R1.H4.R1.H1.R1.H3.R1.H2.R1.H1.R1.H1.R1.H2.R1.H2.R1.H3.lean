import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (lf 96218610196643) (lf 106115691421873) (lf 8255266859)) (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 14832738501) (lf 141303419363565)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 794697) (lf 1157564758318907584)) (node (node (lf 53330676293663) (lf 125357748158536) (lf 53330676293663) (lf 53330676293663)) (lf 103916399599773) (lf 140202833862815) (lf 3522861))) (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101716168335525) (lf 9445602264933595480224) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 123709085556937) (lf 203417839091762)) (node (node (lf 10478164982626875818004) (lf 105565330604086) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1396146124410372118) (lf 1810525) (lf 3514795)) (node (node (lf 123705863938201) (lf 16913129596) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 123709890896033) (lf 3522871))) (node (node (node (lf 900812294115631238) (lf 10470088732) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664867) (lf 127008023060679) (lf 132507057627309)) (node (node (lf 47832447000599) (lf 138548935098396) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 6241820755) (lf 139104127525053)) (node (node (lf 121508719730837) (lf 12482895930) (lf 121508719730837) (lf 121508719730837)) (lf 106115288703129) (lf 139103322218715) (lf 3326231)) (node (node (lf 11476967587) (lf 131956428636256) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 7315693637) (lf 3162443))) (node (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 59926672416805) (lf 745539) (lf 132507192090855)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607889) (lf 122609976533143) (lf 140754602934462)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 8265136760400524181660) (lf 3178789)) (node (lf 99517145063587) (lf 140200551866527) (lf 6913040425) (lf 3342681)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 106115691323553) (lf 1958123)) (node (node (lf 11879456905) (lf 102264782405656) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 14832738445) (lf 132507191877809)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 1794139) (lf 3219847)) (node (node (lf 35736342700049) (lf 139651399532616) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138589) (lf 9371950412022486253726) (lf 3260721))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 680003) (lf 110016824881924623630434348)) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 132505178579089) (lf 8389615675)) (node (node (lf 103914654638235) (lf 13893025846) (lf 103914654638235) (lf 103914654638235)) (lf 104465954168998) (lf 68725987057749) (lf 3211535)) (node (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (lf 35738356244535) (lf 1153045214564941984) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 114912455614661) (lf 139104127393965)) (node (node (lf 84023517546408279781031942) (lf 102265856147496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783081) (lf 12544200348022960848916) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495992472) (lf 139103053766813) (lf 3244315)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 15906676933) (lf 3293515))) (node (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 1794253) (lf 132507192058031)) (node (node (lf 101715631349911) (lf 102266124582956) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 14430027926) (lf 141304359002337)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 9298167940976408625308) (lf 3227943)) (node (lf 125906229436579) (lf 9371810785588751548590) (lf 843817) (lf 3244383)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 106115557105825) (lf 68726792478821)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 778319) (lf 1153054011731837104)) (node (node (lf 102265185861787) (lf 117659824472116) (lf 102265185861787) (lf 102265185861787)) (lf 103366442524820) (lf 6376087635) (lf 3293443)) (node (node (lf 88521357631641) (lf 14362992726) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472861) (lf 6510321697) (lf 3424565))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 828759099802173576) (lf 97926681115941660810297348) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 132506252353681) (lf 8255135803)) (node (node (lf 121506572230805) (lf 125356540198966) (lf 121506572230805) (lf 121506572230805)) (lf 104465886920854) (lf 68725987057693) (lf 3326223)) (node (node (lf 7084274890716363292816) (lf 123159664394326) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356211759) (lf 1892581) (lf 3408193))) (node (node (node (lf 112161730035853) (lf 12214919222) (lf 112161730035853) (lf 112161730035853)) (lf 129205167022243) (lf 114362699792580) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 11274936360) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 14765695124) (lf 1720444884832075870)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 139103322218701) (lf 3391773)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 7449927719) (lf 3211601))) (node (node (node (lf 3288473613) (lf 15435874311) (lf 3288473613) (lf 3288473613)) (lf 130303739125901) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 720660063086346376) (lf 13892943916) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 5839167513) (lf 141304358772929)) (node (node (lf 14966579355) (lf 15435874371) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 69825364451415) (lf 3408169)) (node (lf 125906229502117) (lf 1581121) (lf 827433) (lf 3342687)))) (node (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (lf 2751782949) (lf 141300197630113) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 1827023) (lf 1153054011597390000)) (node (node (lf 51129505521691) (lf 131953475846196) (lf 51129505521691) (lf 51129505521691)) (lf 30239992635415) (lf 14967087323) (lf 3416479)) (node (node (lf 123705863954585) (lf 15302516836) (lf 123705863954585) (lf 123705863954585)) (lf 139100905906333) (lf 141302345490653) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 125908377247941) (lf 132507057823949)) (node (node (lf 116560313385109) (lf 123155772080156) (lf 116560313385109) (lf 116560313385109)) (lf 62125695672337) (lf 5839167571) (lf 208915598884972)) (node (node (lf 103914654638229) (lf 139650191573046) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 68725718491165) (lf 3211543)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 69823350956063) (lf 1892515) (lf 3522881))) (node (node (node (lf 385031) (lf 13422362631) (lf 385031) (lf 385031)) (lf 26941055131685) (lf 114362699792520) (lf 69826572574767)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 1761367) (lf 141304358756543)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957909034) (lf 121510330736797) (lf 3522845)) (node (lf 55528894341157) (lf 105015911309487) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 3288604689) (lf 16912449543) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486564) (lf 100344827939109294114897932) (lf 7584211053)) (node (node (lf 828750302635262088) (lf 125355869110316) (lf 828750302635262088) (lf 828750302635262088)) (lf 29140480991253) (lf 794709) (lf 141303419248833)) (node (node (lf 8191210140627843104918) (lf 13893173320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 140202833862875) (lf 3375405)) (node (lf 56628540137507) (lf 175926223028256) (lf 1925227) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 106115691421857) (lf 16040960235)) (node (node (lf 11879456909) (lf 94568200896536) (lf 11879456909) (lf 11879456909)) (lf 3288719403) (lf 15906480325) (lf 132507192107217)) (node (node (lf 10404224882845128286226) (lf 100067638165556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 794649) (lf 3162371)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 140202699612375) (lf 3178801))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 101716705222823) (lf 9445602264933327044768) (lf 59930162339885)) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 132505178579145) (lf 8523849851)) (node (node (lf 10478164980977407000588) (lf 12214362166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1396149973036613654) (lf 68725987057755) (lf 3547567)) (node (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 9298010295745849426076) (lf 141302345474209) (lf 3359035))) (node (node (node (lf 1155085) (lf 11274616839) (lf 1155085) (lf 1155085)) (lf 102816082665643) (lf 1035941177416278150) (lf 139104127590605)) (node (node (lf 47832446984211) (lf 94569274638376) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 5704933397) (lf 140754468831452)) (node (node (lf 121508719730829) (lf 13893058618) (lf 121508719730829) (lf 121508719730829)) (lf 101716973658265) (lf 123709890977949) (lf 3522841)) (node (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 7315693605) (lf 3195211))) (node (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 11068262641749675245580) (lf 876635) (lf 140203907735787)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320592) (lf 14899929286) (lf 1153061708313116862)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 9298167940976811344028) (lf 3195173)) (node (lf 125905424130211) (lf 140200551833775) (lf 925799) (lf 3178845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 141300197744817) (lf 16040943787)) (node (node (lf 11879587985) (lf 105563317338136) (lf 11879587985) (lf 11879587985)) (lf 3154468903) (lf 15906480269) (lf 141303419347121)) (node (node (lf 120407194837147) (lf 12080242740) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 6376104027) (lf 3227907)) (node (node (lf 53330676293657) (lf 14227767375) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 1843297) (lf 3309873))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 828759099802173604) (lf 1613893) (lf 132507057873125)) (node (node (lf 46732801122309) (lf 100066027552796) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622125) (lf 132506252353737) (lf 8523833451)) (node (node (lf 121506840682651) (lf 116560447045686) (lf 121506840682651) (lf 121506840682651)) (lf 104465954168982) (lf 53332555767837) (lf 3244303)) (node (node (lf 123705863905425) (lf 131955623329876) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244527) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 12080021511) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 110514274869385) (lf 9298240007368016167116)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 121510330671253) (lf 139104060407996)) (node (node (lf 8117414157133615939724) (lf 125356808634426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 833265998702641304) (lf 123709890928845) (lf 3277083)) (node (node (lf 29139809902627) (lf 138553766936676) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 927837191354318982) (lf 15033491552) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292621) (lf 1925325) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 105564659515436) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 122060220711062) (lf 141304359002305)) (node (node (lf 14966595743) (lf 14227767363) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 1826911) (lf 3260711)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 925797) (lf 3277151)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 141300197728433) (lf 68726792478765)) (node (node (lf 1543675923) (lf 13892780056) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 909391) (lf 1085498367919390896)) (node (node (lf 119857371906203) (lf 123157382692916) (lf 119857371906203) (lf 119857371906203)) (lf 101167217803412) (lf 6376087579) (lf 3318163)) (node (node (lf 106113677910173) (lf 15033172047) (lf 106113677910173) (lf 106113677910173)) (lf 103915996946589) (lf 6510223393) (lf 3473717))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (lf 828759099802157192) (lf 117111747322053) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 13892812828) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 121506572230797) (lf 126456051843126) (lf 121506572230797) (lf 121506572230797)) (lf 106115288719541) (lf 68725718556749) (lf 3490065)) (node (node (lf 8264866511433774596240) (lf 125358687682646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211743) (lf 1925349) (lf 3440961))) (node (node (node (lf 253969) (lf 12482723847) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 936859236700815496) (lf 9298240007367613317292)) (node (node (lf 819742003801809030) (lf 13892911144) (lf 819742003801809030) (lf 819742003801809030)) (lf 132503030833321) (lf 14295793812) (lf 1720444884832075838)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 34638576050203) (lf 123709890863261) (lf 3440925)) (node (node (lf 29139809902597) (lf 139653412798566) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117047) (lf 1612349146650951718) (lf 3195219))) (node (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (lf 130304812884133) (lf 128657491869900) (lf 9372026984762365821102)) (node (node (lf 828750302635278484) (lf 116559775957036) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 794711) (lf 141304224686305)) (node (node (lf 12819095703) (lf 16107044931) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 69825364418591) (lf 3162411)) (node (lf 1026919682631049378) (lf 35738356162593) (lf 925769) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (lf 3288670247) (lf 7121298999747529801888) (lf 68727060930605)) (node (node (lf 29139004465171) (lf 125354526933016) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 1958095) (lf 1007699)) (node (node (lf 51129237069845) (lf 138550545711156) (lf 51129237069845) (lf 51129237069845)) (lf 34638307581975) (lf 14832853147) (lf 3449251)) (node (node (lf 123708011454623) (lf 15435874383) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 123710025212065) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 125358017413317) (lf 132507057823917)) (node (node (lf 116560313417877) (lf 125354795368476) (lf 116560313417877) (lf 116560313417877)) (lf 35737416572945) (lf 6107603027) (lf 208915598884956)) (node (node (lf 121506840682637) (lf 105565599039546) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719513) (lf 105181121531399715726983244) (lf 3227927)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 1925283) (lf 3547567))) (node (node (node (lf 385055) (lf 13422878792) (lf 385055) (lf 385055)) (lf 59926672416811) (lf 114362699776136) (lf 69826438324327)) (node (node (lf 1677910037) (lf 125355600674856) (lf 1677910037) (lf 1677910037)) (lf 106114751733905) (lf 5839151127) (lf 140203773386943)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957909018) (lf 139103053717661) (lf 3178785)) (node (lf 55528894275589) (lf 105015911309471) (lf 130857387475110) (lf 3490133))) (node (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 14027432133) (lf 7584210993)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 6510256153) (lf 1157564759124345056)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 123710025195679) (lf 3391789)) (node (lf 56628540203047) (lf 1441187619047604256) (lf 7449976939) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 127004935774371) (lf 106115691389105) (lf 1941739)) (node (node (lf 14026940557) (lf 98966247473176) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 13758931085) (lf 132507192107185)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347742228) (lf 598041) (lf 3187075)) (node (node (lf 35736342732817) (lf 131954818023496) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3211569))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 9445602263833815416992) (lf 68726792233005)) (node (node (lf 29139004465157) (lf 92369446043676) (lf 29139004465157) (lf 29139004465157)) (lf 16040583343) (lf 132506252353741) (lf 8389615723)) (node (node (lf 10478164982626875768844) (lf 109963377180726) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015642742935) (lf 68725718605909) (lf 3383707)) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 9298023808193998979228) (lf 1153045214564942032) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 11275395112) (lf 24740957921293) (lf 24740957921293)) (lf 129204361732267) (lf 1035945575865442438) (lf 139104127590573)) (node (node (lf 84022336846697872777953286) (lf 98967321215016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783085) (lf 6241820693) (lf 140754468831420)) (node (node (lf 6936696433977169445004) (lf 116560715481146) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288604825) (lf 139103053766869) (lf 3162395)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 96111964126363120197550110) (lf 6778560549) (lf 3244363))) (node (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 11068532859376786292772) (lf 12175328519692063703106) (lf 132507192090799)) (node (node (lf 101715094462613) (lf 98967589650476) (lf 101715094462613) (lf 101715094462613)) (lf 3691421747) (lf 122060220711062) (lf 140203706269886)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 9298167940976811278492) (lf 3227941)) (node (lf 99517413499043) (lf 140200551833759) (lf 7584145449) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 106115557171361) (lf 1941613)) (node (node (lf 14027071633) (lf 10201096216) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 8707854109071898083468) (lf 132507057660081)) (node (node (lf 120409073885339) (lf 13893009460) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 6241869907) (lf 3252619)) (node (node (lf 53330676293649) (lf 14228774996) (lf 53330676293649) (lf 53330676293649)) (lf 106115557073053) (lf 6510338141) (lf 3375413))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 792726454291169416) (lf 46734412128261) (lf 139104396091627)) (node (node (lf 83418980732527781374738436) (lf 102265050841116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688749) (lf 123709085524113) (lf 8523833435)) (node (node (lf 86322065875085) (lf 117659958689846) (lf 86322065875085) (lf 86322065875085)) (lf 101167352037526) (lf 68725987057741) (lf 3260687)) (node (node (lf 123708011454617) (lf 138552693194836) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 112160656195725) (lf 12080701492) (lf 112160656195725) (lf 112160656195725)) (lf 102816082649251) (lf 114912455614601) (lf 9298240007368016167084)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 14765695172) (lf 1153060608667254972)) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864792845495894168) (lf 139103322218709) (lf 3326235)) (node (node (lf 29140078338083) (lf 139653278580836) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117051) (lf 129757741613220) (lf 3457357))) (node (node (node (lf 1187857) (lf 15301640199) (lf 1187857) (lf 1187857)) (lf 95119232770189) (lf 1794255) (lf 140203773485287)) (node (node (lf 101715631349909) (lf 109962706092076) (lf 101715631349909) (lf 101715631349909)) (lf 3959873587) (lf 122060220711062) (lf 141304358904033)) (node (node (lf 10671579287) (lf 14362001475) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 69825498701911) (lf 3309863)) (node (lf 125905692598437) (lf 9371810785588483047582) (lf 7584129065) (lf 3293535)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 106115288670369) (lf 68727060930661)) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 1712335) (lf 9445818464107209818288)) (node (node (lf 119859250970779) (lf 125356405981236) (lf 119859250970779) (lf 119859250970779)) (lf 103366241058964) (lf 6107586587) (lf 3326211)) (node (node (lf 123705863954589) (lf 15034081376) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3506485))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 22541129293829) (lf 22541129293829)) (lf 1400875) (lf 125907840344261) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 8855378520966094717072) (lf 68727732019293)) (node (node (lf 121508719730843) (lf 131953610063926) (lf 121508719730843) (lf 121508719730843)) (lf 101717107974313) (lf 51132995575837) (lf 3227925)) (node (node (lf 8265006124671624773776) (lf 126458199326806) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 1876131) (lf 3473729))) (node (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 936859236700815496) (lf 1957999)) (node (node (lf 963857191877664902) (lf 116559507521576) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751766673) (lf 120960574849172) (lf 1720444884831944766)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 67623924883483) (lf 139103322218653) (lf 3473693)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 16040911047) (lf 3342675))) (node (node (node (lf 3288473609) (lf 16107044871) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 828746454143238280) (lf 117659287601196) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 712777) (lf 141304224686273)) (node (node (lf 14966579351) (lf 16912449603) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3195179)) (node (lf 1368103) (lf 1441187619047604256) (lf 925737) (lf 3490145)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 9445602264933595545776) (lf 62129722466349)) (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 1712209) (lf 1007667)) (node (node (lf 51129237069837) (lf 139650057355316) (lf 51129237069837) (lf 51129237069837)) (lf 1396149973036711974) (lf 14967070875) (lf 3482023)) (node (node (lf 88521223381137) (lf 16107044943) (lf 88521223381137) (lf 88521223381137)) (lf 9298023808194401697964) (lf 141302345490641) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 10200743943) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 125358554316997) (lf 139104396091597)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 102157552558725185994768402) (lf 1711436586065690716)) (node (node (lf 121508719763613) (lf 12482797626) (lf 121508719763613) (lf 121508719763613)) (lf 101717107875993) (lf 105180088500219139439820828) (lf 3277079)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 128658297356450) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 1105999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403964965) (lf 745549) (lf 69826438291503)) (node (node (lf 2214797335) (lf 126455112319016) (lf 2214797335) (lf 2214797335)) (lf 132504104607913) (lf 6376054807) (lf 140754603065566)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 11585104751532957843482) (lf 139103053652125) (lf 3277089)) (node (lf 88255274378863047984037892) (lf 140200551866551) (lf 7584145509) (lf 3211609))) (node (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 14832771277) (lf 7584194609)) (node (node (lf 32437673631771) (lf 131952938975276) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856932) (lf 696393) (lf 1157564759124345024)) (node (node (lf 35736342749213) (lf 117661166649416) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 140202833862871) (lf 3440941)) (node (lf 88858040197222780681601030) (lf 1441187619047604256) (lf 7315742763) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (lf 100617059377319) (lf 141300197744825) (lf 15906726059)) (node (node (lf 10805715081) (lf 100065759117336) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 15906611405) (lf 141303419363537)) (node (node (lf 10404369013426501148690) (lf 105565196386356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447589) (lf 12691792315561036808216) (lf 3195139)) (node (node (lf 53330676293661) (lf 138551887888456) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 9371954918371161129118) (lf 3244337))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 101716168335497) (lf 565315) (lf 110016382146554406048989228)) (node (node (lf 46731190509573) (lf 94568469331996) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715651750) (lf 123709085556881) (lf 8389615707)) (node (node (lf 88521223397517) (lf 12214460470) (lf 88521223397517) (lf 88521223397517)) (lf 855785096552431766) (lf 68725718605853) (lf 3162383)) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 1013431976714698912) (lf 3440955))) (node (node (node (lf 24740957888517) (lf 11543085063) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 1646665) (lf 130307497500845)) (node (node (lf 84023517438318590189256710) (lf 100066832859176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849709) (lf 5704818709) (lf 140754468700348)) (node (node (lf 8117288054694580748428) (lf 117660227125306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 864792845495992488) (lf 121510733455517) (lf 3195163)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 106115691405495) (lf 1603340847750348836) (lf 3260747))) (node (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 11068532859376786292748) (lf 1695949) (lf 140203907735783)) (node (node (lf 88520954929289) (lf 100067101294636) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 14899929238) (lf 141304359002353)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 9298154428528259072156) (lf 3211559)) (node (lf 125905692565667) (lf 7084410014100092207262) (lf 843849) (lf 3211615)))) (node (node (node (node (lf 1327238) (lf 3408241) (lf 1327238) (lf 1327238)) (lf 127005875298467) (lf 141300197728441) (lf 68727060930667)) (node (node (lf 14027202705) (lf 109961363914776) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 663631) (lf 1153054011731837136)) (node (node (lf 120409073901723) (lf 116560312827956) (lf 120409073901723) (lf 120409073901723)) (lf 103366442524836) (lf 6241869851) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 14362001487) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472877) (lf 6510338081) (lf 3391797))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 828755251310133384) (lf 97926090784102505085681668) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 132505178546321) (lf 8523833403)) (node (node (lf 103914386186389) (lf 123157516910646) (lf 103914386186389) (lf 103914386186389)) (lf 855785096552431766) (lf 53332555702301) (lf 3293455)) (node (node (lf 123708011454609) (lf 139652204838996) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956091) (lf 1153045214430625952) (lf 3375425))) (node (node (node (lf 112161729937549) (lf 12214255623) (lf 112161729937549) (lf 112161729937549)) (lf 129205167055019) (lf 114912455598217) (lf 8855504637150434525356)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 120960574849172) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 131953878499386) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864792845361676440) (lf 123709890928797) (lf 3375389)) (node (node (lf 55528894275619) (lf 131956831289446) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 1892455) (lf 3490125))) (node (node (node (lf 2214731789) (lf 15301927012) (lf 2214731789) (lf 2214731789)) (lf 130303739125925) (lf 1925327) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 11543371820) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 712789) (lf 141304358904001)) (node (node (lf 12819095707) (lf 15301640259) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 69825498701855) (lf 3326247)) (node (lf 125906229469349) (lf 9371806279240076607646) (lf 827465) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 141300197695665) (lf 62129722662957)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1695943) (lf 1153054011731607728)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 8255135771) (lf 3350935)) (node (node (lf 106113677910169) (lf 15301640271) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 123710025212113) (lf 3522869))) (node (node (node (lf 40133315338245) (lf 3408255) (lf 40133315338245) (lf 40133315338245)) (lf 32438747504683) (lf 125908377215173) (lf 139104396091621)) (node (node (lf 98966516727957) (lf 117658213859356) (lf 98966516727957) (lf 98966516727957)) (lf 62126769446957) (lf 8855446076609906966672) (lf 1711436586065690716)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (lf 101717107974297) (lf 68725718556701) (lf 3162391)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 1925351) (lf 3506497))) (node (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (lf 1417261) (lf 110514207752328) (lf 69826572574823)) (node (node (lf 963870386419851398) (lf 117659019165736) (lf 963870386419851398) (lf 963870386419851398)) (lf 132504104607917) (lf 120960574849172) (lf 1720444884026638398)) (node (node (lf 4228128799) (lf 13893107776) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 139103053717709) (lf 3490077)) (node (node (lf 29140078338053) (lf 139654083887216) (lf 29140078338053) (lf 29140078338053)) (lf 140200686117023) (lf 15503777959) (lf 3391829))) (node (node (node (lf 5435957257) (lf 16107233392) (lf 5435957257) (lf 5435957257)) (lf 6936768500368374268044) (lf 7315496973) (lf 1974385)) (node (node (lf 828750302635278472) (lf 123156845821996) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 712729) (lf 141304224555201)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 123710025195735) (lf 3309867)) (node (lf 56628540153895) (lf 175926223028272) (lf 598057) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 9445602264933595545760) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 131951596797976) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 101553901350691461298487368) (lf 679987)) (node (node (lf 10477894764999764770828) (lf 102266795671606) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1396149973036711958) (lf 122060556427418) (lf 3490053)) (node (node (lf 106113677893785) (lf 16107823216) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 141302345474257) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 10201653272) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318601250) (lf 1630279) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446929) (lf 1744981) (lf 208915598770268)) (node (node (lf 121506572181645) (lf 109963645616186) (lf 121506572181645) (lf 121506572181645)) (lf 106115288703145) (lf 123709890978005) (lf 3293463)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1876069) (lf 3342661))) (node (node (node (lf 1187975) (lf 1695879) (lf 1187975) (lf 1187975)) (lf 26941055082509) (lf 876621) (lf 110620845065368920025317422)) (node (node (lf 2214797333) (lf 131952670539816) (lf 2214797333) (lf 2214797333)) (lf 132503030800529) (lf 52232641470487) (lf 140754603065534)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 11585104749883086422042) (lf 9298167940976811344076) (lf 3293473)) (node (lf 95119098552483) (lf 140200551866543) (lf 843877) (lf 3227993))) (node (node (node (lf 82209907429036952849055752) (lf 85772107743256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709974640019669132) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 32437539397651) (lf 138550008840236) (lf 32437539397651) (lf 32437539397651)) (lf 169328347856916) (lf 696345) (lf 1157564759124213952)) (node (node (lf 35736342749209) (lf 123158724870216) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 123710025162911) (lf 3457325)) (node (lf 88859811084653856798556166) (lf 175926222913568) (lf 7449960491) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c46588c311b62204462838715822a323a7cabb0e9e1f061a18345120d1d3e1188617120e0b3c472461789f22b4a29dc83f110a0cfc542452f80aa00143ba8ab315610d5605e81f500a60154019803503fa0c6c18c800100061d3c063852f00ea01cc01b8057002a004c0088031000e00141aa83f50f621c643a8877b0f1e049413482fb0a1e17f455884650e121f043b3870503fe1f8c2ef860d09de14ec447889511362204442843703de173229dc5cf09b214ec298861b0c2e234c42288cf11b22b7446f461795ce0d0c30b4ae7921a213457389088c2f2ba430b822e95d32b0c486884d15cf244c56e8918955f12ac22c453b89e614ea30bc90903de260226dc9f512290d560298055006600d40fe83190002000c3a780c700ea01cc02b80150026004400380050c2e0bec557878d0f8e1f24392870f0e26205c3a587771566041c1aa84db0d412b96431898d00d52b8e37c8ae1895616ba56ec4ab088a1162564c857001d185e05e81f500a60154019803503fa0c6c18c800100061d3c063852f09b201d40398037002a004c00b80110062001430b850f15621c243b381ff0b9e2b7457085dd15912b8655d8ac5121a21344848915121e111456fc43708ad2b7600080530066000c3a78adb89de031a56cc2690b8e1df43fdc81f0ff52b560f7830e95a72b045678abd15a32ae407b4acf8c3a03da30bc4d9024a1d4c3aa871b0e3a1f643bf826915a22b4c30b8ac9959e2b545644ad787162a1256acac1157e23544ac8ac713552b4e55d8ac5121a21344848915121e10dc22b85b108892b4625c84c88c3b257c0d689bc8a5f01d4039803500660054009801100621f4c38c87b107ea14bc17d87910e361d4c3be861c8fa71d443bd861d824a11d4134452f8c3a09a43bf871d0eaa0494290852f0a6a14e43e988a11116226444286f715970e2c36347d395961f4a567c88b1102221444f833f158d2b2e5608a59957e26943bc89588fa7241c4628913068a1de60d680f68c471bdc2d7461d8c4618742778aca8e9f014c02a8033006a07f418c807500e6015c00a80130022001c002800300021ce439e87090e1e1d1c3ba87c30fa61dac0ff8aaf1566041c558835500a60154019803503fa0c6c0fa80bd00ea01cc00a8013002200c43bc81250e9e1d443aa87250e321c7441987b10efe0fd413486230c3a296427c8aca94b307d452c8acd8ba21b4a565cabb158a2b2252cc5cf017a2aec5648ac1158a13bc07b8ab9046208bc0f7895f0832296255cc8cb035a236252cca5915712b2648388c512320d14563c2dd04612b165608ac3957e269c55e88d495830d041a188ca8ef3014c02a8033006a07f418c8075002a0044003800308ea14d413487790e4a205c35084db09792afe05980f49577222c44d8881110a0cfc55d4a59893627244af886f11b627343358a58957b0d0c55dc1ef045d2ad655a890e957326f44e689b30afa1b7255bc2dd0d2d2ad626884cd016610dc48a4ab388c6040411f4ab18f861d1c02b8053000e000c083823b08c92abe17d87910e361d4c3be812504d211d428785fd08c907f60028003000203140fe873d10121daa39bc8210e6d2ab641986d2955705c40894aa9890210ea553c1c3061d2a960df800e95470ef436a4aa18b6a260254fc05d08ca1ca441187c2953b11c42b24a9b86520cb40b980d495330fe451a831e952f153c2684a958ab61b1a549ca4107fd1fd63fb87f49523209c41487f2951f1ec41ff4a8d83e20c3a53dca7b10652a2e0598a898a9a13423d0c7230f412a1e41a8832950b27d41874a8382da034a540c10d0a3d29fe41c8a7d903e1e7253dc8350f5d021631d82d90502021434c4a798aa6150c2394a7789ee25f253ac7230f2d29ce30686b894e31a8435d881714df20d44124a6d8a6e1aea535c1c9046529a60d5806a94b30b741a28a6714c229642114a6787a6283a532c48900a1298e40b86a094c30b740cb842294bf04241b54a5d848e003a52dc60d0a421afa398c05d0e2e1cc252cc1a900d5295e0e882fc94ab01240484a5383b20bf2528c1c50425293e0cd81af00d5283e1a28a0e949b0d6435c825b07ed283e1eb82dd00d600e45074a4b89721a82524ca0d1055095617382fe83830a0413e81c104a9291e29f854b08e5291652083f8948720a43d84a418f6228fe4148826947b12c42d54a3b83ca003a51cc33f083928de18e8a358f5e28ce41a879894632604517c85b145b16d400745bd838616f2515ca270ea128a6005805d0e0e208c3944a278e321ec41fa4a2580161c2e386870a94471e4c510c8130ff9287e17382fc943b0b9417f47b98e461ee250dc5410aa211ca50cc06100c60f9a50bc00b08ca1c2c40e87c4942b15343614a138ca228462388566941f08c411981bf0425283638d879094171aa435c4a0989620b7c34b471580161c5c38a4a0790521e3a502c0a905fd280e02e82c10e4e20843c14a0183d60c3a4ffc4b10b5d27f637686e093f706940ca806a93f30e340d3842093ef19ac36f49f583c2003a4f9c20b046127c60e0800e93df15242ae847293db27b4279850112f927b64d884f512fd27ae2798503112d27a64d184f31349279e49985e3126927964df85e31381278e21b84cc93c324b4279892e93bf276c4e389dd8bc627224edc5eb0bbe273a4ecc2b707ed) (ReplayFast.packedGroup 6 0x1ff2591c53102492c8625f80ba963f00d45844b1d817603c258bc63b05ae2c5625586f90d311ff631f86c48c2f185c4628ac1157e2b4446a852b04c61c16092877f10261d5229ac35500a60154019803503fa0c6418d81f5017a01d4039806d002a004c00880310a6a1c1458287fd1106221458b888311362c1c169889f0bc62bd62d8889c8ffb004c00a807300ea014c02a8033006a07f418d8319160a07d401887fd14972c545254ab188821162546c57d09cd292e1178a4b109227d447247fd806207d4009801500e601d40298055006600d40fe831b06322c14546822f06862454558876b8b62245a382c0310022004c00a806d006600d40398075017a07d4029805503fa0c6c18c83550a6a1c1457a888311160b3c583889b06021e4c38e87fd0ed62c6e2f5889e95f70e3c362476b806600dc4478015002e1dac57d88988ed7014c02a8033006a1cf600280030002177c0ff876b0e1e1cf427980c695f712ac37c86990c1a171a57ac0310022004c00a806d006600d403980bd03ea014c02a81fd00ea0c6c18c83550a6a2bec57a834511d6215c00781df163308b42f58b0e962716fc22d843d09061a4c3348b0b8bbe258257ac22f04622bd442b8afd11d52bd616782c9109223c457a4afb80620044009801500da00cc01b803500e602f40fa805300aa07f403a831b06320d5429a870506021e4438d875315f62bbe018806d006e02f45778ab495f3041c561c73910461d1a382c7051106222c58888848e0b2c2c58645358c2e14d4314c3f504c61ec4414877a8c2f0bec13186170f2114d629a888b110a0cfc41f86288a6b14d43828907109a24343e08af88e0b1f0411781e10f8208c42f587050ee70b743a7c877001d1c1642b89f48c2f207c3be45358f8214d4486884d15f2241a29ac61715850d560298055006600d40fe8319063601d40398015002600441aa874f0a6a22043b98b05118a1c140598a2b15cf1484268470586aa1d3c29a8773006a00cc01b88cf108a234c02a85bf00a6005400b8031000a000c00087050b8e17f411e87750e121ce43b380c703fe13642e785dd088a237c22c8457094610f23b9c03500662204461805500a607f418c80150026005c002800114761dcc4624a3b908a28ec573453580aa00d41aa874f00a600cc0fe8319063607d403a8073002a004c018853511062c4c4458b05110a2c5e0f585eb113e0b4c1164b138066220c02a803503ea00540098017006200140008b110ee62212588c2cf03d60cfc114453580aa00d41aa874f00a600cc0fe8319063607d405e807500e6005400980310a6a2c445828b13162b0d0c42688e50bd624641698afd04592c4e3fc8a4b045d2c4602a803503ea00540098017006200140008b0d0ee70c043c9871d0ffa1dca587cb0f059e0b4c4b14b0f91d60b7447e4b0d8f821fe440082cf0452292e0f581df144f21340074801920e2afc4ac47f991ca2afc479453580aa00d41aa874f00a600cc0fe831903ea02f403680150026005c0188005000214d41808b0b0e0a1dce2e385fd047a1dd438487670bbe07fa382c05300aa00cc01a81fd063601d40398a270ff11ad63848739018d18a64fa822e8a6b015401a8053006607f418c80150026005c002800300021e343c987950e4a1c7439088170ffa1f6c2e385fd047a1dcc3ba87050e12200439c8767018e07fc25c8a4b0bba132435a85350c512c2e3e08b0b161a07ac48384f901ee06b44894b0d84520b3c161895710ae01ac27c80f703322572585c7c111d6239442489f511e2212457b82288e9f00d43a788db161321145164af38c8a1b123a7c013002a01cc03a805300aa00cc01a81fd06360c643a78b0506aa07d40188af31106226c44582cf160f07b41164af380260054039807500a60154019803503fa0c6c18c874f160a0d540fa803700da00c45798ab4960b0fd417d8b03940e1ec255acafb156a2bfc0f681e3160321240074aff91f221bc57ec1df001d2ad655a822d045e0d144ab895911d610dc16985cd08b6181432384b7148e1332579c74f06aa014c02a8033006a07f418c831b03ea01d40398037002a004c01883010f1e1e4438c871b0f621d4c1fa8af315f725544c088ed068a0b3c0f6822895e702f4036803115df2bbc57981ed11d62124478834515f308c457bc2c915eb01ac0cb80f695e7257c1a284f9159d2bbe07d807300da004c0088031156a08b4117834512ae215c47582c300d62bbc0924af18e72208c3ba4aef92ae148429b852b12ca257432285cd0b6610d42398ae98af6147a55ac95f11f20d14574474f86aa014c02a8033006a07f418d81f5017a01d4039803700260044018874f156a233c46a88db11022314576c4370166134a55acab515d7226c562c83f14592ad65628a2b0a422ad4484897b06862afa55acab515870d0c5614ac58f822b14546890711ca2ba6167822895cf232c5608add870e0c3a3a7c4ef0e9d2aee1ca830e945728ac0924a4394861d423a7c35500a60154019803503fa0c6c0fa80bd00ea01cc0098011006200140018001018e1cf4387876b03fe1d3c1fa87b10e321d4409285210a6e2b7455888c311b6231455d88e095bb220c44d888511422aee1ca8ab38c8a1b2a558ca8d045e08b41a188e50bc60b4c48c4a8d951a24540f688e4951b2af40f588f88e9f)) (q (ReplayFast.packedGroup 6 0x8841a188e5121a28b448a852f122617ac48c84ab16b6116c0358b5916612d6e2f5891905962d6c547c719151d2d6e3bd82690bbe183448b86690d252d660cc80f109960ffc2d787b10dda1bcc38c891d1236209c5abc6a316ab188435c452f80ea01cc0198053002a004c0088003000214ba598c221068623940fe890f0fa701d4039803300a600540098011000600045984221817a00c407b81fd006201b405e822108aa23942df8629121a1f4c0cc806b05962bda3e9c07500e600cc0298015002600440018001122614be1ff87b10e321dec3e982630a5e1ad627986b496a7003c5a8c2051693177c48b44558b7e2afc22a80f713ea003c117820116922d3e0cc806a9693003c1028b4909f22d2e2ef89a89693177c4df4221817a01b40188221168b28b448a4b3187fe1ec438c877b0fa6098c27786b50a5d088655f8221163728b44cc89a709f226f407b819909b601ac14a822e956b14dc295c6a90d750c66264869b0d7509be55f8a3a844308c401689f5046507f6019831911162cc416780310022004c00a806d00e601d405e80fb03fa2ad4449883f16920ce444382e5167a1e343c887250e361e643a9831d074e14ac0f682211136177c44e85eb113e09bc0358b4f169509be5a286690d2209bc153452b80660c644458b490672221c0fe80310022004c00a806d00e601d405e80fb156a0b9459e878d0e4a1e6418e83a70f221c6c3a98b31059e224c41f822d0a56226c2ef889d041201ac5a78b4b16352d3e1d3838f06ea1034450888902f22c8c1de88990b02228a5a5cb450842066c44c8b230ffa2282295c03100660c644458b31059e08b45a48037067220fc447852b112a10dc2e6863b0b6a16c444f8b4b042514ae01880330632222c59882cf045a2d2419c888703fa0044009801500da00dc03a80bd01f62ad41728b3d0f1a1c943cc831d074e224c41f888f0a56226458b889f169601ac0cd81790afe2d362778896969708242f1889c969300cc18c888b16620b3c0188b47907e2a961188aa504652d1637c86f511322c8c4504b318062004400a803300ea0c6455a853511052ad64458ab511092c660f58adc956b0cfc55a833f107e2a141c583731142222435489f504660b7444f861b105b09a441686b8956b220c518c2cf03d608ca18cc03100da0c64598803710ae095c518800f03be071c58c8ab49683077c1618201045928c60188013002a01b405e80fb06322cc40fe8b43067a24843e082e5167a1e343928799063a0e9c42b895709f22574518806b033205e42bf8aef89de256a518c0310022005c009801500da01cc18c8b3116861f0408b82c315de08845a0829b12be28c429b89650c8a09ec2e68b13890a0132577c319058600dc5988955002600c400a8b430f820cf44908b3d09f2257425f87910e361d4c12b8aef0bd6258c2558b129687215c516800f12be077c117820516152d061048b0a967f08041144b3d85ca0c02588c2cf162207ac1c38b39038a003a598c31900622cc259dc3d30dbd2cde101800e966b13e4435445588ce125424b843d08a92c361a2877904ae2cec486884d166e2c3407b800f032e2cd259dc1eb070e0d141874b3984ee09e4245804c966f13e44894b35840201aa295c073002a004c00b80110a552cce56180c687970f2c0354b31868a0b3c119823103be2cbe016800e960b081c5824b2d801e080c193461785ee185a595c297164b05a40354b2184060cb258fc0f7001e065c101806b160b0f3c1934af78bd6246256cc0bb01dd2b3e24a849708b114ae2958a31824a1d4c38d87910fb20c0c515c69f09911d663918758905b20b4409877e8c2f216c4848411130e185c5184705841201aa208c38b08210c6605e806d00620c644758773109228b442488f111d60d1438247f9859201aa3b9c3450ef223dc17b84f90ff10c6605e806d00620c6429a87c1120e1cfc314884d121a2bda39fc84d145914d60fe807500e600cc02b8053002a004c008800700060004182878d0f221c9438d87990ea61df4092826904c6143c23a85fd08ca14bc3e387090e1e1ce43a580c50a6a041a382c0f7032e01ac1648629846608c40df81f288230d0c542431b83c20c3a18cc31b06320d0c208800d005a215c11885eb0ee5185e3108ad8882327d41a1822f04660c3c007820508222c2a29ac2ed06a60c72208c343082203da1aac6210a6e1c14134431b957a00b4516431986862afc567830789f2269a0fec07500e600d4019805500a6005400881fd06360d5429a86170c52230c584803511b6004c00a807300ea014c02a803303fa0c6c18c8b05118a220401b88cf108a234c05e806d002200c42f588df060e02cc078873d11b212ac0cc806b058e1cfc3178a4709a11cfe34c85a309a11c4e389873e860f211446988d509f22364255845b087a120c2408485163e28ac078819900d60b1c349829f04fa0c1c13d4a2b81da16bc3798a2b11c12c7e07b819900d6003c16381e5048209ea51dc45908ae11ec21e4a2b8a6e28aa30bc0350066220401b88cf00a601540fe8319017a01d40398015002600440188617118628ec4628b1f06021e4438d875311b6232c08b8b2511b22ae40788b2111aa2ca42f588de965312ac37c845b099616ba593c2d709561be422d86990c8210f2592cb2311c20e3c2f588df0dea) (ReplayFast.packedGroup 6 0x225405a89f5062a0e5c1be83ff114222243d886a90e32209c57386ba891700cc03b807306a607f443f883f00ea0054008848b112a14543eb87d90e321c6c3d8877d0f1e0df41c983891112220c4458b6b04c51e3e41f8a848d9b01d40398515151e1f5a245c0b508a901de1a980bd00620d0c26d8031017a07f41a98343157e22d428a87d70e321fcc3d881fd017a01dc03a80730066014c018848b173e2e141fe88ab074e0caa26dc0af01e90d4e01984db110a2d74445835302061e5439087db0a2a22543c787190fe607f443f8037111e03ec03b807300da014c018848b1132069c2a786cd0292051c1c6840f009e2b1e25085ae8d9b069c41f8b29001e1ad644f85eb0b6a226a28bc55b07221b1a1a9c4db00662214081878f0e321fcc0fe807700e6014c24583531131122e00180010916041435a87468917144c287859486a7136c019888502061e5439087db0a2a22543c8871b10561df43c687250f322d7444581fd10fe00dc44780fb00ea01b40298015002200c40018001091622841a980c50e721c243a381050a2e143c35d435381f6122c45082e50d9a0e341bb88831112098c13483530c360c7444f81f5158d1b362a781a7107e05240a58b29001e227c5ca85eb059e226c02784370942116a245c54f034e0e4437b86cd084a052c24582cf009d136e0fe80bd0062136c5ce890711521f045c74b9f915e1de445c4b9d83fa02f401b806d0062040c3ca87210fb614543868955116225ec1a2819f016203ba386c70d068a215c4578959016203c451681a112be25742ef84f312c22d644ad470d8e1a2e3607a80f701622e32386c841116622bc07b800f032e01ac1648b94820707f40198053002a004c0018001167a0c0406282e70e76040c386874889b7136c19e8b5d120600dc48481fd1152213405e8031170a243c05880f103422d2648984f3122228b448a8b5916912cce00180010f620ff41d484f316652e160fe807500e600cc02985150fae1c643d88b84971715540d08ae0970b000c00083fd07522e72599cb3302052bde121836c8a2b07f401980530026005c001800109de031c39c87090e8e041428a850f0991136e01b8b8b017a00c407b81fd00da2b3c5ae884d11522e140c8800f00d608041178af703c6136a5cec1030e8e2b6e384873915b52e6e36a8b99950e20925cbc3d507ae01aa5cac231037e08ca5c9c3c706552e464588b8f833e03da5c6c19f12b12e2e5ae8908971302c407a4b85909a2e144544b87848e09e25c2c0f70322003c0358201059608c25c1c2d303da08ca5c0c55b09a12dfe2dd847296fb068407b47d3853a01aa29ac1e3045d07f601a803303fa220405e80310fa614d45608b7b957e2b44593c4f911a914d601880110026005401a8073017a07f401b88cf006622043e988cb118a2dec593853511862bec47083050f221c6c3a98b2311b22ae459480f095f71bd431f8afa964f00d40fe88d509f22dec0fe8035118a1f4c4658037119e00c446c853511862c5c5934b7b83fa00d45b1cabb11bd2cc646d85b111b91f4e0088013006a01cc03a81fd0066220459887d301660ffc3d887190ea22b9c09247d380620044009803500e601d40fe8037119e2cc45b188df108a235427c8a430fa6236447088c309561bcc1ca8a2d0c7e116c3668b79890210f2598c1fd006a004c00a807300ea2cc25bbc39503ca0c525b1c03503fa2aea5afc5eb11b52cc652588c4957721142f58a2d11b5290e29b83ff14860492297c8290ea10886581830483fb00cc1108037111e07f403a807300da0054009801100622d7c4428abb16c60cd45b8889f1662220c5bb852f11312dde1f884ab08b610dc44d8a8f022e1d443bd812504d214843108b690de62282598cb71113e07ac1698b3104592dd631f86cc96630fc408b83ff0f621c643a88827024a148459888990a62228426683950c7e10cc0268280966320fc2558b3108b22da444d86ed0de6177c45188a1113a1a8c2ec86b916e718343494b718bd6178c5b7caf511352d8e019822116be221441f803113ea08bc0e3800e96b70b4c31f86989577088401981fd112a13e444c8b5f110a224c41f8037111e045c036803115760cd45b7889f16c607ac169822d16622d6a5b7c221006600dc44780bd09de178c44b8b6d96b222725b5c35307f52da62d285af02d606c25b3c1eb05a608ca55dc2210066004c03981fd112a2d7c442807500222aea50dc6c30b66286a5b2c48309021b0a55dcabb16c71f4c4414b61841608ba55dc1eb07fe1ec438c8751024a14dc55d88a096bf07f45aec07500e600540098a4a96a318dc3614b4f8cce1b7a58dc63f0d850886009801500e608840fe807514970c14547878e896f2b3c22b8459086a12da137ca4307fd088605e803700620884016802f109a216c55e834304dd088605e803700da00c41108223121111564fa831284470d0c4bc80f701ea02cc00789f512f608bc27c8201169e25fa110c0bd00da00c4110825708aa2c6c5a28afd001e2d441118a4a96a32d441164b5b947612ac22d843d08d6120c34c86930dda0a8c2ec867496b311042744b539682003a598c63b09561a4c22d84590546176421a8a51009a09ea58dca2d122a003c0ef8b53045d11561a181eb04662afc22a8b1a844307f405e807500e601b400a80110062))) (q (q (ReplayFast.packedGroup 6 0x21fc00a80751496221428a8895016a2e0228ac07500e600cc09380110026005403b8a4b110a136c08f887f09f2226441f8397001e2a1437986b489b71d4438c87b100e601d41ff44118656221a1afc3d906d10d56084822396a601aa0fec7210ead049e03b80bd00ea01cc01a803700da00540098017002200c409382f70686088c0fe80af01de067c0d087d3100107f630b8343157e07f442b886309f21de443541fd86862afc17b81fd100222d44c68a59023e1d5c2088721135a20bc29886bb0d5225141b98b1e83fb07f427c8343001e2b3c07b82f7173e25745868411032e1dcc4e1806b06aa080456941fd868603dc567819900d627d40fe800e8447049c05e803700da00c41af885b04450d7e09380bd00620d7c1a184da86bf00c405e812706862afc1af802d005e2af451d435f806202f40938343157e01dc03a8073002600441af810311690d7e01880bd024e2b3c03b807500e601b40098011068603dc08189f5001e0d7c035819909f222e21afc34303fb0804117412780ee02f403a8073006e01b400a8013002200c40938909149625541a28b9112aa216c4bc83cb127e0f241a2811f0ea61c6c3c88b3d165a2492093c0bd006207f428a81270f822e3c4834127817a00c40938857068a2e3a137c3df07c201aa096c3c913dd049e018806d017a045c1af833d068a24844ab826f06a21c344758381025a049c078412d870204b4007435f806202f45be8b3284df01dc05e803300ae014c00a80130062001c001800104de06845be86cd151e0cf41a28959060a248449d878d0f220b9435487250e361e8c415835f0d721aec27785fd0a66149438b426f822e02f4036803116820d14137895c968302f40188b3381ee2e340cf87d389f2257238bc717018d1b3603b80bd00ea00cc02b8053002a004c00b80110062001c001800103422df4547833d068a25641828921127625943c687910f2a0b942aa87250e361c843d1877d0fb613bc063895b0e721c243e186cd0d960e64475826304d208ec34d835b074e0ef44b387418dd21ac62be86e08d371a6c35884c908ea1192366c60d04d223ac322863f12be17ac4b14127832201ac16182430fa6049c366412d83be091c1b78109025a1d0403549ef9666297a39ec6450b6627bc3654515802600540398075017a292c4268b4900620044009801500da01cc03a80bd03fa292c4268515120a2434019805500a60014001800103422a3c48783ff001e1ec438c877b09de031c39c87090eea08fc47283811682091c035810906dd14560fe8031002600540398075017a292c03b851512361aa439e8b7d01ea244c05884f9121d1cf619e83ff12061ebc17683a90e4a1e8c1ad451583fa00c4009801500da01cc03a80bd149621344868077006a00cc02a80531746244c39e8903067a145239ec84d05da0ea41ff87af0e4a1e6418e873d16892e8e0d08b7d0aaa2a3c19e890f07fe240c3d782ed07521c943d1835b09de1abc488891d0afa1ba42d44b9d848e0dba366c6cd001d2d0e0588b80967f06840784adb87b60caa3a0c2c304ed07f603b807500e600540098011173a07f43a0470d817a01d4019806d00aa014c00a8013002200c4002800300022cf43c8871b0efa08fc3868adb0ee91d0605e806d00622cfa38bc74108ca1c5c3e54b3f915e0d145cf826f89f21c320fec01100260054039807500ee2e74137833d068a1f0449082e503f909be018801100260054036807300ea02f403b8b9d04de2cfa58fcb1f01ed2cfe483884d121a03dc0cb806b120e0b244268aa484df0044009801500e601d405e8077173a09bc42b83cb10aa00b408f87530e361e4459e8851078e0c9a1e5c2e703f90f261e483ca963f065c03583c906d20934007426f80620044009801500da01cc03a80bd00ee2e74019805500a600140018001023e1d4c3aa871b0e3a1e443bf8b3d0606031417387390e121dd458f823f01ee2b3c137456d89f22652201c56d0da90bee4738b9311d509be59f826f11ce059417d426f8fa6100c137806b032e0f6c5a188ea8807248447384031687098c11a8370967f2cfc1ba8b42963f250c48f8b1f12752e8652e8368973b040c52588a8967f03dc3e9816500d6003c16181df167d1f4e1b5836f02d21f4a5c2c2c300d5053608f814d06092c461a180af0621185e42d89551622185c4764b6b8ab62d761c286c69667003c126812f86d204bc1b84a5f94be01aa594c3df06d11b360ef82768a2b03dc0c8806b001e080419644d78e4a20cc36a42fb80d609be10383d9064d07f608f82fb029b28343a9410384de047a03bc0bd006a00cc01881fd00ee22944408103118a053405788cb1582067c077414d806200d405e8077006e233c0198881020623140fe88a5015e01d4039806d00aa014c36688d5157e2a3c19b81a1118e23640a6837d027a0ffc46484d70f5e0ea417684370e4a236c3cc873d0639053642280fb114a2204057800f062a07940f488c311b62ccc38c8827029a14842ad88e10c421afa0a6c14d09ae10cc0274103806a00cc03b888103fa22945ae88cb033e02f401881030f2a1c843ed851511aa2a3e05880f0847f098c13485fd047d2a162aa86c68fe703dc0cf87d79496232a245c24706d90d4e1cb86c680ef00cc03b807306a607f443f848b067e222c41f80750d9a) (ReplayFast.packedGroup 6 0x33c273424d8882138a11fc08b053201aa0fdc0cf16b1030e18f831d018607ec0fc8a28829b208c383412d8d461ae2081ca490d71031640f882a80ef1abc1ac40378d3a1b5201ac9ab0de62692019c66b05961a5a00ac19f03422572009c81f0fb100463c887950e361c8441587db0631001e1de831e800301d40398035006e00cc0098011006202f403b80c5119e2204000800711c200545608103114a02bc07881a111b213e427988d511ae015e5ac84d311ba10dc00bc5df11b5005655f88d509f223645688b7d14862292003c035018a00040198881017a00c400380af01e2068446c84f917022352003c001006a00cc0628881017a00c400383f106822dea003c011002600d40398077018a01d446581031149001637987fc8007091c1b44001802e004c0628035118a00144708031017a004400a807300ee00cc440823f029a229403a8a4b1196067c54788d50676231c59e87950e421f6c25d80010006014c27780c70e721c243e188d709f2236407887910e361df43c687250f460b940368057000e0934461838d0259093613486130c4a1192096c84511a6093409688c8849b1aa41ad83bd151a238a11fc14d114a2df446c84f91712235202ac69d0d7500160628035118a00cc440884511a601dc05e807500e601b400a8013002200c411f814d114a0f2c1c8824d0676232446382e7167a1e343c887950e4a1c6c39087a30efa1f6c01980010006014c00b8013006a031401880bd1102067c54788d509de031c39c87090f861dd446b806d108a234c1c8824d119201dc03a805700aa00540088007000a0d5c461826904c618342fe869b06b60ef437588e286af095c20883a706ae0d6c300823c88232114469841109f22362208c5550dee27e42d482c5081f15fc03543cb8fae23121afc12700d60d5608483db06d508fe0a687f31149049e121835e818b01dc03a80730066005400980110062049c26d888b082222841aa80c5067e14ec1c4888310fe047c3aa871d0efe09a4310861b1136227c0f782dd046503161aa8015006601d40938037111e00c4008801300da136c20888a11116224c41f8077110a031443f838d06ee220c44482e70d520c0c3c687910f2a1c9438d87210f461df43ed835b04d2183430d889f05ba08fc19c840f110e1a6434883bd0956128c30b88a311322254335866300d611cc4f585470216160c28f423f85ba2d1a062c3550066049c0088013002a01cc03a84db111601dc02a8053000a000c000811f07961d4c3aa88890e361c741ba87910efe220c59e823f15e203121aac033024e136c445871906a914ee19f8a3086ab00cc093888500620044009801500da01cc03a80bd00ee136c445841111421c3419c888705ca2cf43c687910f2a1c9438d87210f461df441587db0066049c018801100260054036803700e601d426d8077111e222c20888a10a7621fc41f8617112a0d5444182690c4228b444d4355912620fc39e888907920d541b5473d8d520d6c1d383bd11461cf444d843703da29cc2e6473d8bbe17ac44e889f0cce1bbc36f46178066049c0188011002e004c00a803700ea02f426d84111142222c447805700a6001c0018001097e13e42778899018e225c39c86170e121f0c39e888304d2184c3128465097712ec29284c88e7b2c5c44f85e316d91c36442853b10fe224c41f870d11061cf444483c90ea21df438d8791167a221c5828adb00d51d46131823506d11cf6449883f0e7a064c03582c915491cf617386a906061e343c887250e361e8c3be835b04d20e9c30d841b05ba227a29dc14d0a751c6619f878e882300cc09384db111620fc208833f15ad104601981270022004c00a807309b6222c03b888508220de41c88889079621fa208c12700660044009801500da01cc03b84db111601d4442814d10fe224c41f824d11120b9c181878d0f221e54392871b0e421e8c3be87db08220ce44438751112a156c38c889315f61cf444f87578bd6226a3a8c033024e004400b8013002a01d426d888b112601dc02b8053000e000c00084ef018e1ce438487c30ea21cf4441826904c618342fe86eb0d36228c1de835a8ea300cc2778897097e00dc44780310c2d10460198127110a00540098031002201b4039807509b620fc449888b00ee053443f824d11120b9c18187910e361df420888950ab61c3438cc88304d21834365441180620044009801500da00cc09384db111601cc03b814d10fe20fc449824d11121c342088882849b0f241b4836b0212003c126806a882300cc0938011002e004c00a8075017a136c445807700ae014c003800300020b9c181878d0f221e54392871b0e421e8c3be87db04d2098c277860d0bfa031c39c87090f861a6c1ad83a70dd6228c1de84108dd71bac362470d907e0b3c55246cd888213b228ac4f91131136e01981270022004c00a807300ea01dc01b888f0a2a228426d811f10fe292c442870d06fa0e4c44488830d5220b43068621113607bc36685cd086e225238bc7c308c91c3609380330a2a2284009801100ee01cc26d811f10fe005403a8a4b110a1b3444a80b5062a0ffc0f581ef0f62220c44d87190c421dec13446cd8066049c0188037111e12fc2778897158a185a35ac2ed07520d6a30bc89b1476177c220889c8a2b049c0198013002201dc03984db023e)) (q (ReplayFast.packedGroup 6 0x27f42fb85e711b92ffe331849b035a1bc45ff47558de2220441f88930bee17a4447889d09561d525ffc4ab17fe16b434c8519090e11ca4fec8cf0bd2260a3a9c6f10ea6125425884ab0b2e30045cb86e28ea706b437889fd0de21a5c1708bff180212ec5cb8752980321142fb885a97ff06b437885ad0b0212ec014802f08b12fde237825d09fe222c46585f512c62fc6376885712ae13f4277895512b612ac2be86e10b5a1b741528a6897db17d44b1446f84ba13fc2378bed17e2222c41f889307a60ce4370859b0b02108c3fcc2db0ff12fc619e8bf7035a0f4c3c7842305921b842cb8bf097fb2cdc1944bfb87c60f940354bf9895a16b25fbc4ef12b62fce2be826297db1bc42d1888b067a13f4277895512b600fc5efc0cf01ed2f1e2f585e3141f2f1c4af446f84ba13fc2378a0f0de2167c5f6888a941f283c12e8597092a11bc27f84fd09de2fcc5ef895b10ce2fac4be4bdf8b2e168424a82570a421acc17b8bdf10ae258c49089550c360b9401f84ad0dc21b7435f82a5106201ac3dd80cd0f2e03c45fac09705fd2f7e2d0834517be0b6c01c878f084a03e41e6814107452f7e1a2847d0b4212545ef84b5059200fc3bc802b019a01aa5f9c495111620fc4478beb895a2faa507c46f04ba13fc2908a0f1116227c443861b05ca1afc41884ef0f76225c3cb857d05fe16b405481a709c1283e237825d04ae2fb40d68a0f05b60b245f74bf18b5a12642c0806b005600a407b4bef89de16b424c857d0b02219c0354bed92c613f427785e312aa256c4b08be7807e2ac2507c6b305ee06b41a28423084a0f341d18143169a2f7c4fec4990b5911be12e84ff04ae1acc17b86ed17ce0b745f689fd035a0d142118425079a0e8c2a98143169a2f7c24d846f0d2a283c3284b4d807202424fec25717da1bb441f8893169a27f41ea8a4f0b592d362be8b4c97db0b7437686b305ee125425885a10b2e2f7c41f8beb972e1b825efc345084610941e683d507ae0e8c035814117bd2f9e12e84ff11162f9c2558be989fa25525f3c85712ae1bb4277895b0afa00cc53485ac975713f45d58954942311ac5084be5895615f42d6425d89f209725f1c3e517ad283e377834505ba10940a08a0f17bf00ac01480ee941f1bbc16e8a6f068a108c1e983d50b62283a537c49b092a1a5a4cac3cd08451e76310861b13911df6015800e84cb16c4498425d89fe257444c825d11b2099425bc5f51381099612e88d903a229bc19d892f16a61e4440f877d105614843ce86b3097e158c0cf84b704ca18845ef89bc84cb265443586bd0d5225241bb8421055212ec1328109046a0db25efc25d17be23625f0c06b0cd61a425efc5e917b929be290825d11b21e7435984bf0ac6067c25b841f06ee25243548bc514dd2f762d889be8f3b0e9c1e683d3129224bc17686a914de1e343c88835103e1e644158a430d7a26fc3108bd284bb1acc25f8563033e12dc4ca886b0a420d145ee892f05ca2f7c1d383cd07aa0f5c4a4806b0d520b6c01c8425028203bc05e831f0f3a1e6440f88350f4e20ac3c683590d7a09745a94bdf868a1acc25f8563033e2654435878f0846107c164814100d603cc066856989de26c22b1c56908d2158a5eec34507a61e3c5edc329040e2f660358bd781960caa25bc6ef138221ac27e84ef12fe26c44f285f50bd6110446c89bd068a00fc25b82db09b52f564df8bd38b6226f25e8c0cf04160cb25e7cbc505fd2f362d889b497970b742114bc990aa01aa5e3c5b112c12f163c880c50d752f0e05e8bc18ad6139a5dfc60b04a52ef60078bbb83be091c13b4bb985be00f41184bb7864a08c25dac6a30da92ece024819d029d2ec6410870300152ebe1058bad807e08c25d5c03f08b52c1619c8b0497531aa45d3c5310d752e9619f830c8f971f2c2324ba38a0627125cfca3507f12e6e301869697330dec18a4b9183ea0cc25c7c2e506412e362a2851e9713153c2674b25865a0cac1508b24970305ac28c859b0b0d2df6103832896f70df41874b6d807e115a1fac3a905da0fd451a80c08e4b1104390872496a70b9417e4b49817a15ac2764a9b84062a6a060c0c1063d2d1e084836696830b54162806a8e87185435c47238e461d0a59ec7b107f12cce394805c963f02cc1884b0d874e108a57dc0b506212bc60b8811495b7012c13f4ad789461a62569c20b06512b460f883148f8b1f142324ac583060fe2552c0cf09d12a3e067832a951b033c19e832a8fcb17ac4eb40e781ce08a23e3c20306511c3e3f284650e1e1f1a542c0bd16b129ce0b6811494df0b9c52b4a69833229a252cc0cf0659290e0fb831c94630adc30d882c93df1aa41de8b9b0d7120b635483a910031ae43f9ca4107ed1f6e012802706411f5e36a8b990d751f0628d81128f1f06a416d834508451dfe0b5808b00d51dee0f3800e8ee710e426647558cce1a5c25d83d70ea71604371441180d600f420847518cc61cf6316868e8e4b16dc23947218aee138a38ec6f9035a16ba38dc17b07f11c661da83f68e1b29bc3d14709906620d43c646eb9466209234dc2cb00d518062f585e30c01138642084e11082185e2dc800e8c0322ec29dc5b11179138645e85df145a22ea26dc03f1549114e270845289770b84166806a8823014404843cb895e01aa1abc63d08e50c6625885ac84c7) (ReplayFast.packedGroup 6 0x209c60c448b8916003a60cc6b3097e15a460684f9183130f61728a428ad313e42b440c5818a14aa5f0c51b06d5157e233846d0abd29562578a54904f12fc35986f909562f846208c3d104e313429084bf0d660bdc1a58c51034e312c62ac4ff1146221c629c6a305ca2f3a628c2d70df2108c21285ad02ee0e341ba851907de159c1528c4f8c821a52626c2d709561be435983c30b5a146460b4c498d761a8c4a94b17812212240248566904f1acc25f86f9187a0b5c25586990c5e2c5c01f8c4d09561be434c860d0a421afc27f8831104e221a58bc6f905ae2c5c2558699090e12fc6244c4d94f2312e05480a310fd312621e845a988312ac37c84bf0d66212447884ef09fe23d444183c30b5a14642bf84bb182d2f8637c8be1109223c461c8beb187f13bc47a4be18d9e12ac37c858b097e1acc16b8be1187a31142778c41187e30e42ef85ad0afa26d2623c375079a1082420c02b0052210459f883e988b199c34b4c3d88ce11b461e8c43822e159a620c4ff097e017c033883f07862fba61fc86f136630e45f54c3d8956126445981a70b5930ee331862f0d2930e62cd81af149e2e5c33586e2986f0d142124c3590ee267c25f84ef09fe26dc44f83c317d52f8616b863b0d3229bc58b84af0ac621ac4e28b9717c20e340c9842098670ab46124c31927630be1c08b8184960da2413c7bb0f2e287228ac13306dd0ab612e88eb12ae13e427784ff12ba256c445803f104e25842f185df12c62c3c4af84ab0c762c1c34c86930dda0a8c304867484bb148427f825d055a14544b386a30d76209441888350f76205c3cb8b8112420b9417f8c2d89861a825c0c25d09fe0ab428a8b81184b232c5d5c5f1141f17a45074b8189fe097415685150a42222c4b384fd12aa1a8c35d882b103e1f6419e803f0a4213e4277895d12b612ac0678bab01ea2e04215809709912e0619e803f12ae12e44ad80cf09ce2e0407b4c218daa15ac35084b91807098c4ad45158a42145461286a30d7620c43dd87971842300c25f86b309fa13bc44788cf12fa0f0c19d81d1019e0c1404b80f29843148435186bb10621eec3cb8825106a1e6412b84bf0d660bdc16e84fd09f225e4447885b12fe0f0c1a286f9084a108c61083a7124a0b945a9831d039207d41154c2b8b6224ca614cb95184f21cc0074c258a2a13f44c44c238ea62f6a532ca651699308616e81ad078e0f3c1e883a300d6050c2588b4c983b033c0794c15904e303228ac2570a42307445186a30d7620c43dd87970a2a308444081d1060a305405481a710fd308625586f90a421a8c35d88310f761e5c41288351066224c41f86b305ee0b7434b8c170caa150c28d86d310fe0e9c0548c2106720bfc17288869843108c20e8a4f07460a7c1b84515983a145260fc03d0ea60ca260ec4bf0d660f0c27c84ef182a26c46068c19937e17a460c834511b1305627786f9095616b424c8519182e30540e885f10bd2146424c84ab0df213bc60b8c1f184211cc330868f0c5621bc60e89b2984313bc2908553078a138422080a913760c145e2c6a31789307e24c89b510e630762bf84ba98370f1c1d14c1990d6236416e84da982f1a5c34c84870c0611ca60ac49905ba0b341708845081e235a1e1c19f035a158a05dc0bb01f10ab612e84ff0a420ab44b1889f13ae1a8c35d88310f761e5c27e8985078630464e784f909de27044db81ad0bd2237c1a2803f01ee03e40678097143a279a1e1c4f909de27044db899f104d0ab612e84ff0a420ab41e18c109827178c2f98982982313f42f189828787186c35f88310f761e5c41288350f32173c27784fd09f226244aa888f10b225a44be897f035a17d4467834517a224941728b5305fe075c0e68097013a002c0798707017a208c18f83210ece0f0c0ff42ad89de0ab2567c17300d50ab615686b3097e2b3c27c89b1181b11041e2855f17ef14642714acf89f2178c4df4ab1807e03da156c4ff15620ab456785e312c12b3e27f8ab1055a255c4138aee956313bc44b85e3113a224c413c4410e4a0f16240847d08a10ab625f82ad09de148430d86bf035a1eac1e288310f761e5c17b85f511ae00fc1a280f9017600fc0d6834501f2025c2a98543028204c4239800f04aa251c407c25106dd0ab615687ab8bea234c237c03f159d0f16015802905731de41a285f510890ab60d685210c361afc41887bb0f2e209c414880f104a20d4419825d05ee11bc01f834501f2025c50e8345007e1de406781ad01f2186c3598939109e249c3518bf70da21b4c0b182ad0cfe279c24e8ab0855b0e9c12b82a905720ab420d805d02821cb41d1880906a21eac1e24bf78cae24cc22087250902115a3a9c3d1079e01aa237c1ad0a42186c35f88310f761e5c2378c090676033c079809704aa0c1419581d1078e2322237c5210c361afc41887bb0f2e209441a881705ca17d417f88e309861a8c350425d89fe09742c5846f17ee1d4c60688d31102211455c84fd09de233c5f588d6981b1bc42fa889f133e21dc0d684fd130a30342568b9718212fae378857d17d616b2608cc0d181f165c3704c0d8b5a15f4605c4ef136d302646385f512691d4e12e8bf709fe11bc3a94c0789de26ca602c1d903a2236a601c4fd119e2494600c2e514ad2ffe2be84e28eab29e445247538eaa1d4c3338bff13fb)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c12a80a3091529e627f8b1d1111050e1d3838d034e14840a182e70d5214ac4128831106a1eec3d1879706b6095407d8097014605140248a79112620fc3a94a79867603e40798029019e2fac3a94143878e050c507c4ff1111050e1e3894310aa1d4c25f86b305ee315c61641338abe255c53c8c77185e24ec173813304ba14840a18b0f119614ac41887bb0f2e0bf40ea8a0e98ef04cc610c297184231d616c82d112c6316e2fa88ca98430e9c42b8957037614845fd806b12ce0f6c351893b0a560b9c41284ff106a222c40b8833184130c601f80f8966b16dc4b041338abe255c53c8b350266258c61881438a4214ac41887bb0f2e0954051888b037617d42f184ef119625844ad833d17a104ce59a855f12ae29e40dd85210c5e04cc1c0814312760b9c29588310f761e5c17e81c904f6182c28ac4fd12aa12ac349413392ae29e431785210a2a04cc49d80c5818a1e42099c95714f218bc42b851512760b9c12a82fd01460724445828104f206840248133048a182c03580cb02f216642cb8694966b157c4ab8a79037614841d38b3512c6316c1c0814312760b9c354852b104a20c441a87bb0f461e5c1ac82fd046a072463a827a98b72cd44b183a712ae29e462d8c758c6631c62f5895e966b0e9c4ab8a7910ae14843178b3512ce316c351838102861aec49d882510620b9c41a87bb0f461e5c1ac82fd046a072413d4c5b92ae148428a893b05ce1aa42958825106220d43dd87a30f2e0d6417e8235039209e259ac6ed18b62fea2afc1bb0fa631c459a82d5058a1acc25f855f00d61d4c6258c7386762f5a638cb3503761f4c1c686b3097e157c637c4f90ad2312c61980cf002a0cec20d80f700761d4a633c0cb06590d7e1c0835e94bf18ec2e641bb84ba06ec52f84fd11d9316e2588c3a985b13f449f4a5f8376297c607c4fd124902ee01c80ba94bf319c62d81bb0a420b9427e8a5f127e1aa42958825106220d43dd88170f2e30b412a4a5f89fa13bc4be82e50a42297c45887990d46303c4c44a5f86ea13f442d897914be13f44bc8a790a2a18bc319898518db17ac4c04a5f858a0b541e48a5e8ae71b442b8c5730ae22a7a28aca790496145413e4c6783762fa228ac3810a29316e0dd8c3298b319543724c5583ea08c2624c6ef0cce1a424f2c9e500b930ce27e84f912fd279639388210eb5209e1c08a5d04f1113631d81ed0b9906ee12e8c33104e27940dd844d186b13fc441444d8a42113463584ff1112305627784ff112e21fc0548c55181f1bc41e686b0889b11345f7c4ff110d113622682cf0f552f3e16a82c5071a01ac1e4810906da092c53c444d889a13fc41f444d889a1eaa58bc06300c20fba3d5c4ff0917227c2fa8880889b069c2a185530a4212fc359844d0ef2122c58b89f90de213bc27f889f1146225c44486a30a560ef43d54b17874e2e5c27784ff113e228c44b88890d4614ac3d5c825106a20cc36986570e4a22723bcc4ff1125122e2a181a7089a0e341e48b1c889b12b401e8b168377209c0dd88fd09161134478884905920b6c1a2803f00d61de40668c3e8917212462d844d8bea230a0ddc1bb05aa113424586b3097e148441383c3059e0b145e787ab18112f3e3788c0f17dd1eae1728c4918be1a8c270879981522f3a245c4050f561e62226c8270d6612fc1e181bb059e316416a82c5022e11342458c09182a1bc461a8bef0b2e1b8c2fa85e30eaa19b446e4c59933e17d44694beb89de2642245c82703760b3c16282d5089a0e3406c8beb09153046066857f09c92fae08b8c58889b1acc25f83c3074e102c20287ab140a0f240358c0902ee05cc2d68779089a13942778c110bea235a502c499092a16b23d5c02b00521de20ddc6b3097e0f0c413852103761eac2368a0506ea13bc6338c09182a31ac42a8bea98d714ac41887bb0f2e1384634c0a904a92fae5f5894698cf1acc1e182f7068a319601f80ba940b1acc25f83c3104e106c21083450de2302429082e51892317c63188310f761e5c50284e098c71a8c630c5210d75317e2fa88e2989322fc4eb80a90d462f3a3d5c7ab189131664208a790262092c1b64c498d6612fc1e181bb071a106c1a289f90de2209c6048c15982a2aee2fa8aba982b253c60883bd13ad1eae0dd838d104e1eac58ecb8114f106ee35984bf07860bdc62b81bb0f3200ac0148b1c8f331acc25f846d172e0f243b188310f761e5c27080a905fe0954172891e8ec714842958c4885731a8c35d41bb904e06ec0158029057221da0ddc553104e13bc25f8c59037624a4496872513cd06ee27783a7104e148425f86b305ca304462f8825106220d43dd87990f461e5c18e87db0bea17ac2f18c150d520d6412a82fd03760a2c05581ff03ba1d9c4118762982b250c4a38c151299317e2958c5b18bb17d44644c5b868a136a608c2e509de1484359894f186a26dc354852b13ae209441888350f761e644198797063e1b5460880bd0ad61b3262cc2f70d66315c1e487ab8f56267a236c46708da159a626cc4d1299315e1e184ad0076024458b80490a3216b420380ba98a323ec2d888f8891701ac084848a8e5b202439649e59866097441389e4981b16c44a649e58d6612fc27c8569181a2792626c5b11295306627c84b7896e2362413c8271832312e27c84ff1131310627c88f69833) (ReplayFast.packedGroup 6 0x45414e846908e209dc3bd864a89b70d1426d8c328e17052c13e816f053a0fba381c25d074e0e34031806100922ecc1f7814b012e03ec08a851d09f21c0c37885a88e0724bc4a482e50d521ade12a835b0d131e34323c8350f4509761c683c9009209745de84f906ce191c37c89fe8c8f012412e86470bea17c43bd89c88c8f237c3bd8b5e86cf23643bd82718be226f2136c08b1655005600a82ac81730e0461781430172012c1368473021a0d9a0a1c82704e2050a319c049017117062bc86e089af002c0ee870310421d820bcc56b09ad00560bc801510ae255c27c84ef12ba256c0d580cf164a0cf46124179802a13f44aa8bab11960cf401f8178802b0ab44908015115e02a417282ff0f22207c41585370f321afc00884f90d4618342e0842b12ba259c4af8bf10b9a258c0f68c5a802b005415645a38afa14a625585a484e30e041384143870202e605c814e802b24840a180148a2b1a24371441785b20b1c0354015882e24ec00a8bc712c5005627c801509f2257409984fd09de25544ad82fb0ad615f44b383bd176a20ec41987bb106a1e5c4128255098a14aa236c83514c5105e42b840f87022e82204c85707d7070c007427184e20da2135c03b14a9050e0a18297026609ac1f3817702e613bc273895a84d70a5c42b895704d631d403543e98c8e18cc239426b870205a40b7814b04d60dba111c10500161c2c3a4414392ae04cc0a1822307d21b6427e84f909de25544ae801512b60bec2d389630942178c39289608447050c42b89570d66088c0d0819d04de1bfa111c2230286215c4ab81330fa60fac376826f12c6012412e877b18e10fae1d381330d66259c37e86a309fa255425582fb0ad605dc36a83ed10660a9441a882516e61ada111c14312ae04cc294895d002a088c1f486ed0db2258c27e84ef0bc6169c4aa895b12c2128439243e987d601a41f442238a5200544ae814310ae255c09986b309fa255420486fd04463092204c6d904de0f0e25685a6844700fc17d8a5502ee088a1b2c4650cbe1f0c411880485f712ac2d34143828613e400a41438286232c09987d309fa16bc4aa84ab17d9050e09987d30342050a12ec38102960d9413b41bb8f1220243ae414390ae255c27e85a90b5e25540bb803f095612b44b1806b0bd60a84583895e826712fc359852104ba06ec09988eb0286158c204840f09fe220c17d86f911fa17d420b88c285f7148412e81bb026623ac0a1840f0d6612fc17b83c30676107c1d18c3f11d60cec18b80cf05f5105e475833b11e2212428a440f878e31ac474440982861acc25f856311e2212420486f90b3e168c47e85f5118630d419c8a65184510260a184bf0d660bdc61a83c30676108c60d8424828730d4204840f082e148408b814311e2212428a88c318821be4236451585b60b2403580cb1659103e2078c3489d715ac271440f8a42045c0a184bf0d660f0c19d841b028203cc0678c3e881330d42908117028612fc35983c30676108c20f8141109223c435984bf07861024461833b081e12ec236c5f511f9103e06580f288130cec16d82c900d6032c0778225064d050e478884911de211c1d383d3078e1d4c48088e900da1a8c173852b104a20d43d1883300ee0d6c3698bb50bfe0a340ae851300ba1ca441187470eea0414004823c826706ec2908133028614543b184eb0a2a1acc25f8563058a0b54204846d14f2103c20b8c770abe166253cc19b082a31da2ccc4ef09fe225a2afc0d10655103e35984bf0ac611b427582c505aa14541ba840917c2159c23e84ef09fe16b444b883f081d10262048bc88a2b0bdc25f86b30ac613ac16283c305aa2f24236833b0abe2f62275c4eb0a421d8c2cc86a309d6145435984bf0a420dd45f08567090e122414081c909fe21fc05486bb14920c122ccc4eb0a4216643b1cc6b141d166627585150d6612fc236856306ea2f842b38487091209f41218599149e108437884ff11451666015802d066114561e383d3074e1acc25f85630a421d8c4128835106629e435186d3176a15ac28a859909fa13bc27f888f112e227c32b824d113916660d786f9063114561e883cf078e31ac4fc44eb8d6612fc23685630a420f0c19d85150836108c1ba86f90b3213ac5e7cc6b15b331744a74a7998d6254a275c33b05ee12fc2af84fd09de31944be8bd1019e110c275451585ee12fc35983c30676157c23685630a420f1c3a98c570a29157e015802915b114566358c2c89170cf45ed42ad89fe222a0a1cc2509fe222c0dd8143067a215c5fe417989de03dc067895a8287308409988af0a42050c49d82e70d521e620a1c3a702661acc25f8563037614841ee89670d461aec412883510661b4c32a81790286232a0bcc5f512c617c428a863b12bd050e27e82ad12a904ce0dd855f0266069c1c6814305ae0b3c16282d5179229e45e7852102f2122a58ec4ff113d05e60d3833b083e166458e817900d529e653c8bcf8ef2125c24c84ef1322139606784e494f30e340d3814305aa2f245e7833b14f12f3e1c681a702860b1416a8bc9083e166463b806502f22f3c5074c7780d62fae015802d064d05e60658179026203ca5e4c40b080a2c745028752963b00ac01484ff01ee20fa4fcc9431791050e1c681a70a42050c4fc841b0df20ce419d877914f2122e29588310f76)) (q (ReplayFast.packedGroup 6 0x2f4078822701e5208639887f0903f16bc36c85a6903b077c101832d0652032c1ec806b00720b44114481b878e0dd419d841b17ae2d0240cc92f0a06221a40bcba31145204e4f589b109ee2262408c2e50f920bfc503879a9013271427989ba900b249428288868fff1ffc53b888e8fff13d428288968fef1fdc44c850512fd1fde2818501111d1fbe1ee83708fdb114c2d347df807612bc04847d985d20bac51247d582120f6c1b647d3821e14fc57442c586ea0b1416a87cf87922d1c03547cd8d7e1ae429385390d4a1f123e4c2e5063d1f0e172831c8f77091c3cb4761976228943b087c50c3e07723d6c27d0c5e11ca3d5c3d514cd1ea6435800e8f4b21ec00747a3907e003a3ccc851001d1e5e431800e8f23219c007478990de003a3c0c87d001d1dfe422800e8ef7216c007477990ba003a3bac02f001d19d60168674888b125c2224443892e110a3b7c7ad0edd1d363d6874c88cb1fbc232405d8fde0172005c7ef00151d7e3f7875e8ed31fbc3f64765903a1f7a3b1c81d0ed11d7640e87648e77207439d4735903a1cd238bc8230e2d15b6411856c8e3f208438f474590421d123aac7bb0f011a8640f86a08e5720a4395475190521e92393c7f70e4d01fe3fb807e80431fdc0104479902611e2399c81310211cbe40987fe8d43206c350472b90321a8225ec7d5097911e63e684788e4f1f3c23c44658f92119203fc73300fd0176397805c8e3f1c9c02e47118e560172010c71f0041002e388800a8e9329bc60b47478df230e21b2c49306c91cb61a28a608e53234c3aa4725835a2b8a384c6e70ea1001e17680068cbf00fc55e41ff804e07fa25ec429097915d6249865e893f12442ba442f884e10ba218c4270861126e247849e8193009406440c7804a031a11fc49b047d1c0e24c877e808300a402044b5892a12d2259c4950965035601580d481af00ac06b40d38056034a33ac29b14a119c624d8670842700b410945698ad227a22c3c4990b0d19ce24d86728b1312642c44585893216121a5c49b0ce902ee14f8bbe817300ac5414015802a04cc05c80bb06951a26256806a8c970f4c37784228c6717ac59844db87a612de3788422869713f427c84ef09c214dc6358763128624fc4a4894715c60d2c4a986a302860b9448f833b019e0cac07b8bcf00721d4a1a5c6f1038315f42d440bb8266070400a837501760d2c1e3842108360ce427f8c4b11021be42fa889e869702ec05c801509fe312c43f8537182902ee00a837501760cec1e3841a817702e400a813301761a8c27e84f909de0d2c455892d124a24bc29b80a902862b8c35d869f126a20ac40f87d90bea13244f388c70856101e2208b6c86971a8c172814309c10976396805c82f3031c0a6c00b029a1ce20a1c5370f3102ee00a8375017204cc25f82f7028613e405d8703188e1bc425b40bb868a106c05d83c88287050c27e84f913122b8c4e241438dde311a05cc1790ef2050c0bc8015071a04cc25f82f701720974203834b08360ce43d5434b871a0d2a203c38d0df210841e88753009228f40a5851d022909760a1825d00290d2e31987528173050c0bc8015026612fc17b83c70171050e0bc877902f22fbc3258179002a0e3417b81430696109437c87aa82870b940a1864b02f200541c68133080e108437886f909fe227c45188890d460ef434484db0c1a185412a889b0f1a07b441a82790f4608d403b47078bc617ac626456d8e0e002a203c38d097e0bdc2b683a705ca0e34392840709fe16a445188890ad61a8c26d86d50e120952392c3a705ca0e3421286f909fe227c45188890d461a2426d82550f1a1c2e41a86791559050e0bc8015071a04cc0a1464b82f2312a2b6c633172d050e25f82f70ada106c1a584bf05ee2bf40a1456d871a18cc1e4440f8f4a20a441b4271812e05220bcc13302f2070624a84990b4e15b20bcc015071a04cc35981790676109420d83c7079e0f443a980490296045423484710382003c13886f90b6a192a138c01502f209761c68c6e82f300541c6813302f2108420d834504e21bc437c840f18120b9456c825d077a1c0e62f89d68d130ef438543678be209d62fa89c884e300541c6817908360d142108689026600541c681790842106c1a2827504e213e449789c512920b9435183bd09b60d9a124c24904f109c613886898dde3062138c6b30df613e413888d884eb103c0bcc015071a04cc1d3868902f20b9c12ec6a909b61d1a0bcc38d04ba1c0c5cb827515b20e9c37c8ae10e4a0b9c35484db0d52095427e878d0b5205e44c447258df22b84616470b85ce1aa435c88310f761e5c26d82548d1304cc00a82750e062e5c12e83a7071a13e449789c512920b9435184db04aa0d9c3c8860d103e20ac35c44db812e13140a4852b01f620c41ad83ef8f761ea21b3c949125e0b9412a878d106a1e8c1b38359046a09e2138c63b04e109d63818b9704ba0e9c1c68345084a136c37c82750e16025c0a480fb02de0fbc14e8279039207b439282e70d520d6c34482fc8e170e3412e8703172e0d1421284db0df209d4359870b00961ca414e827903da1c943a3c2e70d5209543c68791106a207c40b882b0a5613043504725929e17ac4a542758d661c2c02582750e4a1ca6035817702e603dc01f84b50b4d1c96150822a8e17052c385816f07de) (ReplayFast.packedGroup 6 0x2d82510ca2119b133be2208bfe9443177c4a68d03144233ba682c1f5045915ce6828d03022e177c2f5894d129e15cc4448a2119b3140c4a44a2194422d2627b8946944312ac4a184410b6e11443908cd88ae717ac4a785df129a17c4464879314421e34543894310aa214c49e8941007e342c688869b13f225242558c8508b210ac22085c7128e183434c86930de61bb432a866912a2254c03586a30c3e184436983b700da15ca4fcc78d150e28cc279894717ce11042578aa513f2247c1048b489a2300fc3c68a871466343c48f82e51a0e34444a484f3128e03345ac4d118956321426582fb0b5e15ac2c086f312a625441da8bb49a1f0cf406580f69a17177c4a68d091a15343619e89f29a1717c4464803f0bd6253c2ef894d1286215434d8d0b09563214534842b0cd22dcc2e34d0b87e225240da84af17cd34260cc816b129213cc12689469a0f21544a1803f1a0e247c0788227017a0c7c1d383b512a6199c2ed85b709a211043728ce30a3205d42c24d07867a082c11880f901ea059c34d4d059a06250c42a82fd060a0b9404f891f111217c42ef85eb119225344a7833d041600fc196823101961a6a681c5ef127d34063b1871099ff082c19e832899fb1b9c5a74be789e6140c4a38be7111133ee3798b5a99f3073c0ed87d90ada33de04d82fe99eb073c5124cf38c7e0e6a678c55d0c7a1b2a676c66719cd31f60d18cec9693176c32a866712a60ed463e8b490dad33be2f5894e99db064c0354ceb8bbe2532674c6f909561a5a1e5cc4519ca0f2a660c19f186d08fe1e9841f083a330411f4ce78afa1bb436e4ce58cce1b740bb86de99c7250c5234827855208c23c1c2d30d211c7e1d883b30e621c7c3c188270a4614b465d87cb0582338635286130d71209e38f87830d761afc35286a7104e2a7c31282c098ab31541904cdf91d218844a54cdd857e209e30c882699b7153c4f14cd9886611ca66bc60d09a611243494cd58da629fc1914cd3816a2a5a10bc2e50f7229d43d0821707ed334629186be999f16c42da8212999b148c665c6a70d75332630c86be842f0c7410b82fc998f0fdc1ff8c8f0762063454f4cc5860a0bf405087d899872ccc388856d0fb2026417f4cc182ce0caa657c1a303261d4c6574cbf8c361afa65ec3b707722a7a65cc42b09a9183e3078cb899770ac44138a9f19731a9435c4cb7950e2ed265ac09709a132ce05a84d0996304b41da8a44995f2d0420e4cad8c921b2a069c4e909c605d40694cab81661342355c6ab0d5a2a7a654c54509a1329e31f8ca5872a1b12651c6990d1e0a641a54ca1830e165264fc5450d8d327624386c69937068c16d842499330a943384c9781520c1264ac54d0999324e31a847295370cd454d4aa995521342648cb650875172e26a85cb0d95323e1d9848d83020fe214dc4a30919071614d81c48603076c18042538152323a0e2c1c504a51a6e16f869a991f0ed44084c8d85ca0ed418f4c8b83d60dec1874c898ad605ec2d44c8782ce034a642c4ab08b5320e05884d0990310ec26646898b5216bc2c0868898ff14fc2bc85a898fb0ed418f8c7b8d3a1b4a63cc2ef05e215b2627c2d90952313a63bc0b3173131d621b84d298e32a4c35f4c6f871a1092635c1e50f2d319635c8a4905f9317e16b8387084907c60f88a5e98bb0d6c04a874d86b20d6c2fe81050e9a1f2a5eec5b113f920ce5ee883298b719543684c5792fe11044d84c478b6231062da8c26987f15ac5da4c35875a30d41fc4c398b6a1e6261ac15306b50eee1448364817f0bb405f83ba985f198c36e4c2d85ae0052157c2af076e0fda56ec1f115b9308e06f825490070ef436946278c4e11944014c218b6a1e0260dc5b50e9d30662da87a8982f27244de86ed13993056282897a8e1f1c3c29e4c0982b60d6a5fec1f103d22c023edc7db109d2b66199842515b2107a5f8c1890e212fb645084ff13592f860bf83f887770eec18f47a58b761e924d0c9a108e52f6e2f885e917b3269c2d889a897af0af41fb4bd1931a11ca5e7c50313492f263b5891486af2f041ab4bc7894a16aa4cfc63f0c92267a5e0c6370c86267e4cf847286af27244cc8356968f18fc5a34bbf895616aa5dec8fd0c6e23e25d9c7d90f892e461d38b90837f06fc1944bab830e0fe25d1c3af10c52db65b689d70de627125b6c6e90dce27025a3c64513912cc60bf83ad07f12cb63f3849e965705340644ac38d5e0584561415782ae056436a4afd892612443684429885211b22b7c6af0ade2b0a32cc6af077e19643694ae991a611ca571c3af0da929861d78a6094f729ec1fc4ad987a212ea561c3c10da92af62b5851e955b18c43654a83875e2b1253cc771140e0c124abc95708e529de12a83af16060fe2537c3990d95299e0e88a4a94c70edc1dc8710921b24342394929925211ca530c6af0cae1b4a52bc5b113a129565a789b494a323c41ab88fc9453218c3d88a0714ad27fe04f82fe8147028c17f427186b60bfc07d827093d727442dc87a493d316c44e549638bfe0174405857491b30794187477797821b5211ec89d0b721e8a005c5ff00161ddc11e4899820a2b0c063486385660fda42eca870da521261d386e0906b08dc5144833937a17c446c482991a22334514416d82da035a413c2b10c1e2a7a411c4b10dda1a62113c1f50642))) (q (q (ReplayFast.packedGroup 6 0x1b262aa83850d91353e1bf83109a9307dc1914ba583d62e925bfc2ed1a91224e449849709322dfa4ccc5f1133135361d783f8931b25e424b849909ea263265dc2b5153d326e1a1894298fb0b941da831c973b29d450f4b858e3229040964b7f89ee2636271899088cf263427e846712f11f563a8879a8bdb0cfc18d45e586ee326c1e48c7c8bc3346468f806a8bbb0fdc5208b56869b16e40f342c586ce237a13fc9150be223120f3c381001a091c6a78b7f04fe1f540f384170c8209f20f3c3811a9e091c13f87d5170a2e740f385dc84ff2dfc1c0800d173a091c6a781e704fe0b145dd85e484ff2dfc1c0800d048e353c6a685ed04da0d340ef8b8504fe042465d434d801a35341c08d4f16fe17842f6826d118e232c1c085ed05520e9c12381c304fe121c0a780971aa22314057834d061d35461fb87ad960628722f6c2471aa1179613e86410bb917862f28381173a091c6a781e70f5a17822f2c381173a091c6a781e70bda17944e34b7f973a2dfa2f0c9cf0bc227220eac9c703aa245a6adc13312b1355e46a8d538be2269a65dc487029519ce5e186d485330a643394c93973a355c6a98c93197627526a9c2471a9e0e046a94d598bea236a6abc1c307022e741238d4f03ce09fc64985eb139535562f888e0970b00345dd82d117090fa62a785a683cf079c1f4827e8f5b091c1c0836906de05bc6a7800d173a105c3d64d53838609fa6a8c1c304ed353e5ce8d4e992719246494d4f80962dfa3d6c27d0c821eb256dcb9d15b6352c5bf45dd8bba353c4e385e51391353e2f085ed139d177646d88df0bba2372098c4cd0262134a56dc5b5048e0e045548adb099a04c41b74adb848e0e0421d848303862b6a6a6c3810005352e21985590999327664e86c49a930ef418e4055940e28fc02a82fe953b11ac54e4d47814a1f625cec381021a2e7223fc69708fe1a426a2c5bf1901350e0eb87d89a8328344158b569a7f04340a54bef97de24aa69ec62d0d9134ee27c892a9a731b5414886d09a6f1404492424f849e0db2494c5590a8e24a2567c10d06d502260148425083e0a5c0448ace97cf27341da893083a702bc5f341cb83a6072c51249e593ca063a69ac037148532ee320862f13412a6e2a286c2903b003454d4653801a2072326c64d08d6194a657c2bf19752c6619f8b18940b0e346574571892215c2344ca050d112d6e19c8b5a885f109c217481d867a20723e7c3770f9d20a64218828964b00b459249ff85ce27fa528c99f14a12f0605a8796933f18d44cf4bbd8c622f025a3cb47177923c64788472888b00bc2224443805e110a1d5c3f707fe0eac0c687109a6714642c44d3187522042697c6350d892e7e5cf87c29a5b0dfc3634d2b94921afa694c0610072035c07b4d1d8c363472693c0f309a603d40438437008112d623d84b496b72d6c16d82c91a452d6e1058b5a9a4b00ac01784e89a471d4c2af806a9a430f1c1944d1f840e0f641944c7d883a107c1648c7c9a3b28fc35f4d1b83c2309a68cc32d02e60ca24a8c69912a21a5a68bc425083a0f5463e4d159a160cb2554caa909a500b6015802d0659344e2da895e85c708ac42a82e29a23081c1f183289a1700b459b4d09839a28920b3c61b025903560b380d496b7283c5ad465d876e19743694d0789061a62675c1e10f4533a618d87a899c70c3c66cc1e10f21332e1878c1f83c22c025f3c37d06212efe0f0874e9773120c21e4bb192b20adc4794ba792c20adc47d4b5b983e08c2510c7310c22187c3e54a0f805200b411849f987260c324a8c6030695119e2338495092e10f42284943807e08ca49ec03d046522ce02080f68faf15ac3eb48558456022411748538152027c44a46a58d462e9a2b9c8b308e50926317824888231a9430886b8865f032c19741b3927a2544208894910a615cc49d8117128621542f785df0bd624fc4a6894f0dea0b740d9891f0a0622241a2803f13f208c43c681f5041228cc3e183a70f1e1cb403541b385ba0ce410589f3177200fc3a98423065e059c0d9493d8822252429888530ae624ec2f785df0bd624fc4a6894f05ba24f44188a7513f22826281888893f30b741a2803f046627cc0e48b53123d24f635f86bb0c1a1a8c6248952882315cc49d8853127a1bdc08b894310aa17bc2ef85eb127e25344a784ab05ba2c546748b5b0c7a18b43348473149e15045df857b082124f64298573127616fc4a1885512a217bc2ef85eb127e25344a784ab0df20b7458a8ce9127a19843348651149e121c2d7493d9276250c42a85ef0bbe17ac49f894d129e12ac37c8b1519d218bc3348a4f002a251467185ae8f7b149c665442f97621ef4217457399d615cc429c5f1119115ce2b98945141e340c01f8573128a13e44a484ef0bd6251c4a7870588822aba2b9cd03128621542b981c903aa076446488e90bbe25345108889007e214c4a484f30bd62f9c4a3894f095e110416984e309d208b40ba870490a715cc0e781db10a624f40e481d51192177c4a68d031442222401f8b61123e0b940ec88e913f20bfc04d8a25012e00fc0e4894310aa24f44a085eb0b86253c16984ab045a33ec104895114d21f343758d0693f300fc5b0891f128621543c68a330bd6253c169822d03ea08243e183b512a6199c66c89f900d625243768a0899b334246884b61867a) (ReplayFast.packedGroup 6 0x23b41a6877a938b28cc5438d3483d307a46134989876a0ebc48f480983d21dfa077c0ef13123454404498981de2cbc4e2880903f614044c44b2f81de2cba6c6c0b118e92cbe47185e913a527d619e85e19ada27d2077c0ef1b1a0cf42f080291ada185c5974d6d807e02cc18981ef15512cbe6c685e1007e110c55285688bc303bc6c6833d0bc227d605980f5062600ac4fa4a4b94760cf459745e18bc23632077c0ef1ada03bc6c689bf067a34544f6803f1c09178668a85688463177c4de40ef8bc2363419e8e43005a345407784f3046103be2b4833d016203bc06584f313da244401f8dcb16c203e403581c902f6347c704894681df02c419e80f301de2c922f0cd8d1a2a386a118c20b067a22dc488818713da00fc5b0823103920aa47048a4b128e025c2f0808b01f12b7e01f8ade9c971a6c1184e439c86392c2ef8e329c9734546c64e439b1a0cf40168e4308862a944f64e439c863454724c4f31365391e0678aa51c8b2c843ba4e43867a00fc29a800e9c8314dc67b8e3f90620ae271ec5450aae383271dc0b3155138e61c188e49c6f0fe43d787b1150e281c01b82fc9c6b12bc22c4e15874e218a6c6cd8d106738544194e318d4a20c467bc7b914ea33da110c1d10442218a3bbc0cf0eed36367188e151b1938c67188e151c5538ce27989b49c63385406784e90eea16e42da8e2f8be2271a716c1fb119d38ae2798d6f9ade26d2714c5011211389e47d81e783ce309a712cae7057137de6fb89169c4731d44de4cf79be6072e0e582eb19ed37ce1578df107f237cc1ff432d838e0cb2710ca450d49387e1bf830e9c3b324c3cb4087819e03d40798087164929be2ad8a6e9c3713cc4ad4e1989e6235a70bc4f3122138562f4877f0b6a005a709cc7511b50aee15d87109c23163c1fc4e0f8b6a1e42706c5b308e5382e35087a69c132e8c6a64e0783be08a416182d100d538162ef89bd0a6a1ea2701c3f907ee01e415589e49c030cf4671c37f19c52cbe32f8535165d03be01c819d01dd3456067833d1a292b8e3578ae29bff0fdc1fc82bb13c937f622184ec8e031b2c36386370e0101ce03989e49bf70ad41ff4dcd8052373208ac11502de05126fcc2b307fd37de2dc8a269beb06cc4a54df38576298a6f8c17d030a1c420e5c1cb092d37be4a28ded11e535be2f88d6e892f125c17e4ded869a1e5a69cc0b10f2d01060308169008203ba14cc5db0b6e0a6262ecd3906ca1b425d1cb03143d299e1598a668663074450f8b031745084610883d9066130266048c5c9bd70cf40678b21184d37a627c89a89bcf13f44954de58a02233a6f1c50112f537862db847286bf09ac1af4ddf8b061b926eec1a9032e01aa5c9c0cf172512ce2c186dc811f023c2594ddb87620ac41fb4dd987061b126ebc43508e5375634d89f29b9f0cf46e7426b85b206741354dd38d1e023c3484c5998b219fa2afc06b17f6157a6e8c63508e5373e0168bfb091514d610185349b9700ec6e54dcd807601aa6e5c19d01f11676348859d0d253726154869297230fdc5c8821c877717ec1dd4dc7947e0ae26e2c4431549370e324855d0d95370629f87489b7f13fc4d44dbd8dd21b726ddc097099d36e627f8c149b6f0f743584db58f8e309a6d9cd6d137d040e5298621020536c662089c69b5f16cc21c4a239446171a6d6c6e70d8d36ae2ab84729b5331b44e485ef130931b62f98c6c9b4f11446d2c43308e5204e06c88129b471bc43584d998aa236626d0c5f70be226026cfc5b90f1136762808982887310e42394d9b8cc611ca6ccc6430d85365e27f88d49b2b33b42214d93827202da6c8c54d13c5363e31b8a1a9b1b23742dc877e9b1716e4692800e9b1300b45164d878bee17d44c24d858a0626fa6c1c1510b0d2cee335806a8d1327ec344423f967600b411f47fd8ffa23b26c0c3a707f135fe05b84d29afb15146484a9587322a526bdc595088213aa2f2c34d0efd119e23385e48bc3119c2f0434d88ce0d320f3c46703cd0226233808896b7119c5ad47f988ce1fe268bc4671a2d291e2338a469927119c6494adb88ce2b6a691c4671a4528162338a048797119c1e5469b88ce1a6a56cc46715b12d062338b408ca7119c32947cf88ce1f3a239c46708e5206e233881a8ea7119c3a9426d88ce09b25fdc46717f509be233826e972f119c5cb474788ce1d1a245c4670915105e2338416964b119c59244bb88ce12ea50dc467143529a62338a68949f119c527435f88ce0d7a1e4c46707911eae23387aa80d7119c03549fb88ce27ea6bcc467069a003a6bbc467069a2b223c0c9d30b721e0208ac145029e146c08a4d758a3a0daa65cccb90b8d324664884cc9ae716e43cb4d718b721e625e2cbc505f92a062a18a809adf16c44d94d6d8b721ea26b5c4ab08a135a629089e29acf2d1c47f863b13a935962208a3a918326b446085590a8e26823bec5b90efa2d626b1c3830d9512561cb84949ac30ea41fb4d51831a0afc1ff4d47859e00524ccc03f1551264633e83f6931b12e453849798d52217a469c619112714e435f44df89be11b242fc61b0d71126619d819f0835125e6a38304892b02bc6a8446f83961f12233c89310be11bc516846688df1254469846f1319125624a84970932138c4c884f512f2114421b89989abf0cdc1894d5d83a20c126a8c3370621)) (q (ReplayFast.packedGroup 6 0x29741b8421992ca23ac0ec8bc4838f25944ad86ff11e2134c2688437086614844af81c70ade14ec49d852b043220922b7c96512b61bfc45785650d4a146441280371615071e47581d90add06d60138e1b004e005c0da8ac90a02255401f81c3038e08ba0dac027036a0394564850112aa2d644b085df1a2506d6013818d09a613442a2855712ae06d421b895f0bbe2cd22b7c2e505fa1e3410cca33150e1eb20dac027031a13442a2855712ae16cc5544027831a005c2f08027031a03bc0da8e1713c20ed427989ed13721dac3df84e11b1a26ca0dac0ef004e06d448d858f120506d60c680ef004e005c10c83b509b2164c01f856f0ed625d443c81b48adf0ed435586a30add1aae25f84e1016213443d288c08b270ed42c9876b1a4d164e1da84e1016214044c38e111c49086642889370a02249410c88ab0a62061c352876b106220bc1dc83b70f7229d43fa83ff0e02061c4938923109e1aac2ef807d1af624ca10cc0b10432164c26847bf9c2204b415c85c30b22163471b45939262164c4944027804e063400b85e186861782013c0ef004e240c42683b50f7e22a40c384f307f224443d78a33150e140448484eb122e177c5a247bf96860632013c0270f7e063400b84f313da21944b6803f036a2d0c2704027831a2d0c3df83b50a0213840c38bab173e1ebc3d8802714662a1c5038b53143a06e404b809b014a13442a2883912d213ac63a89710bbe25ba41cc3b517561ebc5198c8d017a136406c856d0e72139c6c180c68f7f03bc3cc85b51262177c2dc89328e0328b449846ab96661c4467c84968b2716dc2ef8932831b03bc27c892b12b206344d6858f8d460ed42b7ce110d7616342c88a7b176915a615483f688f300fc314443185ca050a130c1eb0619063669d801709f225641da85010ad225ec0c68adb072e0dfc45a89450d5e2eac3d78a33150e2dfc36a81f50ad6197c01b8b4b134d063600b84f90a0225ec01f84f312b234ec1da896b10c2036448781b5116a06341c28260836b0ed406c8117030e2eac5cf87af0f6207d45198a07191a2d4c50e80bd0126072400d81b9012e03c42b6822d0e72022c06381510369063627c890f002e14044bd803f09e6256469d83b501b222d40c68261928a15bc3c687af143e35346b081c90b1e0aa46828a7e831b13e4487850112f615a44ac8d3b076a262c4b588610e0202f43e4879b0f3e28cc53e8a070f5e20e444c88f3031a2d4c64783f907ee075c0ec826104be163c2c8859305561b5439886ab0f7e10c423c470196b226a42ef85e3134e26ac3808cf10a9216cc5e848998d6638722b7c6af05ca0ed45198647150e32341ad856f0daa0254289889895b70d0c56ac31b0f2d2ab61a18ad48927124c24886d6950b078c3cc49a18c5a11ca419c73b018d085e35183b5042e0b9472a8831107628a435d812d0a1617d436985330bf617c43134017802e20ca478c965016223c429888ae91e3025c629467394662a1c33987c88f5b13ac58546ff8a02255200bc017184914ee56d8ac882df0da40b7836e811f23c455688f8802f005c29d8e1880af17a46b7401780ae2c9c0778017011e231c47088c5076a02cc26885210f5a236c15c88250a02177c5198a87119e13ac46e408f802e1bfc593805701de023a132ca33150e0c7c5e18bb4811f09941da85e9011e045c3b5891b13a202cc26884d3153a12044d0851909c61104693476b830e3882047c76b09c202cc26884d3090217a42a3808f0be211cc2db89c6811f02cc268854709a612042f48439086e14044c18d870c561984347808f0d211dae454827f0162134c21b8e28802f2c9c02b876b118a02cc26885450aae2ba400b85b711b9005e00b85cf0166134c21b89fc8ed72c9c02b85e90ed636842f8827f138e02cc5ac844109a2033427185450b0d1dae2f485010ed602cc26884d30a8a10dc21c85b71305099648182650166086202bc0571c32015c29dc5e91c55015e0778b2700ae14ec46388e1150a1eb446d85df1b162372542c097016228744528a0d10561a923d6c4d3086e379229dc53b0f5a2a141da8e571ca92a162f889ca8f5b0ed47188a85030e025c3d64e31950a34de05884e0950b0ed426884d30a4210dc5428d278a02261a29dc84f1246249c49b8e31115602c410c82658be224c210cc4d3086e34da02bcb2701de2d0c10c88c7114a0ed4172818707f214043d787b1119e28cc5038c8d05fe02f404b8056843303bc13283b50a76061c5cf83f90f62281c10c8b528a772c9c5a1853b0be222ea29dcb2701de2d0c13282e5076a0bdc1a3853b030e0fe43d787b11466281c64682ff017a025c69342658bd224cc2f882649c2320944188a870f7238445da4b7587322dd20b7c16f0225395e10b88310b1a0ae253fc6af16fe29fc36a4e55876a085c41d8bb49ca718b45e84a27869a289a528c62d14a1393e1a68788964f393c5934c7b850a0a2463d831c8eff19143bf8b8783ca2e1a728c0a90f5b1eb41fc4e4f89f2393a29dc5e90a7506360c683fd856a0ff2727ce4f0b62355a01bca87146600da727c5e9135100de22086cd017a00da71fc28f06392a1610b8e3e89d711045428037863e13ac01b4e4d9ae626a269dc0ef1a7536ae2a28daa9c8702a450e4e05948a0ae26e5c025004e0c8a69ac5e5118501ee03d89e4965f) (q (ReplayFast.packedGroup 6 0xaac3d6477f807e1dfa061cdcb018526462138990843f082c10f477f93ea292a247c3830efd01ee247807a8ffb1bcc3fe4bf18de62fc26b7c3371c8d29fe1de8a7e808305cc0204d6d866e0c3a6b3c00d1c0d2fe60d58bf89acb0e646e14701870a1c0213cc38304f1350e01e8e34970f0dec5c34b9386762e4a26fc58b09bd350610a89fc9a7f1ba46cc4c938b7e359a2f6c38b0bd92e961c38ba497a7121421d45738d6615cc2aa8c9319e115ce5e988bb0aa215042d985729a57178c6fb4a0f99d601cc42683f115762dc419e85e30bd6349c05482e3141e0fdc3d88cc7140e0f6c1ec802d060a01ac53481c9007234ac42a4a0f8be6178c19e82a9141e34ec329800e975f0cf44ef8baf1b5134ee154833d174e2ebc47642e3867a0fc412b89d90f62331c50383db07b200b4182806b14d2072401c82e31a570c9407b4d27867a21342778cc707b60f64016806b14d200e407b80cf1c022442689c039045134161bf8e38966b2a3459a4cf195661e22047c08f0c8623e25e9c8bb1566229a04ec09d177f0bac17f4b3589de219258ec8d71c5a2372564c7890bbe309a4f8c889066e2a3c277894693d70dfc19b836917d627c470f49e98aa22f4a4eac18507fd264624b8b3505fd25d64e885eb13d101ce03989d50bc627aa2b4c937151a25d2039c4ff132215a448c8b1d057214843518a6d117e01cc36783f10dfa213444f81a1159213f426285a9130a15ac01f8bb510762a1c3dc8a750b260fdc18289350552072419e82329593264444f80731592302a58ec9910ad224644b9899d10ea1a8c0398215109a162c4128831150e1ee453a84ff09de227c4db8ac90da60fdc1fc828900f2055c4f287111406050c6a1849695930e9c1da8a8d126915a64c88b1d109a2644351856914da22fc0398343159200fc27e89848ad301cc1a18cf1132220c43dc84fd130a00fc5df8569046533c64c88b1d00e626441da8935066a391c60549918d4633c44c84cf9858601aa678c4ff19d70ed40398ce9074e178c2f58cc699d335c44f34991932220944188a870f72322e369867b07ed0aee1a182ba83a70d0c0e98c8b114d1fce15b87f302cd335601f8ac891e323c44424ccb867a2fac2454cc789de2dbc19e8a8d065232ee10589b4932304b44c8870b8e161eba62bc4fd130d01ce62b8073139e237c2d8836680e7315c2fa86328047008c0394c578bc617a446f4c4b8a12127a50dc645143530ce33e812c984b18fc6ec4c219b3e271a4d0c9a11305307e2a08dd10c9e181c0b74c19872a23b25f8c37f0d8a1b1c64e8bd58c5a2f4e2a08472800b0e540024bc38a8215ca59bc55516b912462488b368b1f163c1824bb38c1a04b20acc15913c92dce0bf8bf0961720944188a870f722c2c5da4b4b86b22d160de81fe966f3954493486990d2239259ac01f0fb12c9e0f388bc96170abc1fc81591bfd087e103821f0d2e1a64316834a927b1a6c41382070455209e34d893d00d50fee2a886c2841305ec53483fb0412209a566c66900d52b260d080af01f129ee01f8d6494bb11145574a27807e12ac3798c85177210f42358ca293f300fc1178233052a1a6c53480cd01ed27b601c80f893c329a407b49c39c8e270627789b487d70fac18949b194d203cc07c80cb1b9926862dc877a932724fc1bf831b0ef525fe55789de87fb06141fe497589de26e24aec6370de6286a49dc445155e26da497c44309ca25f215dc1eb057524a60168b371a321a6c675822a9243149435d491391920df4452480983de2022478c88906f6220a475c1eb183d096e3518751147e01dc12d86b8909b1b3c1f8884c9183322c66548b99176393c47c48af850a0a2466a48a98b6a2c0244cc34d0f4521e631d869890d3289c45448578caa2dca321c55d0c85213600b8c4a9073110449647bf8caa1a4a321c6430d951eb66708cba8f0328fc67087808f4b14dc7024781940e015417f85251765036e06d8a1c84f318d412582788e03152469f44df8a06312c44a42bb815e27e2132c5f111c5005e00b81b5984227342ef8780831b294c3108d2a81df323c6708cbb198d009e3dc8a7507fe072c15d4017802e009c0da80ef031903d63108cb081df06d401380f513862574077892f0e0226fc132878d104a2d4c09685c317a5099617286a3076a28cc54387c9176a099426f89b08e031bfc3c68a1d012e179c2ef8e2312fd1bfe35184468d5710b405384c8818731e406145938f1a209450e858f898a0ae2223c3b514662a1c5668c7c831b178448940f581de009c4978017088e244c0c6894905da25740da834301660ed46b680f901ea05ec05e8a98888f03bc013892f12ba06d400b8447007e15bc4de85eb0bbe27044df8b431172163c16987a903be0814116458f937a0bdc1da88691326085447b81d916a61e345068a330f6631f41fb83f903ea0aa414282b502fa08b438881f30ec606dc0ff456f9c7a278a223c02712fe179c2f78bd4843318f44d0418d868606320dac027134a005c0da803f09de111c60c89bd0bbe26fc62b8a3a838f07645a9878d141a28cc3d987c907f2055470141b5804e30cc4d2418d86fe33a2013c017031a17840c68027120e03bc49081b509e623c417281c7074e0ef449d85010432255229dcd4114a5086642b84d309a210dc219852112be08646bb85650a36) (ReplayFast.packedGroup 6 0xfc5b348398bbe17c449988c7007e13bc41c8aae84e30e9c19b8b61024609c22e2c143106220ac34f8a7500260c142e284c8898f18845ab81d9106220ac53a87fb060a131c2e34c698bbe08f25d1cba313022f8627e89a697470ed45d183a717c231465db889497c32f242614b2d95fa1c5c5968c5c97930e9c5dbc5df0be217bc4c18cff119d2e8e6f38924912f09e446444c389fa223a138c4ef074e225c19b84c304e12dee2f7897a96c30cdc547412181f6048249dc37f0d95230649d88c096bf070c6134b4b9b4a1332588c473160716ec0074b0193c616cc5234ac38b621112559c4ab1a862da2556cdc116d129c64528393118529861dc83b71405292e1d781d917462762521c97b011e2612276c4ed0172147a507c6390b990eee09682b908ea142c1dd49e183de0cd45bd49c5825a0ae467084750e1d270e31286130f95258e25885a691832d5c0ec85dd10620aac46087b917c124ee1db83b916ae076441888c10f7229d41ff8cc516e5180647782e70d461ebc2148600925320dc5da48ef8306027c53b460185ce0ebc35187af0f62191c5438a07147e0d6c5da8255025a14ac0ae851301321802460cb57056a20c43888a7519891d860e781db03b21d82453c6410d311d865038a3f05fe04b420887bd05d61d82410c0b709a11f6e1a68bc08f2316ec523476f8d362e523a5c1991a1d083610683268e271bcc5a843db867a0f6c1ec869b14d201ac01c8bb701ed1c1e3d8879b106e1c641fc87c300f20a141cc4701807e2abc19e8b6113f21112356c33d007e2a345698a5c8d572d4c350c5c30259196e5818b528cb302c454b46439bda22d2300c4750e9917fe27084ef09fa02bc0d080f3010e032c46b897d19b224f22b9c4ef0ae216e43ba8aa50f2115c64e188dc891f123c11e44c38be212e62fb84ef081d123e27784fd0be2311c207c9c7136607ec4c04123820e17a409143478bce177c4c041239b12048a147c4ef09fa0a3c0678d6f151e00b446783d907b637344f0428f91ae25f401f893a824713bc2ef88db1ade26ca083c0730bd224a4440405d81861ebc1fe83f907ee05f4155873100ba1fc4406876d020e20ec3d083ef0929041e36986d50aea118c2ff849f00ee12e470540c385da28cc3238a8716fe01dc369828f0bfe12542ba876f1019029e05382ed0d46023c3d28a6d02fa061441288311466191c54387b916fe01dc3698719050a258a053c6a30f4a14dc536817d030a2094418882b14662a1c4e287b90026290c6a486d30cba37cc178865b0e76030c06340198d4621342c5808f0f4a14dc536817d030a2094418882b150e1ee43ac80130da61b5438c828904ba017459987eb0e96202c2ba8463093e12e453882f118f2041c05384c90032048a171c03f155d030e59984b901861aac2b842bd9372033c450408f89fe023a13cc33515a509c654783291976235a047c67719d617d404782710f5e28cc3238a8709de196415e4271811e09e4171884d0b1619dc675807309c215544ec834716e2068455d82bd162234ac17287070d5e123c6ed840f10761e341f78270891f1abc645440f950e124c5198dcb07ee0fe415f8399898627921a3c39907ee0fe447788e9108e239c15f82b105da1abc4f2840f0ae5023e13c82e30cee33ac039884d057a2dc404787af0f6228cc50384e109de17ac0d084fd091e178c5e487c9017a0b941f882ff012e03cc0788347007e28bc6d4408f96e2213433b807319d617d430081a10aaa0e142f185eb0be6276469a86a1070a23ec47c88ed011e190c01f87011602078c102804f010608b2300c2790c011a861a68cf0898705540ab869d063d09e633b8ceb04f20af42fa84c30f5e28cc3238a8709de19662f585e3189a0bb435780070cb21254561876d0e260d6c04a80c689870af413c867719d60fdc1fc8ddb0e0e05f42fa82bd0cee33ac17686af09de178c33d86d310761e841f7800706b6125404a876d0e26031a24ac2ed0d5e2d2c5bf42798cee01cc13c87b1140e13bc2f185eb057a123c7218bc8891f17ac2f185f50cee0dfc5b784fd097e123c2d888db136629ec4c0448f91ba2ab44ef42bd85c619dc674427985c619dc675827901520fdc1fc817d057a20ec53a8a1d19d10af615882bf01520b8c426858b0cee33ac249867b0dae1b4c34e86ad05fe1e342778a33093e1f6c41042798cee33ac1fb82a9057a0adc13c867700e60adc682848f1a560d0c460448f8cee01cc15b82bd05522314461848f16bd09e633b80731a0a21344428881110607ac13c89e915661d5a171c67719d62dc450782e31a761ebc3d887b3150e281c24a87070d5e0b9c12a84c30d41125633b807309c21c1c27784950d5e298427e86d50ad6360a1aac49310e20d544a64573892623a442383558d5e292a171cb7115760cf4507867719d601cc42684e103420e141aa85e30bd615cc69382e3005a347c04b89ed00d515ce45385e30bd615cc62848a7870a0e0c453440f881e30d2507cb710cee33ac5078abb1a761ebc3d88a87140e13bc38385e30bd617cc35786d50ad635dc6348d839222245c4848d7b819e1b326bbc33d1ade270c4be89b30416197a69dcb7115760cf433b8ceb07e20fdc15482b70bc617cc5d78d3b03da08cc2d8803f182535c647d85b91601292e36a815987f20fdc03c81588f5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c5f8894b00ba173c2ff4209811e272443786a3086213bc27e8915136626041a189f9037707843c4418f806e07cc49882110bd2218c4e387af14662a1c6d084ef09d626ca01bc209031e08440f98037109a06ec27085df0bde20e44d04209831e09c410881f30be200dc047884d037608242ef85ef09de0bc415e8e43053212ac01f8cfb08b223ec22088f485e3237446782f111ad094e5198a870f7215c2104c1bb031e09c410881f30be200dc426858b08c213f42ef8253095600fc22c820906461ec450384ef0732076464b4399922e1104488432389561bcc1cc4209895600fc22c858b0d9e0d0c513844104121ebc5198a871b96124c02e84ef19c6251a104c4ab007e116401786f307ee0824154832284a725dc42c805d0972242417280a91ca2094c50e817d0f1a28342778a330f660c741fb82851be21cec3b180c7001207fa25cc3431325017604786af05da0172230c4fd119e177c46e82f109de235a1ccc3f707f20aa40bd83238ae62b82178c4ab0de616dc2208c110e4211645748dcd0c7a19a434742ef8152287415ec78d141a28cc54387b30ae106ee10881f30be2023c46f80370bbe273c27e8a43011e29ec605418f84e208440f985f1006e213403982bd00e6063c47085df0bde11820c7c08f0b161a8c27085df0bde06840c787af0f622a1c0618a3f176a2d5c15c856b0a420bec25c418f89de177c351808f07ee0fe403c8399037620ec41b87a1147e0ae4260872b05de0bc4191805b115e063c06387370eb50c8e03c82c10f0e1e2c3b1875f03fe063c0aa8322837701e43698157051206ea1ccc3f707f201e45ab82ab104a28cc5438dcb09260e6215ec5df0bde1b342c583f707f206140be86c90d46071c15e882505122172366c7b1147e071c364c8e108c327444c384ef007e1c144dc42bd838e13bc4128a33150e372c2498bb504ba0af43f58461093d15c62498dcb07ee0fe40c2817d18f6280a138c21103e617c401b808f109a24d446385df0bde13bc499827112490a6614c8908897322c4597893e838f1a8c5364037811e21342c5883d1122221c44f85f1006e1bcc25c887f0aaa2dd44418353038e221225cc84d07e2023c44f8881006e045c37985df0bde166444e86cd111d00de450883d111a224415e887f1102023c44f85df0bde166444e888f0b6e11042558d430e4235ac55784730052154c24184b90f5e2a1c61f803689730fe41fb817b0552169c349857f15990af6351808f14da20942ef80c30031087e41c85c483e7213415e8571043e023c4e484b903e6236a2ffca270b8b13f44c041f3867a21bc27784fd136626040678d6f13f212ac5908cfb03e512e62f484b88ae715043a444c78c5a2f0a162c3f7056612ac37983f707f20aa40bd8ae10b5a15042b586d70caa294434a429998321ff210fc6cf109a023c15e85710bbe17c42f784ef05322c74379833d098e00b4255803f0e021d2c10f8e4a85330b144ef8da9136e2ebc1058441053115c615e808f109a226c44f86f30bbe17bc2cc889d111e16dc220872108e62d946b542bd909a2e8c15e85731176068427784fd1366260406781fb138e17a42b888da8ae72e8c039884d0bbe17c42f784ef163a0cf401684c7095600fc3a584590ede1dd2263c33d0bde25f40678b210ef50d7e4628845066e17fa0ddc2c10376063a15ecba30422213415e89cb0d4629b4277882513662a1c3bb42bd898e0d7c0d980a90b8a13f453b898702f613bc2f882bd11c215c619e8ab086bf048c48d89050d460d7c55a44c780e6131c27e85c5130e21ec2f888e107b61ab2263c12312361a8c536835f89de13f44128a870daa15ac2ef8d8282470cdc24781230ae5084610883a7076a24ac44a89a7109a131c6284211876a21343678211110e2f9c0478571126909c6496803f0e0908460478271075e0e9c42686c90e5208444a5894f120a06cc45688391a05084642683a70d92023c108835f1391084642686c904222f2241cc6f31715084604783a7107212ac35685df0be213bc46e88d7042235ea41cc2c519fe277a394c9eb13e11b260478271075e0e9c42683f11136222444f86f30d9213f444785df0be2166444e88810d9b11042db89e915651b2637983850d922b3c31e84730aaa34f2138c3b5074e21345d18271134e24ac2638bb684e32e8c42686cf00e609c45f383b50ae313f441c892484e301cc5d1884d075e0e9c138894b06bf13bc27e89b313022a3406784ab11b617a44e382110d9909fe1d783a7066e123c09188970ae109c60398ba3109a0d7c1d38c790d5a09c46aa80730d5a177c2f8827f11ba17142db872884e309c45d14c7997922e8e634889a909b1b3c1f88017109a22521afc3b5074e2e8c1af889b10da25bc4cb89cb134e24c403984ab0d5a236c24789151c8222ec0d082fb11b60ebc4a583b51262226c2f489c7180e0846067857f088208446e68458891f0cdc091848e86bf31e45d18c69076a0e9c1af892b098f17ac6ab86ad13550d7e1da8073107201cc1d384c719160ebc1af88e90bbe17c44a688c904160cf41698bac86bf0e9c356827f0b8a17c442288c306be22922e2c6a314da14dc05485c4898f01cc1d384c719171ab46aa44c7898e1ab413f4c79974631a41da83a718f224ac2ef8d5704f226a263cc3b500e609c441c4b678686) (ReplayFast.packedGroup 6 0x4d4037827f123e0654474427f909a016c03983b5026a01bc1d380190d9e09fc42888e7181e0a3e169863b095600fc3498aaf160e0a8c2ec8a6904260d2c2228675069a11c4508837105f615fc089427f874e09a654686ad042313bc27e897c832b0cf45f58b830072122a09ac3a70ad101be1da83af00e6016c09a891f04fe25040378904826b0ed41d3807300b60064426813500de30e41d38215011e0cf45468ad309de0a3c4884135924e2a34277898e80df1a8c02d83b5026a0edc0378537038e02a40a1883110561a7c3dc8a75002613244c8821114c504d61d38b35109d01be1da83af074e016c00c884d09de13f409a806f11562a3445b4135923e2a344a3406f80de2494546897c80df068435184ab007e32145578435005e1ab4491892d0f32041c2d3806f10760af441b41078a8611cc1288369026a0dc2037c56b0aee15fc36884730d361954315869280b7016c00c808f113e01764ae884c80b7023c44f8019109a166427e888f00b622042f4889d088216dc3908dd71ad5016e00c808f113e016c441863b109a224444688a100de13f444784ab0b321a8c2df81ed05a6297c1628693086a1ee432a83f90da605ec41b8a3f025a0ae429085250a66169c313857700b9016e426858b020e2244446883d114201bc27786a3011e06544408b0b10c617a409682b919c21ebc312852508ca2a1c596880b0da6016c2ba4195909a023c44f8891111a20f4450806f09fa223c25585990d4620fc00c819502a21a6c16287b904d20fe4442817b02ae07bc41b85b3147e04b415c860d0a4217342d384350aee11ca162c6a3106220ec09688570da509a635187b914ea0fe413881f3906e055a0cac84d011e227c2c58107112220f4450806f09fa223c255859909de21fc00c8e030f720652037c10710fe2284047889f1122223441e8019109a0ebc1da83b91112221c44c888303e622044f0888509de166427e888f0956065453a806f013a0ad453182990156075c18241958d4620fc448888d0b1620c441d812d05723384134860d0c4a148429287170b4e1f9c0ca849f0d36087e3df86d080df2134047889f107a223444888a1075e0ee41db8019020e21fc44483b5110e226444181f31102278444284fd111e1664351858b0f7229d41ff827102f6279441b806f043d0af653a8270853328943ec81cd05f909c651f812d05721894262830503ae1e02134c56b0aee15fc368869b0caa167431c862b08e5087e255887f13c2221410f85a70a86154c706421f8ad615dc2bf86d10caa087c0e485b308e610d4507421f8eaa29d413483050c1a025c2ce88410d3507ce00c85e915e9041e45086a3011e227c00c884d038e13f44128831111e2a1c3dc84ab043e220c31d81070da60fdc32a8dc8820f023c44f88a1038e20ac00985370d4616fc1d383b5110e07cc44081ed198e297c083842b110a02a45158142843f023c44f8019114213f4447884d0956071c41887b9104a2a1c27781170d46224441e85bf0b16087c3d28bb50da60fdc1fe817b02fa15ac32a82a905561cc42d386930fe2121c6258566843f22840e3883114ea1ee43518891111a20f41da83b9076e221c0f9888116de041c4428143192e027417481d70ada289459982119be237ea083c335020d07ce2f4823c831f17ac4d34019800a22540c788b50032269c42685eb135620e45bd4019800a26b400c88d5031e22d44d3886113162254108884d0b1607cc47982bb121e17ac4d5821f12561c1c5038a3f0d55087e2ef85ef135225ec01f821e83e700144d6818f134e21844c58211109a162c5ab882510622a1c3dc8bb502b2016c701418f800a2254108884d0032063c46a89a703e623cc2f589ab0bde33ec255897a83e7269c0c788d50bd626ac0f9890f03b2177c2f789a912f600fc10f83230cb624aa10fc33d005a1d2c6ea41f3934e063c2f589ab11aa1b3c56d837f128a1abc0f9892b0bde25ec19187af0186173c51341f391aa35bc4d18d73088a1dfc0f9418f91aa045c4d3818f11e617ac4d582d3043e243c2ef85ef135225ec01f8aaf1a1a24ac15e8b530392175c116421f91e617ac4d588d516ce2dea104c9a303e713d44bd418f935a1a8c4d3825716ae20944188a870f722ed4369856b0caa00dc5bd85dd07f212ac01f82a902f6321434982fb0906284a01bc5eb135500666a98005909a023c0f98037113624c44e480051176006446d818f043e272a0c7c8bb011e272444d84ef09fa26cc4c0803f155e11044e380a7122a1bfc2c940a78686335200cc037000a22ec04789c91136213400c88391b41006601b886d132e07cc498896f109a226c00288bb0342023c4e482111396085c48a80af003223e41c9889b10da265c04789c91176068400c88f90d4625bc2c58b0b0d761ae429085250a66368427782fb029e189c4d98577009601762fc847280331a8c2c5886316161aec3d785211b422a1c61f82fa800b023c01b89c903e624c444d8211109a017447c801911b608244e5800505de245200cc08f1392265c4b7886d0032272c002891519ee20ec0478e43141a36843d982c4803317a4053801880bb023c01b89c903e624c444d8211109a063c46d82091396017448a8e43141a13f43d983231301017601b884d0422226c0f98931031e236c10489cb011e27244cb886d0b16)) (q (ReplayFast.packedGroup 6 0x5a46de82a507cd0c8e17282e7123d0bd62c184ec85e72ef41ab862d13910bc6302847285df05a41f342eb8d8a0b663188472857b1bb42d1428f8dda2f92138cbfb032909a61ee8328820b0bd40824115948a1ae2016c02d066a2112041c083022909762a98bc684b727ec51e8543038e366a129c6c50d8615541cd42398882277a110c63d0aba1b0a10bc60b053e19c2109c63d07f507ee64e86c517aa36b20f9c4a905b2229a0e9c3c300d5071e4fd85531479071619a8a00832b1bb437086df0b022cea0acc51d1555050e4b68865153d04d630581c48247189435f40a78a663322039c6a7124101be179823900ed017637986c50d8e327459b84c680b70cd449e4059957a2ed2011c019011e306c009805d0031004e037801311c200642f48a568027004c0378bdd0031004e351806f00e6006442684ab0046004c2778059038e20944188a870f722ed436983f70ad6195415486930c76230c47a85e9049a23ea02cc05b002613bc011801900de01640a18123026a13842f480a702b22ed42b5824d1881056641d87b90f420fdc10d8b7f1819029e47a80a7122104d600c805b02b204d447388ab1206029e1c980a6826b123c09a4159925a123c48841238032016c037802300b2048c0a1c8a5118a230c53880a7815e2b4202cc84d00b601cc00984ef004601bc2c5814302b206540e980a7057220944188b0b150e1ee402c884f10ca17a40fd8354814f213402d80190b7e13842f481a1014e31320e9c84d00b601cc009806f0046048c0a141598d460c5c1728593092210a410b41238046048c00c41438b16234442188a5118606842f288c905ce029c15c88251062191c54387b900ee2ed41fb828302b1029e29084c505f609542b58cb70f19004e00c806f00b60ed400984ef014d004e1da802300e60064351806f00b6074c29b81c7028602a4277883110561a7c0ca8a750026132464b842b084e072452f88c3108e39020e9c3af0046016c00c806f09de2c240918989128e07ec2f4894c824716c427085e91c4d008e039801900de016c426858b004613bc12e81230442074c12986a3011e234442188c711920bb40f987af150e119406141f38d460fdc1fc8e0304b607ca091c21311a2048a12ec4ab0d46162c08b81c70f4a05f4412883102f6061454387b909262ed436983f710c615ac32a82890552210c17d869304ba121c24542218442094e43187af0f622a1c51f8bb5057213842b5852103420bea110c8a5118a0df405788090629074e277807306be123c0e9421390c608843d884c51b8d048e3518843119a09a43d8883707b5008e1da801900b601bc2778023014f029c09188c503a7244409ac5e903f6245a011c05b00de0ed42778195026a008a0cac8d1124e263c0fd85e9133504d61db83b90d46071c0a180a910620ba417587b914ea0c140e881d7105206146fd4023876a01bc00c8023014f231c2f48c2a80470edc1dc801900de016c426858b1612074405380cf0046281c51f858e8047074415987b10ee237e40118b90814f13bc00c85e9179901be039805b011e006442680a700de324c47f8c5705a612ac01f82ef16ce2c1c3498aaf126e246c0fa86550bb210fc63e89d10f3e1cbc2e9406f803201bc27e8a2e80df029c03780730032016c2df884d0b1612ac01f82ef155e00bc27782f1026a06540e9821306862d9c0f789f911e9084e472890503da0b4c176822d058a07d43d0831c83a71a8c10a808f0b26111c0618c4c832b1a8c427891f11ce0b4c5b382c512061ee41f782e707ee0fe461a8077028601e414189e4826b213402d801900e601bc277803f155e029c10a808f0d9e0fc409a81950882084c0e981c7104a094c41841d380b6074c43442138d4610c42c984e1088e389a09ac03f155e00bc642843505de239c496863b03da0b4c1478441045a0a8433a821307da09ec1a680610099029e053887b145a0062053c01909fa28bc426805b00e601bc191858b05e213bc09a8019007e2abc01783fd04e2029c43284611095029e426858b00de01cc191805b05e204d41fe8271003200fc6428435155e13bc0538117038e1e940be8825106205ec0c28a870f720af2245c5670fd6312a053c58b09c2029c482839905da119441d88370f72096c1fb44658d462ed4369865d0ba228dc0ac43fd909a162c191805b007e2abc01782f109de00644278923123e24b41fe890308c30d0c0f789f887fb1a8c13482e70f6220dc0a183db87f2055c701432380b6006442682ef064613f44bb432380b6006427784fd12fa21644b48d6f0b62242449782690ad624a2177c33d007e2abc29a8774826b006427e8a2f109a016c039801900de04d42c582f109de00fc642843506460f6c08b82ee87b721342c5805b003204d4178832304e21384053873e8647213402d8019026a00fc557802f190a12ac17884ef0d46213c491892d150a27e41a1890304d21ec441b83f70da60aa432a85c90d250bc627e86a315fa249c4bb8837150e28fc2c981c71216029c27042ef838e1e940be8825106205ec0c28a33150e1ee46e582bd976a0fdc2b582ab05f61cc42b387f1189509fe2dd847284e31a8c21882e50b2610a45198dcb0e0e09a65038270832b2b0c00c413584d204d427e885b07b504d601f83db005e2aba037c0730032016c1d383af076a) (ReplayFast.packedGroup 6 0x1c5bf80770da6024c0dc800a842f15f41b486e10dca1bb410b45c98b5a15ac2bf86d50b831fe458644699bb6234c21583b3053d10ae30787bd11a62a7c65789d487eb1ac4222430381c6321a109c15906d902de2a684d1042602dc18189d70a9a17ac4f189cc86071ba42a68a15099a10cc178427f92b613dc4454265899a10cc13f40b78a9a162c4f180b716da1ba42f589cc816f15344f1847108d2084c50a86c70c9e0e541c18a9504ca15e463f8b8d016e066408842658fca2732109c6f3142a084c31684731952025c2a686f30956285431f860d0b4a1c4c2bc84cd139a2404215826512720fd448e81d905ca288c18143f58a9a1bcc25585a50af2099449c8a150c7e24042bb89bb10fa1b1c2d785c102f605ac059838b06fe0c2418588a312ce2da44a983f500c60acc41388e284cb1bcc2a684ab0b4a15e42bb89bb04ca02cc27b88a284cb15343798a150c7e12ac2d285790e26273443e86c70b5e170413286f30a9a12ac2d785a502d6172419e80b68b931a6c314803f016d170609c8a968b471abc401459d839207645878232895f018c25789508b33128c22d459389a2134c29f8dae8b1f12bc34b4573860a025c65c45718b86184430f84970f890f063c688250d420bf21cfc3c106b6057436a42bf857e0ac44f24361877e32642e0429f8f7a0fdc1fc817d195d07b60f682d30c7621e452f869109622c4c13d82810c160a7c1cf8361032a0d2a2b4c2e714a515760c383fe877f15e46de428d877e0d6414686d28a6711a4238864e89db11a42388650898b080c6b34461896216bc2d685210fad0fa61f48cb2888f104467088f887d315642a38e0d0a8e15646f0827f15910e66281889c85331aec35f86a919bd09c6504894884b729ac17e423985ba192c0d78270838f05843e441438356377400b40bf817e071c06c82390dda050c5ff88050882279a11cc0d91031071e0e380bf10261bb40a141c7817e071c11c850311ed08e63768bff11fa141447684410bc623ea0e3c02d017e071c26c80d90dda15f45ff84e70172141411c825b01b6246448485e30731096e1f880d90afa139c05c8239069214145ff83a704b60a640c180df088e186c0bd8bff0afa136427085e307d2127412e881514ea28741cc8908888f261445f844119b6277a14cc57d09ce0ffc3d887b5140e1ccc14c861b18e2148437286550cfe127464385a6853324644c2848b143a272404b8c7484b70ecc1d880bd05520adc15a891904b62614172878d088228cc19081f513be08ac0f1874e8473141466982390306138211cc57d1a4a2ffc11c8d25056e186c63885210a3e003c26685b91b5e277a11cc985145a08e212ec3a707e6316212dc87512e626742238918817f02fc12d881281b7036c06e80df1021096e05f81c78a06349451689bd0bbe185c4df40bf817e00b41f881c709ee26e20e3c135038d08de14c81d7198902fe016825b017e050e27b89b710ce28b4060c5eb136502fe05f84f711e902fe12e80bf07960bb41d4846101ba0c7a05fc3cb0d520fc406c82ed07520fe423087af0f62030405f8647147e263c433835906b6338435d86b9046e143c29086250ffe050c255803300da2da217ac3b105560fda12ec2f504b90f2e27b892c85eb036427b87ff10ce251c1f083df04de1a6c1e584451a85097627b8867145a26cc2ef8a5484b704d41f881c78afa139c6928bff038e1ac436e8a1902e60a9403541c78afa1ac436e83df0c12175433841358afa2ffc6178a47057a3652016c4ff005a140c4d286ed0269044e2f585e317b100b627f84eb04b613fc4d6802d121e2f3c2be81131356178c2f989a9049a25ea089cdb7128a15f406c8c2f0226214c45a86b107c60f94572805f038d044e2768490805b096c27f802d179e13fc4d683351a22157c0308113128a1aa447983f10afa0bd44d586e11762186c1d38800826b09744d5411387ba1b8436f83290b0604d408942f589fe0fc427583351a2215f42af8c2f1b6e071c1d08ad4838f06940e384c51479096e27f8503134a096c12ec4ff09ee36e44d18cef0bc626a212dc4ff134a24ac4d688f301b226ac12d89450d520bb41d484610182268c2be8ced185e14cc56283f9116a05ec12e828f17a2110c2a182f48a671ec451f86bb09db148415e8db884b713fc4d589a5135a096c275c4f71345096e27f857d0d62339c1d383df07c22b9402f82df0962096c45a818307f21ec451f8db90b4a296c1af44c9870637643638545133d131e2d98914898b150c5e844c18c2a269a019c4ab0a9e00ca25cc1ed086e297a259c09f143912a642a8cf90455124e1d48ba914822eaa248c52b14920952247c2ed15310a663ec8298891707645a9429985fe026414c40db87f210a43d88a0701b511de0dc84d688cb34743d843638a420d8a223cb53039a111a230c6a90f3628cc3a88a3f0f5e2932223cb5303ae330a21fccb5143900ce019868888530fe451a87c887fb076c67a4261866a09821fdc57915010fb62c184e682271fbc1b4837d02250f6e035826f13ed0d8e52086be86bf12bc34c4357824a11dc35e43558e8215f46de82a519da0d5417783e7051e05cc6fe4355842615f4617874108e6150428f83630d8d088669f82d882172d7436182210c5a11cc25985830a3e19ac370810b07cd07063a0857d0382))) (q (q (ReplayFast.packedGroup 6 0x140427c89c713062bb44d4400585f6258405b8933129a01fc4e8855f137e17744d484ff0382271c00289d30dd217ac4e7835513810b8e2f885ef11ba0b8c4c141fb8dd207ea0e0c94d0abe26fc2ee82fb12c202dc499807f13a217dc4e98d3f0382150470646ff89561c220e0c55f137e0bec4b080b71266253403f85dd0bee26a40e089c08bef0bec37f89608383274417d80b713a61ba40e045dd85f6258405b893300fe1774059889d13a2153439545dd85f6258405b893300fe17da2afc2fb12c202dc499894d00fe274443985030a0213e444e8983135202cc65485dd09a50bee17d8341113a157c6c247438d5e2a8a356c251184d0bae2a8854105d5157e17d8341113a13fc4d4850513060cfc46e85f11602271a28ac5f511b913164398ba087e71a8c0f48da313a50fa63a186bb1ad2271a17dc67105f6274c43983e9113a13144df86f9035a0fcc2c084bb08462e5c36d84b10d2d0bee05b893305f60dcc4a6838b13a20e1c47d8db10cee0faa262c2fb071627441c4858b07d2227433b838711f60dcc4a680b7126613e428084f31352260c4da80b309a2134c54e84370902369432889c70a320fac4e986ef09c61b8422484010d310fa628189bf07d236c21f9c6f90b5a12c45cb851508450fa605b89330cee0bec1b9894d071627441c388fb10e61c041f589d307d20cb21f5c6a9077a17c4061882516ad0fa6147874705790cb62f7898283d31aa4351894d079a274a0dfc425083e0f443fc40b783d226d405b833310e613cc27784f709ea26fc4d4889d130602cc4d88313079e06fa0f4c1e9113a36fc05b8333184e0fac1f4832c87d7309c05b8333154d0fa661381e9113a0fa426685030f2226fa1f4c1e9113a0fa4219872e87d30fa418580d1184e21cc2da89c70876277c2f8805b11b90fa605b833310e60faa0f4c0b710e60ccc54787530352033c07b803b1b8902de05b89a909fe22740f483f3137e2fcc05b8269938226a205bc1e910e60fa462080b71c5e237419a8d111a360c3c18980b3184e2074101855f04d23464356803d098a0e8205bc1e90d9e0fcc4df80b70ecf110c4c18bff0ec713d44da475b804626a20f4c9d312c207a437fc9a90d9b13fc01141e990e607a40598c270d4e0cd40f082030d5a28b44e389db1a3224f2356c72f1139126e27b84e7136907a624d889d066e0c4c4fa81e88d0f38bc46e45f79512274224dc3f3137e1bfc26844558d9e1b320f4c1e911b90fce27c89a907e6237422a81e983d238ba22ac455066e0e6222ac3bb06250fce19a83ed89f226a44398455077702cc1cc42fb96be0c3a0dfc1bf184d0abe46e85f5139d0a2e19e82031a26373a135c3a7139e160c6ef86e10d0e1b9c4e88de9139e0e9c6ef866b0b06142412b899b12e221cc43883ed09c6033c0668443126601ac6e683b3076201b4135845b117a10dc2988187138e38bc5018a2118e1086e317864108e6160c6ef86810dc107fe4e38e2f176e1ab446e41858d9e0fc400b858b07e605f40c2817b0d4626fc4cd8871139e07fc4128a87176a1b4c2b582890e621fc440685750bf2118c24f84d909ea11144c184ab05f6114429f8da483ff05f4351899b12e221c43de86bb0d7211d43d681ff10761ee46208a75138e104447d89cf02fa06144cd897110e22a7c31382af0bde15c446e898316ce245a0ffc6a3176a0eec36941bd95c212ac37682c513a5047625f84ff09de13f401189b513060a3c4e9407f933625c443886a900fe1d7c27c84ff106226fc44e8a6d0eb622f203fc6a907520bb43af88310d761ae423a80010f3628cc3a887af06b60d641fc850f0bfa164408c870e80031aa43af88310d721aec23a83a905da0c7c18e867d0f5e1edc323835b06b2056c04a850f051606f42fe874d142e1c5c54f8493023204743b387d1000207fc2fa85f70436126c03f467d87520bb418e831f0d521ae435d84751ac20fe4142867d043601e406e81550b22280c4f287bd0f591d7e1d482ed0f721e841f78d6107f20c741ac8c35050a01e410d8d0116891d6e0d080d9097e008c4e984ef09fa26d44c1828f0ce11d2e05a80af0e7f26a439dc4ff11391cde46c8c268e1b0d6c38686b88a1b162c48b89c713a212fc26c873713a6058635182e5133625c44ed8a1d0a1a19dc3c68a0d14662a1c4158411025a1ef430f8c5d165a058c0b0831e8e6f277c37681348a1b1a8c1728a1d0f1a283441584110d720ae430f850c8e4313346c884430e4236ba397c50513051cae4e884f70a0a196c4da89830e5313344ef87078de614a42bb8da50c5a2852382c5210a9e153445e89d1013e314a380c4f713691bfe27f89a910e6152c29f8b108d9b26fc00b839884cf278c60940438086099a364c9d3002e1a8c2a689d08d7b13e428089a90d5731d44c146a791ba1a86439869f8be21a2651689c68cff19dc338c873145a277a32ec1e71299196e2818505137e36444c1464b89fe26a417b864b0c9f03642828983086e35fa325c4ff1352141466d89828c170ff466245ff866e021a2f9c4371711026604c8bbe8bcb00fc117450d8e1e143423645dd960636922ecc4e30e42160c00b45d78a3a2bc2242c485087917561e98b608ba7109420e81a9079103f6357835b00ee03f407f88348b9b30f4375852a86d30c8418e815f018d002e146801b077a) (ReplayFast.packedGroup 6 0xffc35d87bd0a0a0a1c290871709ee260c3c289b505820af40298b2d13a508ce04f85c30609057e081894d03be25840fe89d1000a245c39f889d12e221c435c883110561ee453a87230ff6026427b82eb0392076c0e781d90ada23ec39c82d3046600c45938099013e060c50e83f901c2057c06442eb800a245c44e8013137e0c142b9809f0a9e22f2081c1fd13a2001448b82e70d520bac17d8103138d0bee0028917113a004c32589be85b30b644e942eb83fa27443548005122e0b9c39f8013137e227417589cf03f6025c04f88bd182617cc4ef42eb842a077c4b081fd13a21cfc00989bf0436274c44e82d98dda0b5609a870084371aa4002891705ce227400989bf133621c43258601075e271c5988d4d07ee17ac1e081891406191c543828c83fb09ec39f41df83be004c4df887303fa0b3c10d894d06ea109420e81af0791086e0028917113a004c4df81df03fa0b3c16a88bd013e1cfc4ff878d09ee141454389b51306086c13d893313a214346b4849085ab069c63741fd8e7e001448b889d002626fc0fe8097013e22f40d3854f03be1cfc44e8013137e001443984f70a0a133c2d785a9136a260c21b844f0afe1fe431441fd8e7e001448b889d002626fc0fe82ff0f1a283427b8505150e20ac4da8983043624cc13d89d10a1a0fcc63089e284f7227427b89b50a0a260c00989bf0cb6153439442498e0e133210dc89d09ee26d4282898303be004c4df88730436253413587f90492293c1e78db484d7227427b89b5002626fc068857f0935092600989bf10e6108c26d875313a612b435785c8843722740ef873f002626fc002887308ce193c1e38d1f13be293c5e541fd83be1cfc002891710e60b941738933129a0f1c233821b08460b740fe89ce8437001448b82e7129a0b944998013137e21cc68f8a4e83fb001444e86770c9e277a0fdc005122e227417f8a0d0a0a20ac1f4898283bf004c4df86f90ce1075616c86c2838300fc0678bdf160a37720dec38f1a5d05e601f834504650486212841f05aa0f22085ca1d126503d636389d0816f2e4c4da4013802619c202ec5f111b9004e353805d13a202dc49980050216004c4b082dd1b6216fc33b8503113a0d1407a838f0a0211e44c140f5868a001448b82e5042a21cc2e9841d084a25340d48ddd172e0a844e986af01ea1e3417e81c9045501761cc8121117a02dc4998005122e042c172801312c20b746d88345033e330402e8423071a07a45aa88fa824302dc4998005122e042c172801312c20b746d888730a0614c444e818d068a23ec02e8ba9129a0dd42e9405d800a245c4188a7505fa0724280805d0465042e0028917016e24cc17282151b62004c4b086770dea1bbc4e889d30d4614ec47d83c101ea253459380b71266001448b801312c21bbc4e986f513a20b946d886770a02140c2988983113a2f1401f83450b3903d61de80c2816f0e64009896106720b74614803f1b39023e1bb83c70931017601f89828027004c49984f30a0626d444e8deb0d4d004e002891712e221c4172808f00261ebc3d88a33140e28745a984f909e6025c00d81c91352140c280805d113a260c4e381d50916073c46e88fb05a600fc11681f5063a0c841d9809302f1023e1f8858b08a9004e18b83f113a613e44d480130dce023c45e855b021638ca047c0130dce13e44d48677030e2eac1d383a9129a132447d8df911ba140c2798501113a26d44c186df007e1b84331858308e636942cc401389f226a40028917191e0b9443989d1002622f42ae85311756023c0c68688811f001448b89d100fe22f40c384f3136a0ec41d38503113a14c44a682e5062e19dc47d821b04d602dc35e808f1c5e23740ef8c26816f001448b809705fe309c3ca824703fa04841b8408f91f614044c18503113a0aa433b858b133621c435e8e2f11ba280c01f806d045a19d413d8b1308b6133c2518564802701fc4a68005122e266c4b888711c4e31044e3848b1492004a02ec5010d55004e17a82e50c420634668852d01dd001600289bf011e37a2002c2fb12c2023c4d484ff0046274c002801313a20dfc02e86e903f61b1c64e86c505d6307a047c01313a202dc04789bf15161cac44e408f8026274400280b71276023c1dd837f062a172c2de40b7800a004c4e8837f0a8a155c2ad84730d5a05ba047c01313a218c431689c70bd6273a02ec005002627441bf82fb12c2045c3a58b3700ba1ba44e789d3011e2a244d44013838226fc05b88bd19a6004a05bc1c1137e02dc46e8e2f01ea227427f89a90a0a2c044c140f581ea02cc00940f5816e23747178d4118ea004a05bc0b7002707044df867f139e1acc17d8961135213fc00989d30dda001444e887309de04744da81ab04de1ac205bc0b70bc2227205bc2fb12c221cc0028a2d138e060c05b88fb06f60bec4b08873000a0fb451689c7030602dc47d81eb184e091c33f89cf05a6045c0e089bf098a0e9c1fc8bbb04921ee459c8081148e06f205bc2150d660bec4b080b71266095c07a80bf13a50fb64c185e10a0a22721bec4fd130507061cc81c109f226a41a180b311ba0d562f88d4118ea271a0e0c2fb12c207041aa88fb05660fb446e435586aa00120e0c005038223ec1aac37b0e6d070600281c1117a0df457d8de883830bec4b085030a62061c44e8c710c42)) (q (ReplayFast.packedGroup 6 0x14c4e8803301b2004c4df899b12e21ef420885ef05c6111426c85070fba1d9438b861f0f9901561f88053000a01541d280330d4204d202ac8bd000a245c02989d10066036400989bf020623ec09389a9004614dc05489d3023a015437684ef0f62273c4da85f513b232fc46e83a710622a3453a8e431265049e45e810311f6049c002891700a627440198013137e061449982e50ce231044e3853b13a60b8c37683f4830b22f408188fb024e31040198013137e07fc4ef4127800a245c00989bf10e60e9c09389d307ba09bc49982e5030a14842a5853f08e6001448b805313a2004c4df8a29031a23744e381d9139e1bb416f86630c561a420ecc46513b1061600989bf006606ac40f84ad0ecd049e02989d10fe606143d88a3f16ae36c2081c8bd0066004c4df8873024e11ac26281d90a9607f40ef82490cfe273c320810283bf09bc0d584a7103d0766109811c824f095c45e805307e200cc00989bf10e607640ef81fd042607ec4e986fd03da0ed4499812717020dac5348473021e14fc4b1806a83f7004c0fd89be842707f401980d9002626fc4d4802313a613bc10b89b483fb014c4e88005122e00cc06c8013137e266c4b8887103fa26a401185370152274c02a86ed07ba1ec44e7893308d2292472141fd874e095c00989bf03da07ee376867083db014c4e88005122e0fc44cd897110e2274c37e86a30cee06143d787b1150e281c51f86d30f7a0ae409685fb0a7215c4313418580a627440c2803283bf076402989d1117a0fc401980d90ad6077c1d386d913a61bf43ad8bb50cee20ec3dc818587f206141fb41df9aea07b20ecc033002626fc08e867f139e077c0ec81fd03da07ec29f81ab0b5d07f60198013137e0fc402989d110e60e9c0bb841703fa06ac2d7853f08e630ec4e986c908c107f6439806b054a1a5a0ecc013137e19fc0ec89ce83f7004c4df887303da1f4c28e8af700d507b6239824b0425077e08e8033002626fc33f89cf10e6077c0f681d9895607620f6c5ad0b4a29a40cc82430f820db20efc013137e21cc0ec84ab0a5216b429f826d0e91076602983f10066004c4df800510e6110c4fe82e303da271a0e8c1ab0631047601980d9002626fc43989a90046274c27e84ef130626d42be811d0d6104d646e8653184d014e00989bf00a61bcc338405380a6004c4df854d026a273c2f589c70e4226d40b084f5130505860098d91137d04d600989bf0a9a00cc38989c70be223742668c91007e1c1c52e4053935200cc06c802313a6014c00989bf0dd200cc43984fd09de260c4da87410afa04765fc826e81eb26a401980d9004603d44e94053823a001448b894d00a600cc06c8013137e1ba437989d3139e277c3ad83310a9a1c8446e844515be304a08ec11d00a6095c00283f10026094c4df411d802626fc08e89cf026a058411089de82c311c41b04135800a245c4a680530066036400989bf13a61d6c525854d04ce271a08ec005122e25340298033002626fc439862d0c6e18f423989c70a8215a40ec878d150e04744e986af075e382464486d4823b15042bc83bf0cd61a0c53485aa80a7047402989d3002626fc37488fb002626fc50d89de823b014c4e988fb002626fc374863f142a03d44d441038d221a3c16984ab13f903d60198013137e21cc08e84ef14d226d43358ce680a723ec01980d9002626fc3ad854d0cfe273c3798b1a80671cec4d4803304f62742019c00500a603d41a782150692258448b889d002626fc4cd897110e621c408189cf006622f404f818305f6271c09a86ed13a629dc460894d0a0a09ac47d89830d3612ac0b0806d03a2283453a87b3058a29841ff41d18306027c04c830507fa1d845318b3c82c306c403583d904860dc43e081590b4d04d639d89a9000a227407a803309ee26d400989bf0206273c0298349069e21cc09a850504d6260c34d84ab095e2ab2019c03305f6271a019c16111f619740b08103139e001407a896100a60d3c10a873b1352227400989bf10e6086c4e986ed00661cba0b0c103139e001448b80f512c2014c1a7873b1352227400989bf133625c443988711182274c37680330659040e33b80050e7626a444e8013137e277c6098cdb0c9d03d639d89a900a6001448b889d002626fc07a89cf0bea237419c893305ca07f44e889df182613dc21b89b507e6134c04b81fa81eb014c00989bf0df2077c4e982c1057a10340d388bd020624cc07a8005122e227404f873b1352004c27b850502c2260c4f189c68207004c4df82c1057a069c45e8053082a21cc527840d03be274c39d89a90672237408189d10d460744506882b0d72183458a89fc83a3001448b889d013e27fc182894d03a2049c47d42c183be274c39d89a900a6227400989bf000a245c2a7870512660ce446e864f1c5d0af600989bf0df22274570872e84930a941a541df802626fc37c873b13520b5444e415f802626fc37b8d8e80a722746df815f00a6004c4df8b0113f9057e0298686820723742fa89cf113a004c4df854d0a0a260c27b82491369014e33f8005122e004c4df889d00a6192c4e34053939e07f44e8873f002626fc44e80530d460b62029c9cf020625340ef896103fa27440028917002626fc10a889d133625c40af861f0c42184447d81e7117a060c119878d141a2a1c3d9882b07f2) (q (ReplayFast.packedGroup 6 0x12093ccfd0009047667280048217312400241078b9e27f2081cc45000903d65ac800481cb081400240c3841e001205bc4410009023e3348004811319b4002407f8cc2001203dc5b90009019e105800480cb173c3d5405f8b9e19d202ec5db000901562e789de80a7199c00240438b6e0012019c5cf088900be2e7834a8057173c221402993e60012011c483090e1332009c0a106010036033806500be00bc014800d0056004c57280230f5213cc280886710b62d6422b84371591008e02f806700ca004c572802310b6179c2f788730b6221ba011c02f0052115c21b8aaf10de17ac43b4013805e00a401584ef09f213f4433886b10b611645ac84ab000a178c43b40058d4e0014499807b00a626a4011896100ba00ca002c07b00aa025c00280531352004c4df802312c2010c37b8033035a245c43984fd09de260c4da86a111ba00fc07b80bd019a1704408407b8086008c4b0807b00650156021802312c200cc02a807b868a23742f885f5138e057c4e74055800a245c01189610086004c4df86f7006606b407c80f301120de44a682e7017a014c4d480550aaa22f405485510a8211cc17f878d09fa13bc5198983136a00fc06788dd126617d400389cf0dfe274a02ac013137e008c4b080430dee00cc0d685a900a626a402a84fd09de260c4da8ac70aee075202ac9df002626fc0118961006606b4021805313521bdc03d4053802626fc0118961008600cc2a680530e4a05844ef4053930600cc00989bf0046258402186f7035a15342d4862300a611ec21d86c30c6210e42bb876280a7010c0098c95137d010e00989bf0066008c4b081ad0cfe273c37c805315c227f433f89cf0066004c4df802312c206b437c80530e3a12c402189a9000a245c4e88873042a0d1416e8423074e07a43a983c9172e24cc4a6832313a6030c3c683c1143a271c04b859280a7008c4b08013137e19fc4e786f9008626a4002891713a200cc0d685210a7e015403f88dd068a0b74029842301e624cc1d381e9017a1aec37587c880ff0154021835513510156439809700aa1a7c46e4055802626fc02189a90a7e148401189610cfe273c37c8005122e274401981ad068a0b7421181e90d7620c453a810b00a7008c4b08013137e00cc0d686f905ba0d14211887304720f446f587530b120742021c9d1002626fc019802312c206b4002891710e604cc02a894d00fe273c04780e501ea274c351804311f6206c0f380528087004c4df802312c200cc0d68005122e04cc04780e501ea274c351806100d20aa4439861b025a20c43aa80b7117a0ddc08487cf029608d402140f58de216042d440e58046258443987f90a29023e00989bf0066008c4b081ad0bea23741a2808f13a61bc44ca408f802626fc019802312c206b4002891710e6005447d861b0bea23741a280e5106229d435180b7117a0ddc047841b12660f24172803904b502de01189610066001448b843109de02dc49940e5802626fc019802312c206b435c812d03d212dc4e9407f8046001448b8133002626fc072803280ab008c00289170266004c4df803312c206b402a807f002626fc019802312c206b4002891710e6005447d86a9139e217c4188a750bea237407a893316a607240bc8c1281eb273c2fa88dd0066008c4b0834500bb21cc27e84ef130607044da4055800a245c011813300aa23ec07a805d139d03d600989bf0066008c072c961035a01fe37c807b95c20df202ec6a9000a245c1738013137e00cc0118961035a217c4188a750bea304c46e8345007e2fd407c4055800a245c00989bf0066008c4b081ad10e6351c16b82ae80a724cc21888bc809f0d141bc85d3083e0b6c1e440239b620cb40198013137e16fc02989d10046253402e803f00fe24cc68a844512fd008e02a8013137e00cc06c802313a619643ad40238046004c4df805510e6013c03d89c701ea039403083e1032903d600989bf0c5618e41fd847281cb1bb434d882316761a4203dc033002626fc0118055034200cc00989bf0bde0b8c4c1828f0889013e46e8023002626fc376803300aa06846a08ae1051e153c1344023939e014c4e880f511f6186c00989bf006601540d080d910e617d44ef8c1311ba01ec66d89a90046274c2be804f074e09bc4ec83630785013e00989bf0066036402a89cf13be304c2fa88dd00f6336c4d4802313a6013c358407b806611144da8adf09de26a2027c9cf10e2001448b80130066036402989d107e2015408b80f511f62e9c2fa88dd182600fc4df89df0c360684081804f012e02c44d480e501ee0cf44998a1d0f26283427787330f6626d44ec82f507fe15f41d9807b04b903960198c2703c600fc0728107045e14d40b6867506e1013e019803f002626fc0d08b3f01f20cf4083844502da035c22c80610b3e12840274107802626fc01981a10afa2a042398553094210d43f6410388d6273c009803300aa03d42fa88dd182600fc4df81a1020e2cfc08180610212033422284590b3e013e0278146820f309c128812e820711ac4e78013006601542fa88dd182600fc4df81a110e62cfc07c833d01ae15f461386e5020e19bc0e940f583ce015645e867100aa24cc07a84bf1b62001448b803301b2004c4df897110e2040c4188a75143a2d4c052809b039e17bc1718715088a1f8426c85068207) (ReplayFast.packedGroup 6 0x1ac5e886650c5a1a422d5c3fd046116a6320862f17a1169e34186dc8b4b0f24370428b85161e5a2d0c03d0459167e1f386db0b3b084c34b459b8a622f122ccc375024210740d781de8b2f311c0ea459388ea17ec28a458b8b6a1e5a2c3c40d17a116160478692865b108c63981e680c301841964581819e0cec0d680f7007700ec1028a8e8aff02cc1a080f28afb0fd4245457b87ea02dc2458451082e0f1421e448b86fa06bc0cd848a8af3102c4f144ab816e12ac27145778d8610dc316841505f515ce1cc84d08ae30f241d28c2e8adf010c5e84569944a1302098c6cd121e251446a833111e501ce098807286c704c41b14565826219f207ec13101f9158e098875e800304c400042bf82620afa215c13108550a7e098829e8ac304c44e1455f826227122aac1311979154e0988b728aa304c43d6454f8262280a077c13101dd15360988e028a9704c467b4543826227921d5c13107551506098871e8a7f04c4604453b82621d3229ac13114c514a60988a9e8a2b04c4313450d82621c3a283c1310e2d136e09887ca899304c439844c582621f12260c1310e2112ee0988cdc89730f0c20b42d9835e081215ec2d90579085e10b841f084a0f4410544b7807e06b407b8423019a08d2258c3fb035e08c2257c33503c2080c3e38d19040a08d401e822888a302dc22844ad816e010c5fb8da480bb1a5c112805c89570fd420a80b70086369a254c1ad01e5129e2058472894b0f0c1df84368947278c1df840b1c19023621c808d086d12661dd849889430fd434c423f866608fa24dc2d509a112662068472800b0eec2068004892b0b54363448b80d6079c23fc08f0d2d11e60d6841688df10340a0847288d30ef424a400d87e20032233c6a90e190a36357828c873f1abc1cf40bf842a02fa12dc3f104b5039e1a280e680530d1401442d986760b621aac34506a9091e0d48246837f0ce40df414380c6050a00bc6f5002d11962c586fa88c3162c2b244578b16158222ac58b0b0d113e2c58584888b162c2b142318b5a08c2221c5a7046111062d58230887316a411844378b4a08c220bc5af046106ae0d58230835f06bc1184199833208c20cdc19b046110562bb82308823150c118440d8a8208c2205c53f046106b60d68230880f168411843fd896208c21fdc4ad04610fd6255823087e7166c11843ed8b2e08c21f4c57f04610f9e2c0823087b715ec11843cf8af208c21e4c57d04610f0e2528230877f152c11843bb8aa208c21d2c6ed04610e662a782308343068411841a5834a08c21bec6f904610b562a6823084e31bcc118426f8dd208c212fc6f10461069e0d38230847b1bdc118414180fe1cf200bc6e70de6005a098c13100f61de2098c1d90bbe265a013c5bb001d005e12f82310a06005c01388a1114621343fb856f1745009e00b802704be09bc451823d109a04c42ef889a82631fdc21b89e31a9604c426985210a8e025c0a087a308e61244407827084df140c118425f802e08c4281888a804f08c400b84e1004e097c524826e84bf140c35288a2804f08c400b87f709c2140c26f8817111a20f4448888b0d4a1dac1db8187047a2dc441883b9004e177c44f87b90eb2220444d855d097231d4441809704be2c8a137c231002e140c26f87f7102e223441e8891111621fc352876b076e125c11e88310772009c38887b9110235442ae85df113e0ad444d84b91105029e1ba826e80e7281c51f809d16a601cc053860f08dd0b0e16882c300d5039e11c820701ce2c12014c2d500510db6167838714710d963068a0a80170b9c354852b09222f144128a330c8e2a1c00543638d5220b4386811502a60afa1b0c1e1067e0c4a1aac1a913d9042e029810a843b0dcc12e403181ee03cc018809714f20872118c2311b650d3e240847d08b50d361a28bac86971a8c5da86d319c20ae4096850b08ea0d92085c043021611fc328432d819622ca16cc2d9032f065c0f343238bd20632190c0530db90c662ef818c8603178c62340d3816e034a17dcdab169503f603780fc85d70eb40be83f88463076411842af855e11ca171c05305b71b7c36e86911ba605dc0fd829703fa0f9a16cc2bd083a0f3c11c42d5830a00e410242c1840a108a15ec33b083e10941708204855f177c021428f83da1b8213dc34508160cbc11a4279867a019c2f241cb819601aa013ca75004e072c6f8426f824209740cb820a848f0b6c5a6416f848e0d340b7426d84ae1932134c2690e9e09ae2ef807a84d3306c4e442678006003a006c00d185906fe00681be809f00340274121801a04820a1c00d0285097600685d284b700346a34253801a0f6a128c00d0951016e006805a849b00343b7424b801a209a124c00d1af10636006818c847300346ee416d801a05b20afc00d02bd08d600687f88443003468b421b801a348a10bc00d1409084e006869a841f003456c420b801a2d0200ac00d00290816006875283ff003413641fd801a2fea0fdc00d04dd07b60068b9683d3003420b41e7801a12ea0f1c00d0e05077e00683c883b300345164065801a0192035c00d00d5075626089aa804b0094595400f801a003a002cde10009074e3be800483a3093400241c184f200120cac5cf1a81063630b8004830b2b4c002416d9baa00120b0c4070009057e5ad8004826b173c651412f969e))))) (q (q (q (ReplayFast.packedGroup 6 0x872112c03f0b5d0886279821d843a2a9410e833d019e391207bc1ab01ed087670783191365086e2f58268840f080c0f0822e81cf003c0e180e6837f0f44197416194ca105a073c0e702c20cf407b81bf01ce087419e8039044a0b020b0c1bf040e08740b041bf843a039c0df833d043608d4200832e82c3032c192878f00d5039e0b080e6843b342c19e827b045200e41028cca836706cc456421b867a08a40738039058107160ec84f3038a26da10bc399190507f60d5819900d507ae2d286dd011a07ac21c41f184ae0e6a0f6c3fb1b5107ae0fe81fb054a0bba0eac1ab07f608c20e9c2b5055613020e2c05503a636a20e0c0bd171d06be02a80f51b51063e16a823d0d8d0586164823882b32e543c4415786361e220a1c37d035a108a093c0171849047619c80671a4104661fa8416822b08145be821a82170df462f405d87ea116a01bcbdf019e050c592401f84e21b0a00ec01f003a0c1201ac2d50d8500b62a48352800b162c0024029879e0c82002c1c5022a00dc47980050052256401a89af134e1acc2f88d570bde00b44bd889505c613b402e810b06420474227410b82c2010c241865080bb00fc1fa8bb908b500d64d3801916ae1a8c4128d570bde2a1c4bd850307ea13dc4d180b708a2116402e843d0caa0f14368856b086d00a608a89a7038a00a444a85ef12f6140c2bd84ea805300143598115134e071433b803711e60d046ab82dd00520874495894507d6042c4d74005800a225401a89af003225642d88d56806b00d44d68115038a0c840ac838b09e6268c2c18118806b00144d68115038a19dc01a838b12b200644d78321079e055c36183bb0add00164d681c50cee2f6c29e8035038a04544d688d5024e26bc1c58959000a0d72093c127064204741e7859f042616b20accdad06421b1428c81568233055c17141158bbe269a041c205035e06fa040c2ed0d5e11a41ad876d0a261da424f404d8682067c0578221083e020c0f64037806e18340268ca51359013604080370b2e02040268c471aae07ac19a806705a608aa082c66b00d502161d6848c810302044d58085020a0fd428188950bd22d9c46a4105810226ac01b860d020a17a446a411387ca0f9c370410585a61a62042c5e712f5020601b86770b160752026c0370c1a02144a2825712d624ac026808107260e1c45a8959092603746b082a90bc626ac2f3869907ea25ea06ec3a905da1aa43d787b10c8e28fc1ac87bd0d76178c2fe84750bbe1452040c92b0b8231ac02680370c1a17a42f385df11aa25ec4d382d306be2b4422685b505022f04589404d810a25144b58861006e01644ac80370c1a044c4d58c47020a01346ab405985da1aa41d480010ac61e6c51988310ea21ebc35d835906b60fe423a850f0bfa164408c850c806f17045ed88d503d602144a28059135a1aa404089590d7220c43dc8825146600dc12b818f135e04540ac892b0bce0bb41d4897b063e0fe45b380dd1129063e4ac83af0b0d056616981150bce0a2c4bd84df094104560298782810300dc08a81131356172c026c2d7070e07ac19f8ba50502317c04081370099045608980371356041608289a7188e07c42f3843512f504162df85ef1aae25ec1698ad680b3329401bc059135a19144d3863f006d016602c863b060101664d3803700b224ac2d48509134e04144d7815912b2045445a83930be22354130826b178105661c3823e822b02144a285a90a1201644958105135e1aa435c88310f72355c2d481eb05a604541458894822b140c56283cf109104164d38085128a041409688310f7217c446a8b1912b22a0c00c4105810a251412b88b5022a25641d78104822b0e4c199821680b3269c02c85f111a901664d38059135e045426f8b671bc504562d483cf0bbe0c8202cc5a900b2045444a8019068625640d68c5e822b16a44d384f71b7214a42ef89a3014f02dc5fb4059810a251402c88b5057616da02cc3bd05da1acc08b8ba9088a119c41280fb150e0162042c08512b2029c44a811505ae0c8c46a833f0a06166208ac08512b2045419f85ca822b26ac042895915ba063a053c341014d021604289af06f604544d685b915e61b1c00c853d081904560ac8085135e311c0e28019134e355c2f782d312f6190c35181830a061284306811519620e9c0e0892a838b00dc4d3415982b2178c4d5415982b230944d64159810a26bc1f8837b04ae172c0f581c5173224ac3ed83b5116a1dac2c381590b91172e5ed88d48b930b4c56d84a1182a22520acc60d0c7e04b44d6408582b21b841bd85c102b20c840fd85e911aa07ac2ef8085134d17064d5818f06030c044d5415982b20dec3dd836e8b7b066c0d7806a8b730dec2dc41599bda05622dcc9ad0d8a327431a8bd08a7b036426f435d935a2d4400c835d02ae14a627b8db90a06268c1fa83ef882a10da1aec6c31359055e31e8e5282a70ed406d41058d4625644b58587025a1aec23a81050f5e2a1c5da86d30bf61634286410588ea1a8c430896b07f20fdc03c81050da6055c2fd82890a51041623a883b07de164429e850d0fc617f43a2835d06b2054c08245878d462564430882510622a1c3dc86d307f20fdc0ab807905122f6c33d854e806b26ac01a86c50d8e327431685868b6f140c44a45b1935a0e2c56d45af87ea11622d6c3c307fa) (ReplayFast.packedGroup 6 0xc6446d4001897e011436681b509de235c00084e114e2244c1cb88e109fe220405784f909fa0f240d085ff119e231c51882a104d1000625f80450d9a06d427788d709fe22041f8800109f213f41e4826f119e1b742d281eb054a10341dd837515d202241344001822e13bc02284bf0d9a06d41f888e100020e8446b84ff110213e427e83c9119e07541d28b628003011427788d709fe220442188cd06f6232455a8825146613e427e88cf009a231c00085e30505011627f84f9008900de2ea8036808b2204465838b06e623241c484e1070e2ae414788e1036a011446384fd119e13bc2c088d6808b14dc15c8825150e191c41786a91086233417683bd00ee1d0c1cf804506b601bc11d856b020203fc23e837d131a127c3f487e704622894283849d085a1894393447d8a6e0ae44128a870b4609a432b8632875b079c0a1428f87160e2412f84bf09de235c1e48231087211f42b384fd051e233a081c3f5020505f63cd8a33147e1ebc17a83f9158a05f41d6403b84e212546798034805300a40da4037807600da2eec1a109c1176e20b8d330461174e64184e0885714842988d37099d0ece3d9882b053f376c469842b07660a7a1c6c38d09c115ce2b984e0898f1034263458796d613820e5c03f0b0d06161d3818481e70e64270403983fa03e4079803903950fae17386a907d5085e10b84e0834f069c27045438bbe17ac029826883bb08f401a40ad825a1a8c3698bb50a16164a004c1dd001202b2260c543046e13022e7c26f0069013619b804c8b970df421e425d85e61b120cbc373032e097417081de832f107c0cb825c8b93223c27f897a8997132c5bc45c183ca1e222dfc3c5134d165e5fe88eb11b514ce2cb800e890715dc23940fd890603f212bc2570a65024612b80908b7332b407e4127824e03f2098c257026105be0b780fc85870b0c07e436d86da03f22dbc8d901f906f60de80fc801b003407e45b58f0603f2090c12101f913b612b84ec888f095c223429984ae0a6205fc257017d094612880fc8b632d9c07e45af9ac603f22d6cd6501f916a66b380fc8b4f29bc07e4003800603f22cfcc5f01f9166663b80fc8417082c07e4015802a03f205dc257017507a60f480fc8b2f2ddc07e458784ae18a2024c04901f9091612280fc8483090407e42c7858e03f2028c25700a115de31a80fc8adf095c32842cf859e03f213ec27d01f9012e02580fc8ac3192407e43a184ae0e821d1c2570745153631780fc8a93190407e453d8c7e03f229dc64501f909ce13980fc87070e0c07e437b86f603f20f2c1e501f90b4616880fc85a70b4c07e438d871a03f21c0c38101f90e4e1c980fc870f0e1c07e439d84ae0e72296c3c903a114a65c380fc89bf01540c6425b8f3a04b2121c25b01f9071e12180fc82c7058c0e3427784ee03f21a9c3531109063e0c789a689b713fc0024479835a0d04085c10b01f90eae4d389cb168622ea1cac27108f22d421afc9c91396269c4c089b304e20b541af42b1872a03f2042cd51010a0eac15884c084cf099c07e44c9994e03f2263c415087112665b8889e8113178c044401f84e2007c24c870907da30ba00fc271003e18f43168473079e10dc31e862d08e60f3c13885a689631264361428385da0ea435480dd07f2358403c848d06b230d4141854e891b1e9c3238a7d104a1592241c37b04cd11e620683bb1c1911be62780fc86430e941e4832088d331a457544598c7603f21bac3f506e907ae1e481ea88a30eec237444f8a3208c2226c5f11b42111605b89b28493092407e443d87ea11e221ac6a305da0ef400387d506b51076172859a87d7186c63240c5818a287a147c25f079e0a3a0fbc1f703190f1627f889a875b0fdc15a8ce10a9a13243de85611126136a1cdc3f5074a10da1c7c83303a50dd60fe823086c324542f7890882470bd4077c0ef0a5a048a03bc2ed077a01da1afc3f50aed009e2718415004e0bea1aec15f01a502e607a80b906d50d4e282890909fe243c1ae89e306a624521aec4ff121e140c20583bf121a131c1a9c505121213fc48784f71222140c2f5816912310b5e16b80fc865f0dd407e432b8a6232820f9c1f301f907560ea86e0851f12c4147431b868a0c6c11c83d50592107214bc41f084a2c5c0b9829700d50c961c780fc8637107c21283d704690c064ff8df485df140c44d41718a3a05c422742e38dea0b5416dc57d023103f645480fd11f107ee2f1804283ab07540fd42c1876238fa0adc3f105b503761d482ed0f5e28cc18f87b1147e191c354800106b61ae435d815b012a037428784750a750aee059834318610a861d28288852313fc00c428b8bc60632082c361001d0196377806505ba1e3c39681050d210a261fa823083370df420f841d0336079a140c50305aa208213dc37d094109ae2ab86c282070e94081426187ea1a4a0d5c29105120fda0b4c5df095504be27a821c81fb177c6b840f7874a04ba026ca8f14b204fc07b404787120132022c047008a0bb407e416186fa16f421140d586720c9c06a842281ef0c94150806b1b9a03da09fc0cb066e0cac09f80d902c202cc00c86cd0b1505860b480cb066e03ca09fc33717c6032c09f89af01660cac0b480f2827f0cdc065832b066e2f8c0bb80cb09ce13bc4dd4091835600e404880f902c204fc20b423f89de)) (q (ReplayFast.packedGroup 6 0x4c0e78715097a00940da85eb04d2140c07b40258d4611b41e0401d8f72154c1ff82a907f229d404c8723100e1fa42ef84ff0d3a17ac35c8269104a20ac41785ef150e1fec281804d020606d41dc8535093e01d403886d10aea117c00e4021900e026427f845d08c6098c36983b7077214d42a983ff00ea01c400ec02503b6028400e8020804b0b94174842f004a171c17c80e084c706ac2ba424d89ee141402688d702d2365a125c96b12da17ac0b4897284930f240da423d8cee01ea0acc6a90f5e20941fc83f70d76282c15f85230975013e0278157868a055a027c3f10c3a039c1a2815901621b3c4e5823d009e0a5c5588da8816302c44c085011b52050616e8140816302c427080e7126224540ac82e5068a08ec4e482dd128607242cd814186fa050211dc03f01ce24c448a834507e219dc11d861d047210741648a6a847700fc073893105ca0d1461880970f120bfc5ca8a0d059e20ac12d40b1868a067c11d8249007e30c405889a7147601542778444849300fc0cf834505ba33045ca837d01f213e469c423b930231b44e482dd198214041be415982b206d2108cc31041f14044c0415986361bbc03dc78900aa01ea032c03f068a0b740ac4047836a26cc3598351008e13e428089a7130202cc26884d3090212b423085e909da019446d420d8bda1e22104c09f1ab904ce09989c906fa13f44c0843d078907ae27a89b2834b007c1b341a187321352040c9a7034202044e541a18b7e269c27c819782020df44d38291026610f42e2416582820f120a7c4ef134d04e60a784e082630d040cb412986fa15ea08ac1f70f422dfa087c33306fa083c16c819a81db20ac5d9404b8866012a075c2491295038e53a84c08183085460286a30a9620c441d8c63088e1ae415c87bd08ea131462e84970ad6283422187b302f637e2025c55900960a6a045c54709c1020627c801e800f0ef40038b7f073e0a342d1874309ba1744040404d8a0636e4060804d081611cc2d9808a81831dec550804d1a8a36e2046c339022901362818db9009a0c644c0408b868e010a026c3bf0ee50116282850309fe25144a584a3127d00ee27b80c0806b0f9c1f286e2805b0ff40d28416803f00d400f802d1b7211a201ac04d081a09c41fa83ef003e00b40718468805b09c4026840d0032007c0d6843d098e0844104401f803209c4026840d16a2007c21e8d7c803f09c4026840d00322b2c28b88208033006400f83530032007c138804d081a2d4448a803b011635f41fa8119011a07f200fc10f009a09c401d80350a7a10345a8801f08d235f4268800f0232025c07680eb02f60664533824d0089007e00f81b5021e0134138803b005a10345a881531262177c282892509560f2a087c04d04e200b42068b510032022c4af85ef0be2255446583f50232023421b81fd07b610241a4824a807709c4026840d16a2007c087402d84e201342068b51003200ec06c802d092a35f42688d93023100b601d802d01c713fc27540b5881a1b0a046c5df08fd00ee00f8271009a10345a8846900762d0c087403b809a02d41ed8469005a006400f8271081a2d4404683f50bb607f4087803b09a20f6407180ed041a003a087c23b036902360da8b51011902d600f81b504e201342068b51086e0fd4046cd7d047500b60268415005a098c234402d805a013420684150a3e09c421c81290d8d00b606c804d081a105428f801904e21b0c363853d03e2043c21c808d03610066138804d0032103420a851f005a131c36381650169006600c827109b6006406c8271009a1034363802d1a5a132400f81b502620fd408c817b086e13442b583db06120c2c0d880630496000413f8df90f5e2a1c5718b48826303643ff4019809a10342348cab009a09c4206801f036a2d4400c8005009a09c420684fd12aa0fd421b841515dd022e138804d081a022c361868d082d022e138804d081a1b1c0458271009a1034098802d034204e40d841a1809a09c420681310d861a3400f81b516a2036421b8415195600645778004826307fc09881fd03420b1c14981eb03e108ee18c810083d709c4026840d06e2147421b868d0d8504c6026840d003e06d42348131027305940b5851e8263022c10981e903620e1409c8ca9026213fc4ac404d8432013209ac30309a1013613884b100860e54026411189420b2c10983e906e90136088862d04e2013401a801f036a177c080411182220fd400f827108e618f409a4111809a0444239863d04e212c2088c01f036a09c43168035022225646dc80188223007c0da82710c5a00d41488be8820f13fc234410192be0a444d3404d803e09c433b8101009a177c08381d505e60fd42d98134809b311c080804d077607ac2f885ef15d2044446741eb84e2114446d83f51b410136080804d1aae09c411d88db1b4215ec21e81eb136508ee080804d1aae09c42f885ef119e15ec21e88d703d713c4234404d84e20b545a881d505c6368402688ce83ab177c2f488da8203063416e82710cee179c2ef82f302021a644c083c31c1904461388110828306b461b411187ea0502080c2dd094102d61bf81108113241c6ad896480ef1344037c0b509c1000600088d500ee02cc03783191c2501de03780011102140c46a831911b615e44f185b3077e2ba2037c8cf03b201362f788da808b) (ReplayFast.packedGroup 6 0x6d2094c6db0369049e1ee81b482431bbc0da411f8dce06d2089c67700a903de1a284b681d712ac0944039867a00e201bc337006d038e35186d281c30b7c2c740c98bd2113205fc335040d027e0f78c9a812b0b7413d4093865e0482042c33b037d0136282804c80eb0a4405640718d9a02b200dc2e500260ea4354801b0f5e05641fc8c3502aa1e9c53e831e80371aa41d482e51466191c00d831f012a1ad2022cb53141a20ac3c6864714660b941d486a9018a1ad4505831f0a1e186429f401b835628c423b40118a6e02a47218a0d0022109c1d9400985ce004c3dc8a75010a0bfc17e87350eba006c004402d8a720d5a013c1a109c1004e0ec801280330f3c0da401389fe02b41f88027002617ac13485030032141427b80c9130d009e281807109c213fc0568399004e252c02283f1013e19dc00c89cb01260acc46d8075036a305c01680be80eb01d40228093056a0aa41f8809f0032272c4b7886d00e213fc29a86a3046e1e345068a871056157c09682b90a16183428286d1130219541304075808a024c15582b505520fc404f8019139625bc436807101c20fe40bf84c114ea01d2070c09305520fc404f801913961ee403ac50500ea26040da83f50589024e1f8809f0032272c4b7886d008a03841fb87b1147e01d40da8093025903861f8809f0032272c013894b12de21b4022807109c213fc07580e1046e1e345068a871056038a075c3f1013e00644e5896f008a01c427f87af0f622a1c51f80e38a0a13dc03a8323130226cc0da8be711b60fd42af812d05721a8c068850b0c1a084c10f40e18cee13fc056839910da0ffc0c485530a6a0bd40da8c17126200b6089802d04a5027e27b80451392009c4b7886d00e2138427f80ad1366027c4e58da901c2047c0da40e18fe6059c09283b7077220c40c480e2813f0e644a58385001e1b2c011825704ca3202013c04509fe02b4282850309ee26044d98075036a0ebc04f89c900aa1fcc4ba80b7004d027e022850309ee26cc27f8075036a054c49880d10662236c28286770426027c1af40d181a20fa4273407589ee26cc28289810a0613fc08f40458a0613fc056804500ea049a022c4ff015a03640708503008a004c27f80ad0a0a17ac27b8987019209a2070c50300e2138403a89cb06460a2c46d89c905a603ac04fc1b5075e141402683f5058a06cc53a8c2280e3038404f80f7036a054c282850309ee0134145886d12de06d403a89cb0646236c27f80ad1366060c08b80d905ee27241fa84ab05a601c41ff87b1147e318c41040f7813e13fc05680750a06049a04fc4ff015a027c08b80d905ee0a0204fc0e112de21b40c1809f09fe272c281850509ee01344d9811f036a03dc418812d19c21ef415c8475098a08dc50687b307f20ffc15a855481ef1ee453a83f907fe0c1404c83b903ae03da092c167056e2a4a08fc0ad02b6277429640e18a0a013427b8503002613fc05683f10bd609a400c80c982d226e203ac4ff015a03640224071836a060c0d983b9064623bc351811701b20fc4143854f00da01c403a80c9106220ec09687bd0572318c30684750b26145434986d10bf200bc2b580690362110a064c09f14ea1c8c3ac809901c2049408f80c90a4e2be20d9c3f90f720b12093c505009a128c28284f7009a049c4d9852d00aa056e1e48571074a0e6c25284a6824f004c4dc85df0a590116093854508d2011429e82690bd6049c2a28469008a14f4134853b047901162d385af0089049e0e7812702b611cc2b085570d86005c24c804589c2140c2e780450369056e09381cf09c2056c0da8469008b23bc0d9804482b715dc2e781db038a198c00b815a83b7140c2d98756824f0e0c09381d308e607ec13441d38aae16e20e7c5a70b5a120a0e3c26f036906e61e18d06818f13cc0638c8c83570ea418e40db81b606d20bec4f90159048e35483a905da12346b0856506b220c412c8b9c82071e6c5198a3f0f5e333409140f79a12074a06fc38109c1036e0e38b28815b162c4d385df1c99024e30986250d461ebc3d88a87140e28fc5da82370d76142c262407f8d460ed403c8831107604b435d86d3176a11d405685fb0a1601fc2c6817d0a1901fe35183b50da60b943e182c10ba20d2a03cc3b50f7229d43d0871907f228745a987c90f8601e4049801b02aa0a140dc856880970ed435187190e162e1201ac01f043500962818468803b0e940da40138a06004c27f850509ee092c02640138a06141427b804d00261834310861f0c2a184413483f50be2177c00e88311076012c01a82d3036a1a8c16282b9004a0ee42858b2c8097235c2558d96804b0fd4081869318b606d200ec5df09fe140c27b8505009a004c30a8269003a170c1fa86110c3e188430687b914ea02643058305143e08cc26280df09c214241ff82a90d2601fc239804b1bdd00861548103036900762ef801c8027140c10d85df09ee004c35186a9036a0c8407b8947074e0f7406d892c802713fc2ef84f70a0a013400e86770d7220c42f887b914ea093404c860b006a201c0da8021035615d4231801280431ae44188a750132182c41587fb0e461ee44128a87105e177c36986d1076e004c2888021004900d63598543074a040c1698213006a02fa00ec86109562192009c7b90aa60fe41d38a750132177c27f801d05fa))) (q (q (ReplayFast.packedGroup 6 0x37c00181870316226c0bd80d9036206cc03580490fbe083a06cc5910571033e06f810906d501f603e856b0656037c13340c781be000e0018788813f11bc0354089838a07ea028c1ab011100d60d68343007e2ac40668035046a08ac100806b07f6091c02884850912114c2214091800209b2044c0530242076a03ac15b037e108a01ac0e7013e197c14a8cce804b022401a802500ea0d82047c08f004d01d6048820f0bd609a403a8017018e033c36140c7802e35f410c4091803e36a2012c091004a0c647248035122a01d425f83f109b20eac087818712de21b406c85e911b6087449883b5173e2eac2e881f90f5e1ec45198a87140e287436b809b014a058c0a680c6821f087c05b85d8819f155c2a282ae80ef327c2414035806a01d406780b300ed041e5d583f7003e0adc13440cf955201d203bc04d08d100d60448075006a024403b89f5004901de0448035031a177c048807512620ed403b8025030e0d0c059803f1a9e2afc4a580bd091d01de12980768123007c26f405789ee26ca01ac089012200d404480570049024602b84690a060242053c1d5031902460d288da80af01d4059849b00ea02cc65484f300ae075410f405780ae235a047cbd30271022618c89ca80c3039c0304071800208c434a8519043604a2034c51903ce086c1484061835a018414783ac80bf09241184041828609840ef800587fa0242000c2290082007c205807100020df434580ad0112041c27e84ef12aa256c05385df0bd2040404f88ca8003102c056808f000214641fa8231035a0dd4034840b0082007c277807112b60224053805f0bd216744654001811e096420585190082001435184fd09de25f427380cf124a10c4484800100e22552002c40b003e0012047c40b08d213fc0564041803e0074047817702aa065428c840b06ea01040878bec808300740bb808f032a1464205801f00be0fd40448041046106560bb8685011e0fd400e874882ef00741508228808316f40d08040811f023c0bb848712f60074277819b12fa05043018683055905de04784fd01590016002898682830924103404186fa0fcc0e785bc800b13f44d64001800a0d040a08001032a01020a0c47906820df4243801f05ba0a741438c43028218ac253404182ee0df402f8487003e0fd434b804105ad05de0bb8341000b0df40478005033736e4261417786fa023c02f8487003e07bc34b848b05ae079c62384ed188608f40cd8177046107be1be808f090e007c3468407053a167c6218c4709d9042e1a08142811f1814085405f8c06121c25381ef0d02023c02f86830c06121c15680710bd22b02047c6830c061a04243808f051907be3018681090e11cc20581070009043e34186030d02121c30685210d7e20c43dc82b302f636040fd410b890e129a02fc4870c06007c155805f02160e1c087410b80be116408581ef01662c7c1398d5e83df07bc22c810b0d06180c340848700ea0ab60aa828d83fa0aca0f7c45900be042c3018681090e255c28c840b051a0012085c6030d02121c239840b000a16fc15680750bbe014a02fc4590d0a180c34082f7090e007c33b82bf058608540f782c10546042c239851b081600145f782ad17da13fc03a883d111a014c27e82830b922224478805e85870afc22c86030d02121c161810b08e6102c00282ad09fe01d444082c78bd2014a161c1d5011d0afe22c86850c06121c00f82bf0546023c0ea82c183de08aa15fc1fd0d06180c34084870567113c239410b8b7a042a155c1d90add07be0f7856f11d50a8628c8206853b069c11e84248283007c14e8140835706ac0d0806a853b08f471d8c4285370fd41be8ab6852f00fc61884cb00b905ce0b980d68527081c0ed83ed02ee1672148c37d02b6108c0b083f3039f05540e740418086311c2b74001835a0df4243801f0082000421281e70d1a06b4118851902ea15fc621428f86fa06b410283fd046214640d6837d02b608141e883fd0462086c2c08aa514b200ac0618774851b13bc6014287803e07642764041835a08f40cd8425059a01040f3428582b607ea114c48705e101060bb8375015e0102040c0811229087e07a821f03a107fe101803f0b5208a40658d0f03fe0c9a140c24909cd052e024814a84ff02dc138427b824e076a013cd37004d087e0ba821e80bf0dbc1b5829d00be06c403582c30b4109c612484e283730fd40358213007a06e422d426f82aa076a132c15500d505ae1fa8119086e05ac00c8213173636920f8c01d00a61a3a08bc11703e1098e08b845684c3045c1d14051822e01420a2c14509c1052e0a584e0828f051c27041498292138212fc39309c1096620884e083230644270419383261382024c04909c104ee09d84e0827b04f42704137826e13820d1c1a309c106760ce84e0833f067c27042538ab61382126c37709c1092e1c884e0847b0e2427040af815e138211bc55909c1043608684e0825704ac270410982121382119c6cf08c9087e3678454805f1b3c017421b8d9e16220dac6e50369081e36e81b483f71b840da41db8dbe06d20e7c6e3036907161f381b4837f097c0da41b387be06d20d8c3e1036906ae1eb81b483430f540da418987c606d20bfc3e5036905a62c181b482cf0f340da415b87a606d20acc6d90369055633581b482a7198c0da405380a6) (ReplayFast.packedGroup 6 0x11cc014826b134d00a600784730d8613e41dd400f816a1b0c2a28306800b0c8c46d8005139600a4106895e800b00144e4802912be003c44d8035134e02cc2fa810511b500d627c800f113600dc05989a7000a2724014895f09fa26042fa88db02ae0e1c057800f113600dc05989a709de26cc3c4802912be06ec01a40378052257c007889b035a00144e483410bea236c6188036800b00a44af800f1136001446d8065006f260471d8be0800b00a44af800f113600140d6837d008e0d040288931057a08141e8840107fa01c420b803700c101c6038841680a300a44af800f113600140d68047062e01444d984ef134e05cc2bf40518052257c00285e901d63682002c02912be003c44d8341000a252c1b980c2800b02bc02888db008e0e9c00286a31752034410740af8052257c11e800f11360d0405740d1904a2a1c5da84030ad626cc2f481d080a300a44af800f01b6226a023c005001e226c014895f00a2042c0688373047a252c02380db8a0201944c040d1801e226c014895f00a2034408540518052257c028837d082600a44af800f113603461a080c3963e0c1a057c0af06210146014895f001e226c166823905ba236c17081e7000a0d04098841f129608f402380511366030c0ba83751b41030e014895f001e226c16682390afe053a028c3e9019a0dd4459404791b6003c44d86a5106213cc4d98b61022a24c2002c02912be003c44d81210682014446d82dd018606ac0d4859f000a00a44af8121001e226c1a080c3035606a42cf8131008e252a061c02912be014446d82dd001e226c090813112960d041b68143008f13cc02340518052257c09085e9058e0144170858f1b41003e014895f001e0cfc05340bf81ea260205bc4d1134d02462eb814880bf236c017c15f136500b61b388da801f00a44af800f0a060df403d400f8a06003c02682750bd200a44af80eb00ad003e014895f005a0dcc4a5805f05da140c1c388db001e27244ee897909ee20944d9804d1466191c54380b7000e09c2007c5030052257c01683870d66003c017804c807b014c34b83fd00a100be014895f012a15f40488118801f00a44af82dd0a06013414d8095001e180c5ca81e1007a08ac1518161005e06aa02fc02912be24c4026805f11b612bc007406f8bd20b6c6d0402d861e070c3c44029805a02b4277886d005201bc01680ad017e272c061894b0a6e0a644128a330c8e20c43dc80d1126216fc4d9821d16c2385446d40d18d5213fc1d482ed09de1ad46b082eb063e03fc1c740c3805a0fc408085bf015a13e427789b30492030c4e48c17028207ec15281b103fa16ac03540c3805a053205fc02d0b7e02fc4a5809f068606ec70f40bf805a02b40378029017e24c41d482ed020e1ebc519831f09de13e405e89b3003e06ba05fc02d0b7e0cdc05f89b3043a296446d85e901861e2205fc02d09de02b202dc9c905e6047c361402d813e016c44d802d01b6013427b850313660a041388249099a003c2258449017e04d4221405b81b632aa016c0db005a32ac44d402d80ae140c04f80db09a2003c04b81e1009a1364014802500de060c09289c912de0fd402d8931076a2b1435187af0f621ee4543852f147e00b467087bd0a0e1f9c1628bb50426054424f405b81a2016a06dc52101b60b544e580df01fa0ae441887b9013e02cc1a189f5126226641da871b01f103f606f80db05aa272c290802901fa0adc2fa861b18da236c638817b057503f606d83bf081611cc16a80290122272460b8153040e0fb434740df81b6102c1df84731136037c07e410982a609ea07ec04d09ee26cc12481d10bc6182460b814081bf01bc44d818301b6102c1df847305aa272c01480910a420ae4092804d106227241fa87b907fe0aa4304869281b70bbc19188db068602cc06d4087810e3922037c0df0b7e226c03785030ae5037e037809f0686036e0dd83128053027c475802904be01bc18a40298052252c04f821501be25bc43680fd01b624c207ec8eb066a003c1018d1904a1036e354828301ba0a7c2f18563106100a606f809f11d600a40c68599001e226c0c1850301b60fe402a83470f720b4c1fa82c50a520074000816b0999036e1d380fc80b324c44b7886d0d5217a42b180591062282a04fc8db00bf17a4610402981be0fc405685bf020204244e48029013e097c1bd8537129614ac41887b9027e13bc4d98b61074e06245d5806b003a07f41fe805e813f16fc01485c11ad900a60568109139216fc01488db0b621712014c3f10202037c05681090042252c1bd80db139217a427c801d00a6010c01481db08e606c404f4021926227244b7886d05060ea406e84f90bd2368401083f6821316fc06f896f10da04244a5816312620ea406e8c6d0bea0fdc46d85970552326a0b1c109129616fc05680df066e1e240f2817702c62d84603417784be01bc1864163874e16fc05685370a5620c43dc823f17ae236a084c1090b7d05361f88101015a13f42f184f909de2604087c27f136504263c4837b0b6e0d0c6ac40df9396009415880df139204242df87890b6e0d0c55d41098212272c01282b10166074c007889b0b7611cc64f8503038d01be057806f0b7d042629989ca81bf047c26440d98b2233340c082a912de21b435d86bf0d5212ec4a580d90c4a154206cc9c9030e)) (q (ReplayFast.packedGroup 6 0x1ecc4158ccd01dd009e10b8008804334dc001819f001a01444e48121003e236c1a282dd084627b40d5401f800a245460085010f1a260451984f30bd207dc4d981c101e900360cf8d37037e03cc0138417087211ec00c8473001a27241fe81530356076a006c6770bea236c1a28355186212d2004c9a7060e177427784fd13662604124818d00aa00741444003800a24540018013113600340be8009003e174a004c005122a000c009889b001a05f469b80090042021a00fc00d02fa08dc00f4021800a245400180131136002419e8d58801322e44a58003000a00340be84bf122a003c4e5896f10da24c402c83a901ba358400483f91062036200fc00f139622e44a58003000a00340be89150026226c4b7886d011611cc27980430bd20754141821d126100562e9889a800700dc00f84d112be000c0d1819300d6005420c88b912960e3400789cb000a245404b813704aa1e24506824110560d9413e401f92be000c0d1819300d6005420c88b90042252a001c037001a000c69b82ee8007003c4e5800d12be000c45c894b003e148400a823305ae001448a838d0272052402480fb005a24c4102841b06760bba016c2e70d460ef41ad858d0ea224a200fc00f1396001448a896f10da002c498850309e6226c4d9833b003d00564af800d002a067c1774021806e0e3400789cb000a2454290808b046e04ec06284730392091413b4015801a00544a582ef000600dc4af838d1a6e001400789cb122a25bc436802d057a24c4573800a802b0034177895f01260d1446d80210006003427989b3006e257c00a85e90116087c107400392be000c090838d001a0bbc016c00f13960014058802c802f02c444d400392be000c0cf889b0a060032001c00d05de003c4e580050006257c1c680b111b6005c21082d706cd005e006800f139600dc4af8005122a252c1c680b111b634dc1d3815b0356005c49880490a42022c2e6814509e6140453980bf1365000e001895e806f0c1c006401f801e272c002891512de21b4248800b012e3074498400382ce000a006c005122a007c009889b042e003200dc33d13da332a006c8b91296007c1f8800d015a040400d8c17006e24c200fc00d12be0df4022889b003e24c44e485e306ce36a427b805e809f1a8c233835b0ea220dc33c80e2808b00344af837d13920e340278d588043257c001c38d0005007e44d89c9062e178c27b89b301a636a200ac38d003e077a006c005122a0034009889b042e003405683f102020054063894b003624c401085f51392076c0fd815302aa071400c806b03e611ca010c005122a004c010889a802b0fc408080ad000a2454009889b0bba00544a5801b126205fc0c4806b009200dc4e481e90fbe171201bc005122a004c44d85f5004308fc46d401b87e204040568005122a003c4e5896f10da0c5c00d8020802b0fc40808005122a004c44d85dd036206cc03580490646236c1688b4d07fa07b2006c95f071a069c006842105ae0b3c016400d92be069c00689a701e60e3400a89310106236c0378366802b257c0d3800d134e03cc1c68015139204640118025809a226a011c0f31a6e023a00ac005122a003c4e5895f034e00544a5800d134e03cc00b83a70d520b9c1c6896f10da19dc011889b09ee26cc33984390f1a15ac1b3825505fa026453f80a108ed008e0798d37012210e2006c95f001e272c0028915001a090c0164017874e003c4e58005122a1aa4173838d035601240a5813901f6025c35b401592be069c1c68015134e03cc00f81df002d007e0a5810d004500564af8093071a003c4e58005122a005c202801480370ea400986a905ce007c02283630036186405582551a6212443c685250c8e14fa00fcbd700e61ec200bc421019e082a007c005122a005c007895f000a007c0be80370d66009448a8013113601444e4807100b624c40308117024e09ec0fd80530bd2236c19e8a8d0f8e05c405d837080b7003c002801f02fa0144038803700b6045c0304071993e0972030c00f12be001448a801f02fa12fc009889b0d660eaa02dc00f12be0c8c46d80511392001400f817d0d66009448a80131136161c0c384f30a0226cc4c0803f00b60e9c0d881b3085201ac05e80e10252139a02dc6b3001e257c01280511392076c0fd815302d211cc1a7805a80a3044c0c64037800a245401b8017802e01ea01bc00f12be007c0be86b3004a0a2c4e48b4715361b0c2ab847302a616d404f401f803e01ea007c00f0dea01ea01ac1b70f11008e0b78788801f001400780a7006a140c44d834509f2269c011828b13920bcc16e81cb1af9008e01a84f9134e003c011832500ed00d6053800f003e00d412583790d82252c01b80471136013427b805506ba26ca023c005122a039c1a281ad12620ef40148097015202da014c811005236a201bc00f006a0c9401b889b008e01444d340578492015a028c01f04ae013427b89b30282180c17d4047878a00de00780350d82029c0738345035a10e412481c51a5208d40d58422806b007c053804f113613fc0c7400f814e00d40ee82ef000a00d400781bd03ba0d1414589c905ba072c1074035934e003c238846b000a245436286c30496098c05483c5134e001448a81ad09de26cc27e89810b0224c40d288db01ee0e9c4088345005302f4558400f801e) (q (ReplayFast.packedGroup 6 0x2c002891512be004c44d833d0002003c4e589c913ba06143f940118012001c0058005122a00544af400b8002003c4e58005122a000c46d800b0bea27241be80111136005c1048a0d105600dc15c40178012236c008889b09fe269c2fa89c90036002a008c009000a245400789cb11b617d44e483f500160df41f8800700020cec30e85810b96065c118801900d20aa416b80cb010a30140fa80308017002400789cb00021a8c0028915000625bc436895f002617a42a5889b0bea20c441d8367025a0ae463187bd07ea183406085930da215ac221819903fa07a42c24009800e005c008801713020024003c001001e272c0028915000624c40068007013e002c00e889b096628344158051025a183404a401d8016027c0008931001a0fc400789cb000a000c1a2861d0476272414b85ca8017009400789cb126200140018001001a001c6d4837d013e0b741a280410161001e0008931001a001448a82e5001e272c3518003013e0854005801d113612cc3c68a0d09ee28cc3238a87105626cc003812d12961834197809500aa19cc1d380b8803b0b3c1a28aff1285002e0128931000a245404f800f1396000400683f105ca000c4b7886d068a02c430e832f12960ef4005801d06fa2724014811b009d00764988005122a003c4e58001013e21b44b7800d000602c4197894b001614843518431134e0fc430e84170872011c1e1856b0e8620ec53a843b1b76287200dc37d05ae01bc00cc3f508161d2200bcda111b5003600789cb000a24544b7886d12be040425f807900fe012c4188c328003027c000800d12be0ce40df801700ea08d40e28284802f056c19c8b7d0b7900360068001013e001448a80131136087426c80170032272411280331841006600789cb000a2454009889b067a178c033827903920fac4a581270651005e0068001013e001448a80158026226c19e8aff03fe1e22006c001013e0034008c95f01ce0092006c9810002027c004c005122a004c097889a8003027c0078931001a257c0df80110012005404a829b07ea000430181550ade16f40dc81c508810056498800900aa005444d84f7021d00564988009002200344af81bf013e003c4e5800500060d14058861d156209840b380f703f6071406b4009801a257c04f89811b5200240104011801a257c0df809f0022005404a829b000215342a4815508e616f400c8438802b00344af809f0022008400489808023003404f89c91b520154008889b04fe00ea008c95f059e0d340728788801b003400e807a801b001448a80131136027c00689a700f6004401f822507ea017400a8033049204440008436802b0fd402981f1052605aa008c3471841003600289150026226c00789cb000621b400884ef139226cc27e8249028226040aa8374801300ac13881ea800700240538003001a007c4af400d8006029c0048005002e2452001c0a70012000c0d380e7113613fc4d380f3007a0024053800301ce226c4ee84f7005e0132001c003000a24544af8101002603cc00a40038012000c006801b003f039c177401b801a000c0048005122a257c00bc0130442226a006c00305de00344af88db0bea2724090800902b6067c19d832c801b001448a88db00060024009889b0a0217a4279840e8007002400289150006005c4af800d0026226c2ee8d370072062400d4017837e069c0ad83390846022411a400d934e000c004823f0b7d000e46d8003037e069c00b800d01e6226c2fa8026802f000c1f88005122a236c00789cb134e17d4099400391b60024001800f000a24544af80131136177400b89a701e617d44e48c17023210e425c8023003211cc084839c802f001448a80131136236c00484ef1366032412484e4801301241778017000624c40048049003e010c0cf83451a6e084200bc00312620024024801f0086001400789cb134e011427d8016803f007c46d4049801224c400289150006012444d801312be069c02b80f300b200f61be803c80b3001448a8051106229d421f4057800a2454024889b0026257c00180091262027c17289a7008a028c506882b00a20b741be816480a3003c12d89ca809317740048931000a003c4e58003013e010c1a280b1049a252c0228d3701e612a461884cf017a2f4c21a80fb028d011600189310012010c126894b000a269c040893100120ef4002891505ca003c4e5800312de21b44e4879d07d604b44f7846703ae0734418851302ba29d404e82228087001448a800f139625bc436895f02020ed425f87f300fd00de290806e8013002444d8503113600dc2df403d82320132010c2dd004100de00289150026257c07981a7037e015c21c40278a0a272408c8980804306fc01e4009800a245449882e5001e272c001896f10da002469b802112be009c191810309e6236c4d9828b1392083c01f802d0322084c01b80bd01d2315201bc0030042257c4b7800f139621b427989b30516272400289151a6e00fc0168191033a01ac0aa821302f6040c27384e90ad605a401b8159008a335c02140459a6e133c2248da50d26181c15382010f11010e0028915001e272c001896f10da148411b813d02561afc23988310f72048c127894a806f084c348859d0c1a1274224842b0d7e2a442ca402d82060b9411380f1017a03343e48213076208b40e48b53141a) (ReplayFast.packedGroup 4 0x3b20c6400082ef0006000404f85011302019426f4003800a24540008003013e257c006801309e624c410e889a8007002404f8001001e272c00280030a06226c058800b09be098409081670f1e1cb4003806a8017001400789cb122a000c04f80010a06226c0588531059e0cbc4a580c50a0207240bc89808013027c0008005122a257c009889b0442001448a895f0026226c000886d12de003c4e580030a02260404f803f042a24c414589c9001213cc08189b30022283450e8b53012e026c052800b005900463d9882b0aba2eac15a854080170b940e481cd0ada1ce41b481f5045e08b407482cb03c6139a004c931000a24540058a1d00122d4a005c001000a2454007895f13960a2c4e484f31366000c249894b10da25bc009889b013e08543ca8a0d0fea1ecc4158bab0aba15041d3806d00fa139c0da80cd04c9002600289150006029404d809f10da25bc10a803509ad001e0d9826e8003001c004800b0022039c19c8001023a0f1c4ee82dd06fa0a6c0b082a300c6023406a4001800e002c00880e71136003c4e580010012001448a80030602005450680ed012900564e4800700160044073889b001201540af803a8023002c0048007000a24544af801311360cf401f8d1500220894019806718ce05b2008c011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h60 h64 h66 h73 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,Z1634,(R u37 Z2720 37)⟩,⟨⟨(R u71 Z362 71),Z3940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,(R u101 Z1936 101),Z2887⟩,⟨⟨Z609,Z4016,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),(R u60 (R u44 Z2240 44) 60),(R Z3315 u124 124)⟩,⟨⟨Z768,Z4108,Z768,Z768⟩,Z1534,Z2418,Z3534⟩⟩,⟨⟨⟨Z61,Z3866,Z61,Z61⟩,Z998,Z1656,Z2771⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,(R u71 Z1172 71),Z2048,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z675 u30 30),Z4035,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3337⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1550,Z2476,Z3579⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3898,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1050,Z1799,Z2795⟩,⟨⟨Z503,Z3978,Z503,Z503⟩,Z1205,(R u44 Z2118 44),Z3204⟩,⟨⟨Z697,Z4054,Z697,Z697⟩,Z1432,Z2358,Z3430⟩,⟨⟨(R u65 Z843 65),Z4149,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1569,(R u52 Z2553 52),Z3661⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3921,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1089,(R u37 Z1882 37),Z2833⟩,⟨⟨(R Z567 u28 28),Z3997,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1228,Z2214,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z723 7),Z4074,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1475,Z2377,Z3488⟩,⟨Z892,Z1595,(R u52 Z2651 52),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z950,Z1640,(R u113 (R u101 Z2738 101) 113)⟩,⟨⟨(R u71 Z366 71),Z3944,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R u101 Z1940 101),Z2895⟩,⟨⟨Z628,Z4022,Z628,Z628⟩,Z1326,Z2276,Z3320⟩,⟨⟨Z775,Z4113,Z775,Z775⟩,Z1538,Z2434,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,(R u37 (R u1 Z1677 1) 37),Z2777⟩,⟨⟨Z459,Z3962,Z459,Z459⟩,Z1182,Z2053,(R u57 Z3112 57)⟩,⟨⟨Z681,Z4040,Z681,Z681⟩,(R (R Z1389 u89 89) u123 123),Z2341,Z3384⟩,⟨⟨Z801,Z4135,Z801,Z801⟩,Z1554,(R Z2484 u108 108),Z3596⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,Z1056,Z1845,Z2799⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,Z1213,(R Z2142 u58 58),(R Z3208 u125 125)⟩,⟨⟨Z701,Z4058,Z701,Z701⟩,(R Z1443 u124 124),Z2365,Z3445⟩,⟨⟨Z864,Z4154,Z864,Z864⟩,Z1581,(R u113 Z2573 113),Z3668⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),(R u101 Z1891 101),Z2839⟩,⟨⟨Z578,Z4001,Z578,Z578⟩,(R u57 Z1244 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3293⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1495 u89 89) u125 125),Z2381,Z3501⟩,⟨Z899,Z1601,(R u60 (R u52 Z2656 52) 60),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,Z1646,Z2758⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),(R Z2907 u116 116)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4026,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R Z1337 u89 89) u122 122),(R u37 Z2287 37),Z3325⟩,⟨⟨Z785,Z4117,Z785,Z785⟩,Z1542,(R u44 Z2448 44),Z3566⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R Z1021 u116 116),Z1736,Z2784⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,Z1191,Z2057,(R u57 Z3124 57)⟩,⟨⟨Z685,Z4044,Z685,Z685⟩,(R (R Z1393 u89 89) u123 123),Z2345,Z3390⟩,⟨⟨Z805,Z4140,Z805,Z805⟩,Z1558,(R u121 (R u113 Z2516 113) 121),Z3615⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3906,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1067,(R (R Z1865 u108 108) u116 116),Z2804⟩,⟨⟨Z538,Z3988,Z538,Z538⟩,Z1220,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z705,Z4063,Z705,Z705⟩,Z1447,Z2369,Z3452⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,Z1585,(R u52 Z2601 52),Z3690⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3929,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1112,(R u101 Z1901 101),Z2855⟩,⟨⟨(R Z594 u108 108),Z4007,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1251 57),(R u44 Z2227 44),Z3300⟩,⟨⟨(R u71 Z746 71),Z4093,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1499 u89 89) u125 125),Z2394,Z3509⟩,⟨Z908,Z1606,(R u60 (R u52 Z2662 52) 60),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u52 Z974 52),Z1652,Z2767⟩,⟨⟨Z443,Z3953,Z443,Z443⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),(R Z2911 u116 116)⟩,⟨⟨Z656,Z4030,Z656,Z656⟩,Z1355,(R u101 Z2304 101),Z3331⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,Z1546,Z2464,Z3572⟩⟩,⟨⟨⟨Z184,Z3883,Z184,Z184⟩,Z1028,Z1755,Z2791⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3973,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1198,(R u57 Z2067 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z690,Z4049,Z690,Z690⟩,Z1425,Z2349,Z3424⟩,⟨⟨(R u1 Z814 1),Z4145,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1563,(R u121 (R u113 Z2529 113) 121),Z3619⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3915,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1077,(R (R Z1869 u108 108) u116 116),Z2815⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,Z1224,Z2170,Z3247⟩,⟨⟨(R u7 Z714 7),Z4070,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1469 u30 30),Z2373,Z3458⟩,⟨Z882,Z1590,Z2639,Z3710⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3935,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1124,Z1931,(R u52 Z2860 52)⟩,⟨⟨(R Z598 u108 108),Z4011,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1296,(R u60 (R u44 Z2235 44) 60),Z3310⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,Z1530,Z2411,Z3527⟩,⟨Z932,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2700,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,Z1635,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z3941,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1132 7),(R u101 Z1937 101),Z2888⟩,⟨⟨(R Z620 u5 5),Z4017,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1313 u30 30) u58 58),(R u60 (R u44 Z2242 44) 60),Z3317⟩,⟨⟨Z770,Z4109,Z770,Z770⟩,Z1535,Z2420,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1657,Z2772⟩,⟨⟨Z456,Z3959,Z456,Z456⟩,(R u71 Z1174 71),Z2049,(R u57 Z3106 57)⟩,⟨⟨(R Z677 u30 30),Z4036,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3339⟩,⟨⟨Z798,Z4132,Z798,Z798⟩,Z1551,Z2477,Z3589⟩⟩,⟨⟨⟨Z247,Z3899,Z247,Z247⟩,Z1051,(R Z1814 u97 97),Z2796⟩,⟨⟨Z509,Z3980,Z509,Z509⟩,Z1209,(R u44 Z2121 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z698,Z4055,Z698,Z698⟩,Z1434,Z2359,Z3439⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4151,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1571,(R u52 Z2554 52),Z3663⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3922,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1097 u30 30),(R u37 Z1885 37),Z2834⟩,⟨⟨Z573,Z3998,Z573,Z573⟩,Z1232,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z725 7),Z4075,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1476,Z2378,Z3489⟩,⟨Z894,Z1597,(R u60 (R u52 Z2652 52) 60),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z1641,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3945,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1141 7),(R u101 Z1941 101),Z2900⟩,⟨⟨Z629,Z4023,Z629,Z629⟩,Z1331,(R u37 Z2278 37),Z3321⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,Z1539,Z2435,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u116 116),Z1712,Z2780⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,Z1184,Z2054,(R u57 Z3116 57)⟩,⟨⟨Z682,Z4041,Z682,Z682⟩,(R (R Z1390 u89 89) u123 123),Z2342,Z3385⟩,⟨⟨Z802,Z4136,Z802,Z802⟩,Z1555,Z2485,Z3610⟩⟩,⟨⟨⟨Z293,Z3903,Z293,Z293⟩,Z1058,Z1848,Z2800⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,Z1215,Z2161,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z702,Z4059,Z702,Z702⟩,(R Z1444 u124 124),Z2366,Z3446⟩,⟨⟨Z866,Z4156,Z866,Z866⟩,Z1582,Z2586,Z3670⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3926,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1105,(R u101 Z1892 101),Z2841⟩,⟨⟨Z583,Z4002,Z583,Z583⟩,(R u57 Z1245 57),(R (R Z2221 u108 108) u123 123),Z3294⟩,⟨⟨(R u71 Z740 71),Z4085,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3503⟩,⟨Z901,Z1602,(R u60 (R u52 Z2658 52) 60),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1647,Z2762⟩,⟨⟨(R u1 Z389 1),Z3950,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),(R Z2908 u116 116)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4027,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1338 u89 89) u122 122),(R u37 Z2291 37),Z3326⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,Z1543,(R u44 Z2453 44),Z3568⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,(R Z1022 u116 116),Z1749,Z2786⟩,⟨⟨Z482,Z3970,Z482,Z482⟩,Z1193,Z2059,Z3158⟩,⟨⟨Z687,Z4045,Z687,Z687⟩,Z1421,Z2346,Z3397⟩,⟨⟨Z806,Z4141,Z806,Z806⟩,Z1559,(R u121 (R u113 Z2519 113) 121),Z3616⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3907,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R Z1866 u108 108),Z2805⟩,⟨⟨(R Z540 u73 73),Z3989,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1221,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4064,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1461,Z2370,Z3454⟩,⟨⟨Z878,Z4161,Z878,Z878⟩,Z1586,(R (R Z2620 u49 49) u59 59),Z3699⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3930,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1120,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2856⟩,⟨⟨(R Z595 u108 108),Z4008,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2229 44) 60),Z3304⟩,⟨⟨(R u71 Z748 71),Z4095,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1527,Z2401,Z3517⟩,⟨(R Z915 u66 66),Z1614,(R u60 (R u52 Z2664 52) 60),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u52 Z977 52),Z1653,Z2768⟩,⟨⟨Z446,Z3954,Z446,Z446⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z659,Z4032,Z659,Z659⟩,Z1358,(R u101 Z2311 101),Z3333⟩,⟨⟨Z794,Z4122,Z794,Z794⟩,Z1547,Z2465,Z3574⟩⟩,⟨⟨⟨Z185,Z3886,Z185,Z185⟩,Z1032,(R (R Z1761 u66 66) u97 97),Z2792⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3974,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1199,(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z693,Z4050,Z693,Z693⟩,Z1426,Z2350,Z3425⟩,⟨⟨(R u1 Z817 1),Z4146,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1565,(R u121 (R u113 Z2532 113) 121),Z3620⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3916,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1080,(R (R Z1870 u108 108) u116 116),Z2817⟩,⟨⟨(R u44 Z550 44),Z3993,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1225,(R u44 Z2174 44),Z3257⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1470 u30 30),Z2374,Z3469⟩,⟨Z884,Z1591,(R (R Z2645 u116 116) u123 123),Z3713⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3936,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R u101 Z1932 101),(R u52 Z2866 52)⟩,⟨⟨Z599,Z4012,Z599,Z599⟩,(R (R Z1309 u28 28) u30 30),(R u44 Z2236 44),(R Z3311 u124 124)⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1531,Z2412,Z3528⟩,⟨Z935,(R (R Z1630 u30 30) u64 64),(R u37 Z2703 37),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z947,Z1637,(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨(R u71 Z364 71),Z3942,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),(R u101 Z1938 101),Z2889⟩,⟨⟨(R Z621 u5 5),Z4018,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u60 (R u44 Z2243 44) 60),Z3318⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1536,Z2430,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1658,Z2773⟩,⟨⟨Z457,Z3960,Z457,Z457⟩,(R u71 Z1175 71),Z2051,(R u57 Z3110 57)⟩,⟨⟨(R Z678 u30 30),Z4038,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1384,Z2335,Z3341⟩,⟨⟨Z799,Z4133,Z799,Z799⟩,Z1552,(R Z2482 u108 108),Z3591⟩⟩,⟨⟨⟨Z261,Z3900,Z261,Z261⟩,Z1053,(R Z1817 u97 97),Z2797⟩,⟨⟨Z514,Z3981,Z514,Z514⟩,Z1210,(R u44 Z2130 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z699,Z4056,Z699,Z699⟩,Z1437,Z2361,Z3441⟩,⟨⟨(R u65 Z849 65),Z4152,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1574,(R u52 Z2557 52),Z3665⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3923,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1098 u30 30),(R u37 (R Z1888 u5 5) 37),Z2836⟩,⟨⟨Z575,Z3999,Z575,Z575⟩,(R u57 Z1239 57),(R (R Z2218 u105 105) u108 108),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z733 71),Z4077,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1487,Z2379,Z3491⟩,⟨Z895,Z1598,(R u52 Z2654 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,Z1644,Z2753⟩,⟨⟨(R u71 Z369 71),Z3946,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),Z1957,Z2901⟩,⟨⟨Z635,Z4024,Z635,Z635⟩,(R Z1335 u89 89),(R u37 Z2281 37),Z3322⟩,⟨⟨Z778,Z4115,Z778,Z778⟩,Z1540,(R u44 Z2436 44),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1019 u116 116),Z1730,Z2781⟩,⟨⟨Z462,Z3964,Z462,Z462⟩,Z1186,Z2055,(R u57 Z3117 57)⟩,⟨⟨Z683,Z4042,Z683,Z683⟩,(R (R Z1391 u89 89) u123 123),Z2343,Z3386⟩,⟨⟨Z803,Z4138,Z803,Z803⟩,Z1556,(R Z2486 u108 108),Z3613⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3904,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1060,Z1851,Z2801⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1217,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z703,Z4060,Z703,Z703⟩,(R Z1445 u124 124),Z2367,Z3449⟩,⟨⟨Z869,Z4157,Z869,Z869⟩,Z1583,(R (R Z2593 u116 116) u122 122),Z3675⟩⟩,⟨⟨⟨Z334,Z3927,Z334,Z334⟩,Z1108,(R u101 Z1895 101),Z2843⟩,⟨⟨Z584,Z4005,Z584,Z584⟩,(R u57 Z1248 57),(R (R Z2222 u105 105) u123 123),Z3298⟩,⟨⟨(R u71 Z742 71),Z4087,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1497 u125 125),Z2388,Z3505⟩,⟨Z903,Z1604,(R u52 Z2660 52),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z1649,Z2764⟩,⟨⟨(R u1 Z398 1),Z3951,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),Z2909⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4028,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2294 37),Z3327⟩,⟨⟨Z788,Z4119,Z788,Z788⟩,Z1544,(R Z2459 u64 64),Z3569⟩⟩,⟨⟨⟨Z153,Z3881,Z153,Z153⟩,Z1023,Z1750,Z2788⟩,⟨⟨Z485,Z3971,Z485,Z485⟩,Z1196,Z2060,Z3166⟩,⟨⟨Z688,Z4046,Z688,Z688⟩,Z1422,Z2347,Z3415⟩,⟨⟨Z808,Z4142,Z808,Z808⟩,Z1560,(R u121 (R u113 Z2523 113) 121),Z3617⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3908,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),(R Z1867 u116 116),Z2806⟩,⟨⟨(R Z541 u73 73),Z3990,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1222,(R (R Z2168 u105 105) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4067,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1467,Z2371,Z3455⟩,⟨⟨Z879,Z4163,Z879,Z879⟩,Z1588,(R u113 Z2632 113),Z3706⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3931,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u37 Z1913 37),Z2858⟩,⟨⟨(R Z596 u108 108),Z4009,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u57 Z1254 57),(R u60 (R u44 Z2231 44) 60),Z3305⟩,⟨⟨(R u71 Z749 71),Z4099,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1528,Z2404,Z3519⟩,⟨Z917,(R (R Z1627 u28 28) u30 30),(R u60 (R u52 Z2665 52) 60),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z991 u28 28),Z1654,Z2769⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,(R u71 Z1169 71),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z661,Z4033,Z661,Z661⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2317 101),Z3335⟩,⟨⟨Z795,Z4124,Z795,Z795⟩,Z1548,Z2469,Z3575⟩⟩,⟨⟨⟨Z186,Z3895,Z186,Z186⟩,(R Z1046 u5 5),(R (R Z1763 u66 66) u97 97),Z2793⟩,⟨⟨Z493,Z3975,Z493,Z493⟩,Z1200,Z2086,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z694,Z4051,Z694,Z694⟩,Z1428,Z2351,Z3427⟩,⟨⟨(R u1 Z823 1),Z4147,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1566,(R u113 (R Z2537 u97 97) 113),Z3632⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3919,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1083,(R u37 Z1875 37),Z2824⟩,⟨⟨(R u44 Z553 44),Z3994,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1226,(R u44 Z2177 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z720 7),Z4072,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1471 u30 30),Z2375,Z3472⟩,⟨Z887,Z1592,(R u52 Z2648 52),Z3726⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3938,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,(R u101 Z1933 101),(R u52 Z2872 52)⟩,⟨⟨Z602,Z4013,Z602,Z602⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u60 (R u44 Z2237 44) 60),(R Z3312 u124 124)⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,Z1532,Z2414,Z3530⟩,⟨Z938,(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,Z948,Z1639,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3943,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),(R u101 Z1939 101),Z2893⟩,⟨⟨(R Z625 u5 5),Z4019,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1325,(R u44 Z2245 44),Z3319⟩,⟨⟨Z774,Z4112,Z774,Z774⟩,Z1537,Z2432,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,(R u37 (R u1 Z1666 1) 37),Z2776⟩,⟨⟨Z458,Z3961,Z458,Z458⟩,Z1177,Z2052,(R u57 Z3111 57)⟩,⟨⟨Z680,Z4039,Z680,Z680⟩,(R Z1388 u89 89),Z2339,Z3382⟩,⟨⟨Z800,Z4134,Z800,Z800⟩,Z1553,(R Z2483 u108 108),Z3593⟩⟩,⟨⟨⟨Z264,Z3901,Z264,Z264⟩,Z1054,Z1818,Z2798⟩,⟨⟨Z515,Z3982,Z515,Z515⟩,Z1212,(R u44 Z2132 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z700,Z4057,Z700,Z700⟩,(R Z1442 u124 124),Z2362,Z3443⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4153,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1580,(R (R Z2566 u49 49) u58 58),Z3666⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3924,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1100 u30 30),(R u101 Z1889 101),Z2837⟩,⟨⟨Z577,Z4000,Z577,Z577⟩,(R u57 Z1242 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3292⟩,⟨⟨(R u71 Z736 71),Z4078,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1494 u89 89),Z2380,Z3500⟩,⟨Z897,Z1600,(R u60 (R u52 Z2655 52) 60),Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3827,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z958,Z1645,Z2755⟩,⟨⟨(R u71 Z370 71),Z3948,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1962 7) 37),(R Z2906 u116 116)⟩,⟨⟨Z641,Z4025,Z641,Z641⟩,(R (R Z1336 u89 89) u122 122),(R u37 Z2285 37),Z3324⟩,⟨⟨Z780,Z4116,Z780,Z780⟩,Z1541,(R u44 Z2442 44),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1020 u116 116),Z1734,Z2783⟩,⟨⟨Z478,Z3965,Z478,Z478⟩,Z1187,Z2056,(R u57 Z3118 57)⟩,⟨⟨Z684,Z4043,Z684,Z684⟩,(R Z1392 u123 123),Z2344,Z3388⟩,⟨⟨Z804,Z4139,Z804,Z804⟩,Z1557,(R Z2487 u108 108),Z3614⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3905,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1064,Z1857,Z2802⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,Z1219,(R (R Z2165 u105 105) u108 108),Z3211⟩,⟨⟨Z704,Z4061,Z704,Z704⟩,(R Z1446 u124 124),Z2368,Z3451⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1584,Z2594,Z3677⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3928,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1109,(R u101 Z1896 101),Z2847⟩,⟨⟨Z593,Z4006,Z593,Z593⟩,(R u57 Z1250 57),(R u60 (R u44 Z2226 44) 60),Z3299⟩,⟨⟨(R u71 Z745 71),Z4091,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1498 u89 89) u125 125),Z2392,Z3506⟩,⟨Z905,Z1605,(R u60 (R u52 Z2661 52) 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1650,Z2766⟩,⟨⟨Z440,Z3952,Z440,Z440⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R Z2910 u116 116)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,Z1341,(R u37 Z2296 37),Z3328⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,Z1545,Z2463,Z3570⟩⟩,⟨⟨⟨Z154,Z3882,Z154,Z154⟩,Z1025,Z1752,Z2790⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3972,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1197,Z2061,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z689,Z4048,Z689,Z689⟩,Z1423,Z2348,Z3422⟩,⟨⟨Z811,Z4143,Z811,Z811⟩,Z1562,(R u121 (R u113 Z2525 113) 121),Z3618⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3910,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R (R Z1868 u108 108) u116 116),Z2811⟩,⟨⟨(R Z545 u73 73),Z3991,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1223,(R (R Z2169 u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4069,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1468 u30 30),Z2372,Z3456⟩,⟨⟨Z881,Z4164,Z881,Z881⟩,Z1589,(R u113 Z2636 113),Z3708⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3932,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1123,(R u37 Z1915 37),Z2859⟩,⟨⟨(R Z597 u108 108),Z4010,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1288,(R u60 (R u44 Z2233 44) 60),Z3306⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1529,Z2409,Z3524⟩,⟨Z926,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u60 (R u52 Z2667 52) 60),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,Z997,Z1655,Z2770⟩,⟨⟨Z452,Z3956,Z452,Z452⟩,(R u71 Z1171 71),Z2032,(R u57 Z2928 57)⟩,⟨⟨(R Z673 u30 30),Z4034,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3336⟩,⟨⟨Z796,Z4125,Z796,Z796⟩,Z1549,Z2475,Z3577⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,(R Z1049 u5 5),Z1765,Z2794⟩,⟨⟨Z499,Z3976,Z499,Z499⟩,Z1202,Z2117,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z696,Z4053,Z696,Z696⟩,Z1431,Z2356,Z3428⟩,⟨⟨(R u65 Z840 65),Z4148,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1568,Z2541,Z3641⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3920,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1088,(R u37 Z1876 37),Z2829⟩,⟨⟨(R u44 Z559 44),Z3995,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1227,Z2183,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4073,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1472 u30 30),Z2376,Z3473⟩,⟨Z891,Z1594,(R u60 (R u52 Z2649 52) 60),Z3727⟩⟩,⟨⟨⟨Z360,Z3939,Z360,Z360⟩,Z1127,(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u60 (R u44 Z2239 44) 60),(R Z3313 u124 124)⟩,⟨⟨Z764,Z4107,Z764,Z764⟩,Z1533,Z2415,Z3531⟩,⟨Z940,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
