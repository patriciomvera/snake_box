import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2097872 : Store4 := (node (node (node (node (node (lf 155653) (lf 139101174472885) (lf 8121098343) (lf 3408249)) (node (lf 117110136348821) (lf 98531217785703672605851654) (lf 8523817079) (lf 13892812828)) (node (lf 29139809902597) (lf 5704933395) (lf 141304224686305) (lf 136351925076026)) (node (lf 132503030800529) (lf 68725987057693) (lf 3359035) (lf 15033221216))) (node (node (lf 110512261243017) (lf 69823350956079) (lf 7449976939) (lf 3408255)) (node (lf 1261021641035644936) (lf 630851) (lf 8389615723) (lf 13892911144)) (node (lf 1342130966160048171) (lf 12618104422856248672278) (lf 3285391) (lf 1695811)) (node (lf 12819308695) (lf 123709890863261) (lf 3162443) (lf 12819308695))) (node (node (lf 113261375897744) (lf 17114325179) (lf 132507057627309) (lf 15033171975)) (node (lf 121508719730843) (lf 15906513101) (lf 139104127525053) (lf 116559775957036)) (node (lf 7449485359) (lf 136903762043033) (lf 3178773) (lf 136352864600136)) (node (lf 16711622809) (lf 105785658228184424664121374) (lf 3490135) (lf 16711622809))) (node (node (lf 46730922074131) (lf 565315) (lf 1974385) (lf 116558433779736)) (node (lf 4362330141) (lf 1958095) (lf 140754602934462) (lf 123157382692916)) (node (lf 62126769446929) (lf 6241869851) (lf 3227943) (lf 16913129596)) (node (lf 104466222637210) (lf 1013431976714764496) (lf 3424613) (lf 104466222637210)))) (node (node (node (lf 4630618117) (lf 103915996946589) (lf 8121016361) (lf 3539321)) (node (lf 116560313417877) (lf 1646665) (lf 8523800663) (lf 10469818396)) (node (lf 3557072901) (lf 1531274456545771588) (lf 141303956250817) (lf 109964048269376)) (node (lf 3959840787) (lf 105180088500219139439820828) (lf 3244351) (lf 139653010145376))) (node (node (lf 9887797112474236461060) (lf 11732696719070832476190) (lf 1941613) (lf 10200743943)) (node (lf 119309428007061) (lf 12175328519692063703106) (lf 8523833435) (lf 11275124776)) (node (lf 11068532859376786292772) (lf 122060287959238) (lf 3449251) (lf 835651)) (node (lf 1507478) (lf 139103053717661) (lf 3342667) (lf 1507478))) (node (node (lf 401425) (lf 17114325151) (lf 138554371571884) (lf 16912449543)) (node (lf 990895282651873420) (lf 15906611405) (lf 1153060608667254972) (lf 131952938975276)) (node (lf 7449600047) (lf 136903762026697) (lf 3277079) (lf 14228774996)) (node (lf 136901614280873) (lf 140202833862815) (lf 3244381) (lf 136901614280873))) (node (node (lf 29139004497941) (lf 46734412161093) (lf 1153054011731837136) (lf 131951596797976)) (node (lf 4362313753) (lf 101553901283135817486237712) (lf 141304359002353) (lf 138550545711156)) (node (lf 132503030849709) (lf 14832853147) (lf 3391789) (lf 123159530176596)) (node (lf 106115557187765) (lf 1153045214430691536) (lf 3359083) (lf 106115557187765)))) (node (node (node (lf 73735) (lf 7084401006900703232156) (lf 925737) (lf 3391869)) (node (lf 10256777031044682629126) (lf 5436416069) (lf 141303956054201) (lf 139648446742556)) (node (lf 101166882300040) (lf 1531274456545656852) (lf 9482770506747171569856) (lf 117660629778496)) (node (lf 1387137825643986964) (lf 123709890977949) (lf 3375425) (lf 17046683750))) (node (node (lf 112161729937549) (lf 140200686117051) (lf 8389533805) (lf 12080021511)) (node (lf 972878684850651272) (lf 14631420108) (lf 2072701) (lf 139649252048936)) (node (lf 129754989985965) (lf 123709622509781) (lf 3195149) (lf 17046683715)) (node (lf 12416622761) (lf 9298154428528259072156) (lf 3375445) (lf 12416622761))) (node (node (lf 936845489248239752) (lf 106115691421873) (lf 69826572574767) (lf 94568200896536)) (node (lf 516127) (lf 1695823) (lf 14093884496544902529086) (lf 102266661453876)) (node (lf 26941189365801) (lf 123709622395033) (lf 3424537) (lf 15034081376)) (node (lf 136902151184537) (lf 9371954918371161129118) (lf 3277151) (lf 136902151184537))) (node (node (lf 46732801155093) (lf 5704818693) (lf 1153054011597390000) (lf 92369446043676)) (node (lf 4362280977) (lf 123709085556881) (lf 141304358969569) (lf 109963645616186)) (node (lf 106114751766697) (lf 53332555817045) (lf 3178801) (lf 138552693194836)) (node (lf 103916399665325) (lf 7315431461) (lf 3408241) (lf 103916399665325)))) (node (node (node (lf 40134926082057) (lf 1564735) (lf 8121098313) (lf 3506557)) (node (lf 117658348617879) (lf 936859236700815496) (lf 16711876792) (lf 105564391079976)) (node (lf 101166882300040) (lf 120960574849172) (lf 3195139) (lf 136352327729216)) (node (lf 12617973941) (lf 123709890928845) (lf 3547567) (lf 138555109113976))) (node (node (lf 1433745) (lf 140200686117039) (lf 8389500973) (lf 13422362631)) (node (lf 120409073885339) (lf 6241755205) (lf 1711436586065690716) (lf 11543273516)) (node (lf 1433647) (lf 123709622509769) (lf 3244303) (lf 117661166649416)) (node (lf 12953526425) (lf 69825498701855) (lf 3539285) (lf 12953526425))) (node (node (lf 5570207763) (lf 1153027620231151800) (lf 110621361578709332299202606) (lf 10201096216)) (node (lf 6375858207) (lf 909391) (lf 141304358756543) (lf 12080242740)) (node (lf 35737416605737) (lf 9150562459341049888920) (lf 3244315) (lf 16107823216)) (node (lf 11585104751532957909034) (lf 1585320401457348688) (lf 3408225) (lf 11585104751532957909034))) (node (node (lf 83418980732527781374738436) (lf 14228750533) (lf 1007699) (lf 105563585773596)) (node (lf 10625756948515482959888) (lf 132505178546321) (lf 141304358772929) (lf 117660227125306)) (node (lf 132504104607917) (lf 53332555767885) (lf 3424565) (lf 131955757547606)) (node (lf 139100906021037) (lf 925799) (lf 3391859) (lf 139100906021037))))) (node (node (node (node (lf 1161964988953313284) (lf 106115557073053) (lf 7584145481) (lf 3424633)) (node (lf 98966516727957) (lf 117661570236615) (lf 8121147495) (lf 116558702215196)) (node (lf 3557105701) (lf 5839151123) (lf 141304224686273) (lf 138550948364346)) (node (lf 132504104607889) (lf 68725718556749) (lf 3391803) (lf 131956428636256))) (node (node (lf 92369178460297) (lf 69823350956063) (lf 7315742763) (lf 3441023)) (node (lf 84122774184073) (lf 876621) (lf 8389615707) (lf 116559507521576)) (node (lf 1342130966965370923) (lf 12618104419007622332438) (lf 3293443) (lf 14227767363)) (node (lf 12752191638) (lf 139103322218653) (lf 3195211) (lf 12752191638))) (node (node (lf 1187857) (lf 140200551866543) (lf 139104127393965) (lf 835591)) (node (lf 846763051944411276) (lf 14832738501) (lf 140754468831452) (lf 117659287601196)) (node (lf 4228243499) (lf 123709622493385) (lf 3227925) (lf 138551887888456)) (node (lf 106115288703145) (lf 123710025195735) (lf 3539287) (lf 106115288703145))) (node (node (lf 29139004465171) (lf 581699) (lf 7584210993) (lf 117657945423896)) (node (lf 4362330137) (lf 1712209) (lf 1153061708313116862) (lf 12080431156)) (node (lf 91882494582086001678942224) (lf 6376087579) (lf 3195179) (lf 17046683727)) (node (lf 104466222637210) (lf 1153045214564942040) (lf 3359079) (lf 104466222637210)))) (node (node (node (lf 2483200005) (lf 139100905971885) (lf 6912811049) (lf 3187075)) (node (lf 1237015) (lf 44535120453701) (lf 7986798679) (lf 131951865233436)) (node (lf 1324083581899038726) (lf 1531274456545771540) (lf 141303956119745) (lf 12885549120)) (node (lf 1482805) (lf 105181121531399715726917660) (lf 3277119) (lf 16107044966))) (node (node (lf 95118293082253) (lf 12953575611) (lf 68727060930667) (lf 10469212167)) (node (lf 828746454143238280) (lf 1695949) (lf 8523833403) (lf 131952670539816)) (node (lf 11068532859376786292748) (lf 999917878962077846) (lf 3514795) (lf 16107044931)) (node (lf 12752191638) (lf 139103053652125) (lf 3178833) (lf 12752191638))) (node (node (lf 663569) (lf 1581121) (lf 1957999) (lf 17046683655)) (node (lf 990895282651824268) (lf 14832738445) (lf 139104060407996) (lf 136350985551916)) (node (lf 12819243183) (lf 119311307448473) (lf 3326231) (lf 14362001487)) (node (lf 136901614280857) (lf 140202699612375) (lf 3277149) (lf 136901614280857))) (node (node (lf 46731190542357) (lf 5704851525) (lf 1085498367919390896) (lf 136349643374616)) (node (lf 6509797401) (lf 123709085556937) (lf 141304359002337) (lf 139650057355316)) (node (lf 106114751783081) (lf 14967070875) (lf 3440941) (lf 14227914836)) (node (lf 106115557187757) (lf 892997) (lf 3285391) (lf 106115557187757)))) (node (node (node (lf 188423) (lf 9298023808194401697964) (lf 991305) (lf 3416479)) (node (lf 10671562903) (lf 12101424440460528091144) (lf 17181909208) (lf 94569274638376)) (node (lf 12349472937) (lf 120960776315076) (lf 9482770504547611443392) (lf 123158187999296)) (node (lf 1387137825643986964) (lf 139103053766869) (lf 3408193) (lf 136355548954736))) (node (node (lf 385041) (lf 12953575599) (lf 68727060930637) (lf 12482723847)) (node (lf 1269787) (lf 1679437) (lf 1711436586065690716) (lf 98967589650476)) (node (lf 1062952877965025420) (lf 119311441764553) (lf 3326221) (lf 13422420040)) (node (lf 12416622745) (lf 9298167940976408625308) (lf 3391829) (lf 12416622745))) (node (node (lf 1543675923) (lf 141300197744817) (lf 69826438324327) (lf 98966247473176)) (node (lf 778271) (lf 663631) (lf 14093884496544902398014) (lf 105565196386356)) (node (lf 35737416622125) (lf 136904298930329) (lf 3490073) (lf 835663)) (node (lf 136901614182553) (lf 9371954918370892693662) (lf 3318163) (lf 136901614182553))) (node (node (lf 29139004465157) (lf 117111747322053) (lf 1007735) (lf 94568469331996)) (node (lf 6509764625) (lf 132505178579089) (lf 141304358969537) (lf 12482895930)) (node (lf 97318390276241) (lf 68725987057755) (lf 3326257) (lf 139652204838996)) (node (lf 103916399665309) (lf 195720318058532) (lf 3457393) (lf 103916399665309)))) (node (node (node (lf 92919001391241) (lf 35738356244527) (lf 8121098281) (lf 3539325)) (node (lf 1253401) (lf 972888033719779464) (lf 140754200232120) (lf 11274838056)) (node (lf 101166882300040) (lf 1761367) (lf 3227907) (lf 138551351017536)) (node (lf 103366442524820) (lf 139103322218709) (lf 3227975) (lf 139654620758136))) (node (node (lf 1695889) (lf 140200686117023) (lf 68726792233005) (lf 1695751)) (node (lf 119857371906203) (lf 5167947789) (lf 208915598770268) (lf 109962706092076)) (node (lf 3288719403) (lf 136904298930391) (lf 3260687) (lf 123158724870216)) (node (lf 16711688377) (lf 69825364451415) (lf 3359063) (lf 16711688377))) (node (node (lf 3422740499) (lf 1153027620231151792) (lf 140203907735727) (lf 109961363914776)) (node (lf 10671579287) (lf 1712335) (lf 140203773386943) (lf 13893009460)) (node (lf 35737416605713) (lf 1794139) (lf 3277083) (lf 16643981391)) (node (lf 11585104751532957909018) (lf 141302345490649) (lf 3440993) (lf 11585104751532957909018))) (node (node (lf 99516339658901) (lf 1630279) (lf 1007667) (lf 10469531676)) (node (lf 29140078370853) (lf 132506252353681) (lf 141304224751857) (lf 123157785346106)) (node (lf 132503030833297) (lf 68725987057749) (lf 3473717) (lf 136353804124246)) (node (lf 139100906021021) (lf 991335) (lf 3424627) (lf 139100906021021))))) (node (node (node (node (lf 872488965) (lf 139101174472877) (lf 7584145449) (lf 3449251)) (node (lf 116558702772373) (lf 13826064583) (lf 8121147479) (lf 117658213859356)) (node (lf 29140078338053) (lf 1744981) (lf 141304224555201) (lf 139650460008506)) (node (lf 3959857203) (lf 68725718556701) (lf 3440955) (lf 136354475212896))) (node (node (lf 109961364504713) (lf 69823216705583) (lf 7449960491) (lf 3506559)) (node (lf 119307280507029) (lf 745539) (lf 8389615675) (lf 117659019165736)) (node (lf 1417261) (lf 12618104422856248573974) (lf 3326211) (lf 14362001475)) (node (lf 1556664) (lf 139103053717709) (lf 3244363) (lf 1556664))) (node (node (lf 1140957193) (lf 140200551866527) (lf 138554573168844) (lf 16107044871)) (node (lf 990878240020267148) (lf 15906480325) (lf 140754468831420) (lf 123156845821996)) (node (lf 7449468971) (lf 136904298930389) (lf 3211543) (lf 139651399532616)) (node (lf 136902151184565) (lf 140202833862875) (lf 3178845) (lf 136902151184565))) (node (node (lf 46731190509587) (lf 680003) (lf 13577312605488510795824) (lf 123155503644696)) (node (lf 6509813785) (lf 62128917192777) (lf 140203706269886) (lf 131953475846196)) (node (lf 97318524526761) (lf 6107586587) (lf 3244331) (lf 17047347326)) (node (lf 12617998490) (lf 1153045214564942032) (lf 3408231) (lf 12617998490)))) (node (node (node (lf 4630683653) (lf 139100905971869) (lf 991345) (lf 3219847)) (node (lf 47830433718291) (lf 5436416071) (lf 2039929) (lf 136349911810076)) (node (lf 1384489) (lf 1531270608053633044) (lf 141303419248833) (lf 13893107776)) (node (lf 169328347856932) (lf 123709890978005) (lf 3309887) (lf 16643981414))) (node (node (lf 112710479126669) (lf 106115691405487) (lf 8389501035) (lf 11274616839)) (node (lf 7969822186296669536392) (lf 1794253) (lf 8255266875) (lf 136350717116456)) (node (lf 11068532859376786243596) (lf 122060287959190) (lf 3547567) (lf 16643981379)) (node (lf 1556630) (lf 9298167940976811344076) (lf 3211601) (lf 1556630))) (node (node (lf 11879456909) (lf 4362592305) (lf 69826572574827) (lf 85772107743256)) (node (lf 1302559) (lf 15906480269) (lf 2089087) (lf 138550008840236)) (node (lf 16040583343) (lf 136903762026649) (lf 3375385) (lf 14362992726)) (node (lf 106115288604825) (lf 140202699612319) (lf 3342685) (lf 106115288604825))) (node (node (lf 29138736029701) (lf 46734143692805) (lf 9445818464107209818288) (lf 138548666662936)) (node (lf 4362313745) (lf 132505178579145) (lf 141304359002305) (lf 105565599039546)) (node (lf 132503030849705) (lf 122060556427418) (lf 3457325) (lf 131955623329876)) (node (lf 106115557187741) (lf 892965) (lf 3309935) (lf 106115557187741)))) (node (node (node (lf 319495) (lf 9298023808194401632412) (lf 991273) (lf 3441021)) (node (lf 14429659287) (lf 114912455614661) (lf 17181909176) (lf 98967321215016)) (node (lf 11812544648) (lf 990910679573102740) (lf 3162371) (lf 12885737536)) (node (lf 169328347742228) (lf 121510733455517) (lf 3440961) (lf 138554572243056))) (node (node (lf 9961593105864873607174) (lf 12953575583) (lf 68727060930605) (lf 12885426183)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 208915598884972) (lf 102266124582956)) (node (lf 129754989961356) (lf 136903762043093) (lf 3162383) (lf 13893173320)) (node (lf 16711622837) (lf 1826911) (lf 3424597) (lf 16711622837))) (node (node (lf 1812111379) (lf 141300197728433) (lf 69826438291503) (lf 102264782405656)) (node (lf 6375596059) (lf 647239) (lf 14093884496544365527102) (lf 12080144436)) (node (lf 35737416622121) (lf 136903761928345) (lf 3522841) (lf 1695846)) (node (lf 9150449853405299277976) (lf 1843297) (lf 3342687) (lf 9150449853405299277976))) (node (node (lf 46732801187861) (lf 13691846853) (lf 974931) (lf 98966515908636)) (node (lf 6510092313) (lf 132506252353737) (lf 141304358904033) (lf 13893058618)) (node (lf 132503030833321) (lf 68725718605909) (lf 3375413) (lf 123159664394326)) (node (lf 139100906021045) (lf 7449927751) (lf 3482023) (lf 139100906021045)))) (node (node (node (lf 110511187435657) (lf 35738356244511) (lf 7583899689) (lf 3359103)) (node (lf 1677910037) (lf 972891882211819656) (lf 140754200232120) (lf 109962437656616)) (node (lf 32438747504683) (lf 12618104422856248672326) (lf 3252619) (lf 139650862661696)) (node (lf 12349513876) (lf 123709890928797) (lf 3342663) (lf 139654889193596))) (node (node (lf 1433759) (lf 12819325103) (lf 139104396091597) (lf 14227767303)) (node (lf 119859250970779) (lf 7315628109) (lf 141304224653501) (lf 11543371820)) (node (lf 3288719399) (lf 136903762043081) (lf 3293455) (lf 13422608456)) (node (lf 12416524441) (lf 69825364418591) (lf 3408215) (lf 12416524441))) (node (node (lf 1220629) (lf 1153027620231119024) (lf 131957436039342) (lf 10201194520)) (node (lf 14966579355) (lf 1695943) (lf 140754603065566) (lf 116560312827956)) (node (lf 62126769446957) (lf 6376104027) (lf 3326235) (lf 16644694136)) (node (lf 11585104751532957843482) (lf 141302345490641) (lf 3490145) (lf 11585104751532957843482))) (node (node (lf 117108525703317) (lf 56630687899719) (lf 679987) (lf 109961632350236)) (node (lf 24741763391493) (lf 5839167571) (lf 141304224751841) (lf 12483084346)) (node (lf 106114751733905) (lf 53332555767837) (lf 3506485) (lf 138552827412566)) (node (lf 106115557138605) (lf 843849) (lf 3252619) (lf 106115557138605))))) (node (node (node (node (lf 2483134469) (lf 139101174472861) (lf 8121016393) (lf 3473785)) (node (lf 116560313385109) (lf 14362984647) (lf 8523800679) (lf 123155772080156)) (node (lf 3557138469) (lf 51132995624981) (lf 141303956250849) (lf 12885450816)) (node (lf 3557187603) (lf 68725718491165) (lf 3522875) (lf 138553498501216))) (node (node (lf 109962438246537) (lf 69823216705567) (lf 13355992209000642732074) (lf 3539327)) (node (lf 119307280507017) (lf 876635) (lf 8523833451) (lf 123156577386536)) (node (lf 11068262641749675245580) (lf 122610110881943) (lf 3350935) (lf 15033172035)) (node (lf 12752191638) (lf 121510330736797) (lf 3260747) (lf 12752191638))) (node (node (lf 139277) (lf 17114325167) (lf 131957301805228) (lf 16643981319)) (node (lf 990895282651873428) (lf 13758931085) (lf 140754468700348) (lf 11543560236)) (node (lf 4228243495) (lf 123709622493337) (lf 3227927) (lf 14227767375)) (node (lf 101716973658265) (lf 140202833862871) (lf 3195229) (lf 101716973658265))) (node (node (lf 46732801122323) (lf 1613893) (lf 132507192107217) (lf 10201382936)) (node (lf 6510092319) (lf 101553310987325458780586000) (lf 141304359002361) (lf 136351522422836)) (node (lf 106114751783085) (lf 14967087323) (lf 3375405) (lf 117661971955796)) (node (lf 12752216218) (lf 1153045214564909264) (lf 3424615) (lf 12752216218)))) (node (node (node (lf 4630814725) (lf 139100905906333) (lf 925769) (lf 3375485)) (node (lf 10256524826167014998022) (lf 4899528713) (lf 25233924214) (lf 138548935098396)) (node (lf 3288670217) (lf 12544200348022960848916) (lf 9482770506747171700960) (lf 116561118134336)) (node (lf 169328347856916) (lf 139103322218715) (lf 3350935) (lf 16912449638))) (node (node (lf 112711552966797) (lf 106115691405471) (lf 68726792478765) (lf 11543085063)) (node (lf 972878684850667656) (lf 1794255) (lf 8255135803) (lf 138549740404776)) (node (lf 103365905588364) (lf 118761685827734) (lf 3178765) (lf 16912449603)) (node (lf 12953526453) (lf 9298167940976811344028) (lf 3244369) (lf 12953526453))) (node (node (lf 11879456905) (lf 175926223028272) (lf 69826572574823) (lf 92369177608216)) (node (lf 253979) (lf 8707854109071898083468) (lf 14093884496544902529118) (lf 139649520484396)) (node (lf 1450033) (lf 136904298930377) (lf 3408153) (lf 15033172047)) (node (lf 136902151184553) (lf 140202699579551) (lf 3162463) (lf 136902151184553))) (node (node (lf 46730922074117) (lf 5704884293) (lf 1153054011731607728) (lf 139648178307096)) (node (lf 6510092317) (lf 132506252353741) (lf 141304358969585) (lf 12482797626)) (node (lf 132504104607919) (lf 1810525) (lf 3522861) (lf 136353669906516)) (node (lf 139101174472891) (lf 565285) (lf 3342703) (lf 139101174472891)))) (node (node (node (lf 581639) (lf 9298023808193998979228) (lf 598057) (lf 3473789)) (node (lf 14429708439) (lf 114912455614601) (lf 140754200232120) (lf 102265856147496)) (node (lf 12349415560) (lf 120960776315028) (lf 3187075) (lf 131954281152576)) (node (lf 103366442524820) (lf 139103053766813) (lf 3522881) (lf 139654083887216))) (node (node (lf 1302673) (lf 17114341567) (lf 8389501005) (lf 548871)) (node (lf 102815008792731) (lf 5436448781) (lf 208915598884956) (lf 105564659515436)) (node (lf 1062952877965025420) (lf 119311441764505) (lf 3211535) (lf 116561655005256)) (node (lf 12953526441) (lf 69825498701911) (lf 3490133) (lf 12953526441))) (node (node (lf 3422724115) (lf 869299194305118384) (lf 110620845065368920025317422) (lf 105563317338136)) (node (lf 4228112407) (lf 778319) (lf 14093884494345342271550) (lf 109963242962996)) (node (lf 62126769446959) (lf 9150593986187843240136) (lf 3195163) (lf 16107044943)) (node (lf 1531963) (lf 6510338141) (lf 3375457) (lf 1531963))) (node (node (lf 46732801122309) (lf 14228717765) (lf 974899) (lf 102265050841116)) (node (lf 6510092305) (lf 123709085524113) (lf 141304358904001) (lf 116560715481146)) (node (lf 106114751766673) (lf 68725718605853) (lf 3391797) (lf 14362132566)) (node (lf 103916399599773) (lf 13208400242012120989734) (lf 3359091) (lf 103916399599773)))) (node (node (node (lf 110512261177481) (lf 69823350956091) (lf 8120770601) (lf 3383707)) (node (lf 1677893641) (lf 972891882211803272) (lf 8523849851) (lf 11274936360)) (node (lf 58827831877675) (lf 12617996332616565440534) (lf 3260675) (lf 13422362691)) (node (lf 12617949332) (lf 139103322218701) (lf 3424585) (lf 12617949332))) (node (node (lf 1695903) (lf 12819325087) (lf 139104396091565) (lf 14362001415)) (node (lf 1286173) (lf 14027432133) (lf 141304224522429) (lf 13892943916)) (node (lf 4228259887) (lf 119311441666201) (lf 3326223) (lf 131954818023496)) (node (lf 16711622825) (lf 105784551419033653416149022) (lf 3424599) (lf 16711622825))) (node (node (lf 29138736029715) (lf 1153027620096901296) (lf 139654017433774) (lf 13892780056)) (node (lf 12819095703) (lf 1827023) (lf 140754603065534) (lf 117659824472116)) (node (lf 62126769446953) (lf 6241869907) (lf 3178785) (lf 16912449615)) (node (lf 12752224443) (lf 9445746397716005191888) (lf 3514795) (lf 12752224443))) (node (node (lf 117110136316053) (lf 98530627489893313900199942) (lf 1666398940255895602) (lf 10469629980)) (node (lf 3020234789) (lf 6107603027) (lf 141304224751809) (lf 131953878499386)) (node (lf 132504104607913) (lf 68725987057741) (lf 3522869) (lf 139652339056726)) (node (lf 106115557138589) (lf 843817) (lf 3375481) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a3cfc15d049d 0xac23d0c40d07f6 0xc223d1c3970756 0x1bc437b87a584d6) (w 0x1ea622d84de8f4f 0x4ca3d5c20304b5 0x182c2b847ad83ee 0x184c2bb47af8a6a)) (q (w 0x18023d9c6010f63 0x1ede30887b58c26 0x1ee617d818108dd 0x15e23ddc4a50969) (w 0xe6c26147bd8a52 0x146c2fe85a48f7f 0x16ca3e0c0030552 0x14b42cb47c38c26))) (q (q (w 0x1f160c2818c8b2f 0xc28dc51d0a35 0x146430685368a3b 0x178a3e3c003006a) (w 0x72424a45e38c3e 0x1f2e00d811a8f93 0x6723e6c1b50929 0xbec1f247cf80fe)) (q (w 0x1f4e1a684968fa3 0x184c30847d58382 0x63a3ecc5930faf 0x14ac2db47db830a) (w 0x1f763de86148a57 0x6723efc3410e71 0x40c0c647e180f6 0x41c0c647e3830a)))) (q (q (q (w 0x1f9e01580508fcb 0x14fa3f4c0fb0319 0x67a29fc0350a4e 0x2040cf47eb83e6) (w 0x1fbe2fb847e8fdb 0x12da3f8c3ff0e79 0x14ac2be47f3870a 0x17dc30f860e8feb)) (q (w 0x15fa2fbc47f096e 0xe4415847f78a5a 0x187c2c847f98742 0x1ff630285be8ff7) (w 0x200619087ff8c46 0x69a401c6050c05 0x201e10c88058116 0x6a2404c2190349))) (q (q (w 0x187c30e480b8116 0x203e05981da901b 0x18722f3c6050bcd 0x204626887fb8ff6) (w 0x1262409c6130bb1 0x205e0e58815869a 0x131a2eec5df0bb9 0xe7418b48198752)) (q (w 0x6a406f80989037 0x6d40ce481d834a 0x14dc30685a2903f 0x2072410c0350552) (w 0xcd424b4823866a 0x2ee06e80ba904b 0x209e267880d0bad 0x93a414c1b5092d))))) (q (q (q (q (w 0xcfc3bd48119022 0x13c43b7482b86aa 0x462416c7690ee6 0x18142f0482f82fe) (w 0x20c617a83e88bc3 0x20ce1aa834b0edd 0x127241ac4ff0939 0x71c373483789fa)) (q (w 0xbd414e483983a6 0x12761aa849c9077 0x66241ec7c30c01 0x18342b1483f83fa) (w 0x210e3d885929083 0x211635b817f0d91 0x21140b881750e2d 0x204e40985b2908b))) (q (q (w 0x155a2b4c6130ad1 0xbf418645578c1a 0x14a629485da908f 0xa7414d82bf04f1) (w 0xafe1aa84988537 0xafa2edc43f0989 0x8040cc4849838e 0x20f641e848e9097)) (q (w 0x15b2426c16b0081 0x213e30b856d8bea 0x186241ac3551069 0x8bc02048518bbe) (w 0x214e0b28114845f 0x126242ac1bd0351 0x213c25a48578692 0x129425b484f825a)))) (q (q (q (w 0x216e21c84b490b3 0x6f408b485d893e 0x21860e387ce90bf 0x20da431c43f0985) (w 0x13f4249483786a6 0x219e0df849890cb 0x72424c48698692 0x21b6105819890d7)) (q (w 0xb0e16282c30985 0x5d408d427984f2 0x5d421f847090df 0x21ce421819490e3) (w 0x124a43ac4830d51 0x1fd4186487789ce 0x21ee27f849490f3 0x8e611c823b0081))) (q (q (w 0x134c11dc80d0c1d 0x21fe10c81a290fb 0x220617a835107d1 0xac2441c3a9062d) (w 0x131a442c43d078a 0x22261d48887840e 0x672445c2eb07d1 0xd3c435488d8102)) (q (w 0x22460e48198911f 0xe8c449c20d098d 0x225e1d184c6912b 0x49c09684230245) (w 0x49e0e9849c8247 0x131a44cc23d0345 0x1ec0cd489b83f6 0x5960b28040913b)))))) (q (q (q (q (q (w 0x8ba44fc3b709a5 0x149c2d4422d845a 0x69a117c54b0552 0x1f44414527847e) (w 0x220e1e384e08a97 0x91402048a189d6 0x139c26342438486 0x228e05c81e4848b)) (q (w 0xf2427048a58562 0x22a621484c2914f 0x8f40ef48ab825a 0x7960f280b70082) (w 0x6c4456c20d0331 0x22c60d88198915f 0x212a2d1c5a30551 0x8fc0f041c38386))) (q (q (w 0x11ec25b40b7816e 0x22ce28085da9097 0x22d603d820d033d 0x18542dac6050b69) (w 0x116c0b6846e916f 0x22ee08186e69173 0x22f623b847b09a5 0x135245fc4ab03b1)) (q (w 0xc3226ac4d708e6 0x135e038818f08fa 0x1852460c2fd0641 0x1f7425a48c38c0a) (w 0x231e24f84b4918b 0x145e28b85a10551 0x1022d0c43d0561 0x1a220b7c18302de)))) (q (q (q (w 0x8408c48c987f6 0x5b60b680409197 0x233630e861f0ae9 0xca2467c50d07d1) (w 0x120424743c38786 0x1454305854091a3 0x162a28ac00300f2 0xd4114853b0bd6)) (q (w 0x162e11581e08a83 0x6522ddc61f0b75 0x11dc40848d380e2 0x1f64127481188f6) (w 0x63a46bc4b511ab 0x21f425a48d98f66 0x236e04a81a890fb 0x154a46ec1850fd1))) (q (q (w 0xbc09b45538bbe 0xaa429085a6826f 0x1e422d3c5cb0a43 0x236424748df8906) (w 0x2386038830c91b3 0x238e04a81bd034d 0x704472c353092d 0x23a61a0849691cf)) (q (w 0x211a475c26b0621 0xdf447548ed84d6 0x23c604a832e91df 0x1e222d2c5a50551) (w 0x13ec3e448f389fa 0x23de040819a91eb 0x1f4a47cc1d30fa5 0x14dc01a48fb83a2))))) (q (q (q (q (w 0x14b6296855491fb 0x12d22a8c6050aa1 0x1ebc01a45558862 0x5dc0b380408f5f) (w 0x2406284849491ff 0x142c481c33b092d 0x241e45b830a920b 0x11f418549098972)) (q (w 0x16cc486c1911217 0x8240cc490f8aee 0x244e23c830a9223 0x65a48ac37b0615) (w 0x8640d6491783fe 0x246e45b84b69233 0x1ed4247491d922a 0xe4c1b646118c22))) (q (q (w 0x247e0da81a68f6b 0x67a490c34f0925 0x16a4154419f83e2 0x16a61c084b68553) (w 0x16cc03a890b11b1 0x248e24786010c26 0x63c492c7f50615 0x24a619d832c924f)) (q (w 0xa7a294c5290b7d 0x32a14fc3550042 0x127c26945bf8056 0x60400f81189257) (w 0x24be12084e0925b 0x24c623b86111095 0x230e2bc88c3096d 0x24c446c818f08e6)))) (q (q (q (w 0x24d6300848e9267 0x24de23e847511b1 0x120449cc611096d 0x230c0c7493b893e) (w 0x11dc23a89269187 0x24fe2048780927b 0x120c3c049418d4e 0x251611b81a49287)) (q (w 0xab41d74947839a 0x11cc25b43af8766 0x18143008615091e 0x6342bb85790c26) (w 0x24c0d543b39262 0x15de17e83228357 0x15e625b84790611 0x181430986150b66))) (q (q (w 0x12ea301c6030c02 0x1c522dbc5b710a2 0x41c1d9485187f6 0xb6c23743b386de) (w 0x1edc42c493185c2 0x16ec2ff47b7891e 0x91c12480409293 0x21360be884c9297)) (q (w 0x253634e84090e79 0x253420f84070d51 0x253e1e38328929b 0x8ce11a82330081) (w 0x237a4a8c08b0641 0x106439e48df8902 0xb2415844198802 0x84417495388e2))))))) (q (q (q (q (q (q (w 0x25561fd8666905f 0xc2a4abc36f1275 0x59c12d495985fa 0x11b211cc2390082) (w 0xbe43f3495b8882 0x1c141db86f88fcf 0xabc1d6495d8df6 0xda40f0495f8556)) (q (w 0xb2e165813283c3 0xec229dc5eb0a75 0x12da4b0c2ab055e 0x1d43ed4963893e) (w 0x186c2cc857f1192 0xb6c1f3496590b2 0x13e4453496785be 0x230e03a88c2914f))) (q (q (w 0x157e29a860b0abd 0xa2e1ec828b0639 0x8e22afc55f0069 0x8c427c81eb114e) (w 0x8e612081de8463 0x4ba27cc02b0f59 0x7dc0f247ad8056 0x11d44928190914f)) (q (w 0x184c300848f08ee 0xb2409b490f921e 0x80c11581e1075a 0x7921d6c4b1060a) (w 0x80c4af83ad02ee 0x243a0f2c4b1060a 0x1eb411943ad80e2 0x12c4182895f0f5b)))) (q (q (q (w 0x6dc08949698406 0x25b6038893292d7 0x25b4334496f8cde 0x95c0dc896f09ee) (w 0x243a12dc36f04b6 0xdbc32a80710206 0x243c0dc8256921f 0x96c24087b70d2e)) (q (w 0x80c1b7896912d6 0x1e2a12dc85103ca 0x5e437f87b70906 0x21441b781e504b6) (w 0x25b420d864e83cb 0x1ede0db81b904b7 0x21441b78969034a 0x6ac12d490f83ca))) (q (q (w 0xdbc02082330f6e 0x5c4258830512be 0x794487817702ce 0x1c343fc416790a2) (w 0x1bd43d641e582ce 0x1d9212dc22b0406 0x8dc1b782331276 0x2cc02e80c30056)) (q (w 0x16042bf81db0fb6 0x183c30d861f0b32 0x96c0c284a510b2 0x30e10c820306de) (w 0x1fe43ac841b0d41 0x95c28681b704b7 0x30e10180c30f56 0x12da195c0950655))))) (q (q (q (q (w 0x5c412d47ab8c2a 0x59c0f280c302f2 0x59e0de81a48187 0x24ca0f2c907096d) (w 0x30c33c825b80ea 0xdbc49947ad86de 0x1fe61e384e48f6f 0x8ac4b2893b0e09)) (q (w 0x1aa2428c36f046e 0x96c34849078802 0xec416482ca921f 0x12c418281eb03c2) (w 0x96c33b41e190a2 0x1f740ca42cb92ca 0xdbc0f082ca8763 0x2146485818e83c3))) (q (q (w 0x1664309857f0b66 0x13822bfc6090c02 0x6ac02045b386ce 0x120449188c89217) (w 0x8c4487495f86de 0x7840bb836f12be 0x12c418283af12c2 0x78604b81a682ef)) (q (w 0x30c3d681770595 0x158c09040c386de 0xd429b81778c1a 0x24ac212814501aa) (w 0x187445f81db09a2 0x2164307861f0b02 0x10c24f8481030a 0x8ac11986cf0d6a)))) (q (q (q (w 0x1af43178219046e 0x5ac48542318d7e 0x1b1a0b5c1b902fa 0x1afc0b586930812) (w 0xdbc11881b904ba 0x194403887b682d7 0x255c367416b82d6 0x1004363423189ee)) (q (w 0x1adc0b582310d92 0x17fa061c3b30186 0x146c2ac416b901a 0xb2e05a82318006) (w 0x743f343af80ee 0x78e05c81e28767 0x5a60bd81690081 0xf7a28dc61f0fdd))) (q (q (w 0x14de1e382f50672 0x69212dc38504b5 0x146c2ba4559847a 0x220a30ec7db0ac7) (w 0xf1427047ad89ea 0x160630f85808f6f 0x12d22c3c5990b0d 0x184c31047e78c22)) (q (w 0x146400145838b06 0x1fbe03887da8a33 0x61c485c1010a39 0x230e1c288c2921f) (w 0xf8a29dc53b0069 0x244c25b4957878e 0x8dc27b825c92bf 0x13de17b8040846f)))))) (q (q (q (q (q (w 0xf4a22fc2e108bd 0xb7c1e843d385be 0x1176170845c87a3 0x2424b0c24109c9) (w 0xb4c17340918026 0x9fe00b827e85cf 0xf02140c0170501 0xb5c1df43c185ae)) (q (w 0x115e16c8456877f 0x23a174c2d305d1 0x54085408f8026 0x42e16c8458802b) (w 0x123a22cc1d11069 0x24c44a94835890a 0x149629280029263 0xa28fc51f0005))) (q (q (w 0x14e401a40038a46 0x14d629a80348a47 0x109a01ac53d0069 0x17e423f44278bd2) (w 0x11fe2fd847e8a73 0x17ca213c61f084d 0x177c2e0453d8bea 0x14e630985388b83)) (q (w 0x11fa2cfc6050b3d 0x16642b7447f8c0a 0x166630585ce8adf 0x14c229ac60b0a69) (w 0x18342e345318c1a 0x146630685188b8f 0x166a2d1c60d0b45 0x17f42a1459b8bfa)))) (q (q (q (w 0x151e2fe85468a87 0x147a2b0c5fd0ac1 0x174c001451f8bd6 0xd62e980348007) (w 0x1572299c58f0a65 0x163c2b9455d8b1e 0x14962c785248ae7 0xa0213fc26304fd)) (q (w 0xb5413f428184c6 0xa0616a828084ff 0xa0a142c2dd0509 0xb74143428385ba) (w 0x163e0c3851c850f 0x4422e7c24103cd 0x10400d85d382e6 0x6a40d28093047a))) (q (q (w 0x5960b981648bbf 0xefc024853f0ba9 0x93c25b80d306ba 0x20342cb87d71256) (w 0x127c2ff86090c02 0x55c21588208bd3 0xbec27a83e88bd7 0x13fc27e87128be7)) (q (w 0x17e60ac824e8beb 0x17e42fdc0f50d89 0x32605e80c88bfb 0x124a302c86d0dc1) (w 0x1c40c7460b867a 0x164c3d887e88c1b 0x13fc273871c8c27 0x254e180830a8c3f))))) (q (q (q (q (w 0xa024b2c43f0991 0x13424b4c5230b36 0x227a4b6c487089e 0x25b4333489f8912) (w 0x25b24b8c80d12df 0x12ac10f824f0ff6 0x133c3ff831c92e7 0x25de1ff866692eb)) (q (w 0x18124bcc1b50331 0x17f407a86e1036a 0x13443fd85fd89fa 0x121c22784ab043e) (w 0x181627386eb0dc6 0x1e043fdc4ab12d9 0x25f607a878092f7 0x1fec4bfc0f50f11))) (q (q (w 0x17f42c8880d12fa 0x6d440484e709fa 0x6d424c45fd8c0a 0x2606255889e8c0b) (w 0x1c222fec5fd12ed 0xdf418549838032 0xf44194498580d6 0x101438a43d1812e)) (q (w 0x1bf22fec5fd09fe 0x16ec2a64987880a 0x17f62fe89868a9b 0x1c5c4c3c0f50f05) (w 0x13f427d85fd1313 0x1a1a2fec97709fe 0x263607a898b81d2 0x2824c7c33b0925)))) (q (q (q (w 0x1b6c15849918116 0x12ac10f889e9327 0x265e0dd8494932b 0x1f344ccc3ff0dc5) (w 0x88c29145fd8bfa 0xf44197499b8442 0x13ec2088988865f 0xa21e8c4ff09fa)) (q (w 0x14c447080090576 0xbf407d812d1313 0x1ce439986bb11fa 0x44050499d8c72) (w 0x10fc345499f8026 0x105c39d49a1841e 0x263c20b899c9347 0x26224cec4291346))) (q (q (w 0x1dd447e812d05fa 0xcf4320874f0d8a 0x40c249899d069e 0x131c26184291342) (w 0x15b42c9824f0436 0x15f42bd87b10a56 0x1bc24c4c0710fb6 0x1bec249834f082e)) (q (w 0x38c07880e91312 0x131a4c4c3d101ea 0x267607484c31342 0x1f1a4d0c2fd1309) (w 0xd3c2fd49a5811a 0x267424984170d76 0x10441e8898902b2 0x1c4c4d087108bf7)))))))) (q (q (q (q (q (q (q (w 0x105c384834f067a 0x124c306857d0a56 0x8143768679030a 0xac24c4c4c7041e) (w 0x265c384499d8e1a 0x26a64cb86b6934f 0x1dda4d5c08b0359 0x23fa4d0c7811342)) (q (w 0x6ec12f8259046a 0x47c28b852e846b 0x23fe09681290052 0x43c05080e51349) (w 0x22a447f815101e6 0xc2c138826f06e2 0x3cc17e898511c2 0xd3c19e87130e22))) (q (q (w 0x1bb420b8493134e 0x1c431a87070e16 0x15b42be852b0aa6 0x265c07d88d30af6) (w 0xf442fd89891352 0x1da2087c9770bfa 0x13f4387815181ea 0x19840da849509fe)) (q (w 0x57c4b9876a84df 0x13ec38787730eda 0x13821e8c4ff09ce 0x1dcc3b484c3110a) (w 0x17e410c821f01ea 0x17ee3a488630d82 0x17ec08188430319 0x61433084110eda)))) (q (q (q (w 0x1c3a2fdc6f70dba 0x9bc1e885fb132e 0x1dea087c10f0dee 0xffc3c6426f8912) (w 0x17ee0d7819887a3 0x89c26945fd8402 0xbfc1b8830a90c7 0x43e08783d0910b)) (q (w 0x672454c1fd12f1 0x14244cb48ff80ba 0x262607a8786930b 0xd3c4c449a58a0e) (w 0x26963ca89a50926 0x1c6c4d284170e85 0x1e642088795130a 0x265a087c10f0cda))) (q (q (w 0x3d435349a589fe 0x269a4d6c4fd134f 0x23b435249af869e 0x124a4d8c6a70676) (w 0x3d432749af935e 0x1f6c2be852b1362 0x1c44d689af0d3a 0x26b424986a30c9e)) (q (w 0x26b632789a50d32 0x12524d7c3f90d51 0x26bc35589b189f6 0x1a5c4d68695036a) (w 0x26ce23f8622935b 0x1ab24dac6a10561 0x43e08786af135a 0x26b628c83010a35))))) (q (q (q (q (w 0x12ac112845109a1 0x1840378518936f 0x12ac1dc88629373 0x26ee132851a90c7) (w 0x26f616c82d7099d 0x134a4d6c9ad11f9 0xc2a4dfc0d101a6 0x6424e0c2ff06ba)) (q (w 0x1e5a4e1c1850206 0x1c5a276c4ed0a06 0x13b6276871d09d2 0x27160aa821b049d) (w 0x271e13282610619 0xe2a4e4c9c1077d 0xbf4423830b0572 0x14ec2e285d1077e))) (q (q (w 0xe2a2e2c9c10a6a 0xc324e5c5210b96 0x19ca4e6c30b0572 0x1e0a4e7c20b041a) (w 0x1e224e8c4eb09d2 0x274e4e887970a02 0x17e24eac14109a1 0x27344e549d7843e)) (q (w 0x27664e0830b1397 0x276e0c483010a71 0x266a4eec7fb0ccd 0x40c0ca49df8a3a) (w 0x61c08089de93c3 0x27962c785a493c7 0x23024f3c2f507c9 0x10f438b49e9890a)))) (q (q (q (w 0x57c12749eb933a 0xac24f7c21f13db 0x3f401449f18ec2 0xb3a07ec1290256) (w 0x109409042cf805e 0x27ce4e682a88243 0x27d623c84ad095e 0x245a4fbc0f10a45)) (q (w 0x16ec19141af835e 0x245e20a810e8647 0x1aa24fcc33907c5 0x43e087891707f6) (w 0x1af431786b91041 0x267c4e388208d7b 0x994130830893f7 0xb4c16b83d893fb))) (q (q (w 0xe0c21984b293ff 0x169e2d383889403 0x280e34382090d89 0x281634582090d91) (w 0x281e32087271041 0x12d2504c2ff0611 0x8841274a0b885a 0xf1c4fc4a0d82aa)) (q (w 0x33e06781da93f3 0x33a507c4a50fe5 0x5ac26940cf843a 0x284e252885a9423) (w 0x281a50ac3b51255 0xdec49c4a078e9e 0x18542da83089273 0xc601880ca942f)))))) (q (q (q (q (q (w 0x96250cc3851275 0x125250dc1bb0466 0x2741904a1d89e6 0xbf424483b7122a) (w 0x28861048978943f 0x24163c089050eed 0xc2c50f80710dd5 0x183c30a85bb0b6a)) (q (w 0x287e17e837b0966 0x255a413c82707b1 0x12da4abc4f10676 0x288e17f8375142e) (w 0x108c05a855d0551 0xfa2211c1d903b6 0x157628382f5069e 0x28963f787dd10b1))) (q (q (w 0xc4444282691041 0x12d43ee818c84d3 0x133a188c4310206 0x12ea442c489076e) (w 0x1340644a278862 0x67e03f819e809b 0xbce0bd82f312b5 0x63a4adc1b30351)) (q (w 0xf141f14a2980d2 0xf2427b4a2b871a 0xfa227bc3e307d2 0xc4a516c39905de) (w 0x6ec24b4a2f84ea 0x28ce08087c69463 0x135e3d887c309ad 0x253a51ac1f10331)))) (q (q (q (w 0x141c249494f8676 0x5b60c0816c946f 0x240a51cc00f11c1 0xcd41944a3b89e2) (w 0x28fe51086b6947b 0x1852520c7d90969 0xb0c13a4a4388fe 0xb0e273849684eb)) (q (w 0x137a472c1cb11c9 0x13c0124a4589ce 0x126408981170692 0x29260d8881c948f) (w 0x125a525c4fd131d 0xc143d34a4d868a 0x6fc34b47a785fa 0x29463d8860c949f))) (q (q (w 0x1bc20a6c14d08b9 0x1bf4432834f07fa 0x294e1a2849290cb 0x16f252ac3451461) (w 0x296618e8a578f86 0x97a52dc2fd0616 0x73c50d8a5d82fa 0x297e27f8a309437)) (q (w 0x1252530c1c10939 0x11e444f4a63837e 0xffc34b4a658642 0x50c2a04a678dfa) (w 0x12540df8a6694d3 0x29ae254882094cf 0x29aa536c2fd0639 0x204c1844a6b894e))))) (q (q (q (q (w 0x13ec20786fe9027 0x3d432a4a6f94ce 0x1bec53786f106aa 0x126443289a50dda) (w 0x14d4297802890cb 0xa1c19e828494df 0x22c40084d494e3 0x20060d281a90432)) (q (w 0x299c27d84110dfd 0xc4a432c865149e 0x7f42fd427584ea 0x293e27984968bf7) (w 0x652539c1cb057d 0x13640d24a758f62 0x14a6294831c89b3 0xc2253bc1c10931))) (q (q (w 0x16d453cc5dd0516 0x183c30a86190b76 0x257424f8489096e 0xbf437d837b0e0a) (w 0x16d43d34a7b8df2 0x14e029808e8f4f 0x289a3d3c37b0f4d 0x13bc37f87a70c2a)) (q (w 0x1be41aa86f114f6 0xd3437b837b0682 0x219438186fb14ee 0x21961a984988f4f) (w 0x231a3d3c1c10f4e 0x8ee4b684310476 0x1262513c3f90df9 0xcd424c4a7b867a)))) (q (q (q (w 0x29fe07a86fa94fb 0x1bb43d386550a0e 0x1e9e51386ff0a12 0x2072513c05d103d) (w 0x1c448a4a81837e 0xdec48e4a8385fa 0x63a542c2fd123b 0x2082543c195121e)) (q (w 0x12d2544c451089a 0x17ac4108a8b8942 0x10ac5454a8d82ae 0x88411188209517) (w 0x2a460da81a4951f 0x169243cc8790329 0x11e44924a93885a 0x1c442584b70c1a))) (q (q (w 0x1fdc2da8850924b 0x1c4492861b0c2a 0x2a561a48492924b 0x14642c7805f031d) (w 0x163a54bc8fd0a46 0x2a660ca818d00da 0xf623d3c7a714cd 0xdcc2d245298a52)) (q (w 0x299e25b84b5057a 0x239254dc4a3096d 0x13bc3e44a9d89e2 0x2a862778494953f) (w 0x208240dc0811035 0x141c4c74aa386ea 0xf9c1b38930954b 0xa74011804f0aba))))))) (q (q (q (q (q (q (w 0x8e1a7850705ea 0xc92527c1c5149d 0x142c24d4aa784fa 0x10cc2f54aa9839e) (w 0x10bc25a45eb82c2 0xcd418b4aab8942 0x2abe20486fc955b 0x1e9c38083fb0df9)) (q (w 0x2ace17a846e9563 0x132a09bc175026d 0x63a55ac3ab087a 0x163c28c8ab780c6) (w 0xcdc4784ab98212 0x6f404980ae9577 0x63c23b848e957b 0x164c2ca87b11006))) (q (q (w 0x2b061be8922957f 0x12d2561c36f0991 0x41c21c818d08f6 0xddc1c38a92958b) (w 0x11ec425851d096a 0x6540c6806300e6 0xdde1bb8a9a870f 0x2a4e1c080691265)) (q (w 0xf6254dc0a50351 0x12845054ac785ca 0x2b2610487ec9417 0x20c2565c9130965) (w 0x1d742d04acd8686 0x204e40983d88b43 0x16a2340c6810561 0x1a433045a9893e)))) (q (q (q (w 0x13c08b4acf80ea 0xe144ac404f8226 0x14ac30a895e95a3 0x25b2569c57d0f7a) (w 0x21fc2694ad59012 0x36e06d809895af 0x9340ec813b0f8d 0x98418747c781ee)) (q (w 0xb7c26e430f84ca 0x8240cb4ad985c2 0x1c4c284878295b7 0x13cc284879695bb) (w 0x25461da895095bf 0x2302570c4e70929 0x17d43c34ae38b76 0x15ce2b982a895cb))) (q (q (w 0x1c52569cad30325 0x1c5a573c78b0a12 0x1c5a574c5070a16 0x2bae56f871d09de) (w 0x2bb638b84fb0e35 0x2bb428484ff0f29 0xedc227880095db 0x1e5a400c2fd0916)) (q (w 0x2922577c79509ce 0x13ec3c14af194f6 0x9040d24af38f0e 0x1ac1c281e495eb) (w 0x2be60f9819a95ef 0x2aa257dca210d81 0x12943d34aa9869e 0x2bfe077864c95fb))))) (q (q (q (q (w 0x121c110845509a1 0x2c0e27d8a629603 0x231a582c22b0349 0x13c424d4b07886a) (w 0x69a585c34f1613 0xcd45244b0d81b6 0x2c4612381a4961f 0x12d206dc0db0b9d)) (q (w 0x208c24c4afd95fa 0x1f0c3eb85789627 0x5360a684dc8af3 0x292258ac39106d9) (w 0x91c22e4b178636 0xe140358908848f 0x7cc57e4b1985fa 0x2c6e22f846e95fb))) (q (q (w 0x298a58ec49f099d 0x37c0d24b1f8a12 0x9408b40df8352 0x227c23c831c804b) (w 0x5d40894b21876e 0x2c9624386669647 0x13c0124b278cde 0x2ca60fa8198804b)) (q (w 0xcbc1568367145d 0xcbe19a8285147a 0xd9e27f82071435 0x8ac0f78b0d0b15) (w 0x96452e82328b17 0x9740f7850e9437 0xbec1f3450f84ae 0x2c3607a871c945f)))) (q (q (q (w 0x1e74595c37b1249 0x2c3658681bf10f6 0x126a596c7650561 0x187c2634b2f8a0e) (w 0x176e27d85da9663 0x93c10d80f70a45 0x1c063d387009667 0xac259ac75d0561)) (q (w 0x2ba456e4b378dea 0x2486283892095bb 0x288a514c1851451 0x110409b4a238946) (w 0x177e0de85de826f 0x286a48bc10d122d 0x6dc5824a1b836e 0x25d624489749673))) (q (q (w 0x2a2227bc96709ed 0x1224590496785b2 0x276616b89d89513 0x9a22e2c2d70b89) (w 0x5845464269861e 0x16ac22782e8861f 0x166c14082b50a6a 0x4c1ec804b0a46)) (q (w 0x52446080d705b2 0x18642ee828b113e 0xc7430a85b50612 0x16ec17e8489076e) (w 0x12dc307880d110a 0x2512025c37b093e 0x13d45174281836e 0xad64e389d88517)))))) (q (q (q (q (q (w 0x2cba174c0b906d9 0x249a1b6c35303a6 0x113e1be807505fa 0xad22cdc44113e1) (w 0x157c07c42b5889a 0x157e2858a5481f3 0x2424ecc07b15f1 0x133a517c53b0a92)) (q (w 0x163a52ac4d30292 0xdec5124a8d820a 0x2c860308952944b 0x228a59dc0710615) (w 0x1cc2c748a383ee 0x1f5c425818e80e7 0x100c3554b3d8f62 0x1e1427a8792967f))) (q (q (w 0x13c43374b418f36 0x13c43894b438cca 0x11cc25a4b458e3a 0x1b2c27886ce968f) (w 0x131416484c69693 0x1aaa5a6c4e71697 0x10443c549af935e 0x26be4d78b4f87fe)) (q (w 0x2d46372896d0dc5 0x2cfe34e8b3f0d51 0xac25a9c4430561 0x227a5aac8a3005e) (w 0x3d43374b57893e 0x2d6e1ce83e096b3 0x2d763c984310f31 0x2d7e35581030dc9)))) (q (q (q (w 0x2dc097c165025d 0x2d5409a41658d5e 0x2d4c2cd4b6183ee 0x19c28c4135826a) (w 0x70446d459b93fa 0x2d9610c81de96c7 0x5945b3c4110f29 0x228c5aa8b6116a6)) (q (w 0x6ec582416583ee 0x7dc09a8164960b 0x1b7a09acb551146 0x16d448641658912) (w 0x12cc30d86150fee 0x1342486c07106f6 0x40c3714b618c42 0x228e45182b096d3))) (q (q (w 0x2dae0ca80770b1d 0x2d5405b812f135d 0x1104099412f83ee 0x1e0a5b6c1690267) (w 0x1db437286691656 0x2dc5b6812e96df 0x4be0fb8b551146 0x93c451c7d910b9)) (q (w 0xd3c19d828296ab 0x297411682588507 0x7cc4484a5d83da 0x2dc61fc878e96db) (w 0x13125b9c1bf0349 0x1e442738b4d088e 0x2dc40fd846107f2 0x1d9427384dc96eb))))) (q (q (q (q (w 0x2dd25bbc2e105be 0x2dd65b88b77025e 0x1cf2452c1fb1149 0xff436b4b77881e) (w 0x2dee1fc8b7696f3 0x2dec14f80870195 0x12441a68a46853f 0xb14160829f0626)) (q (w 0x2d2c1d584cb059a 0xa7e45281fb16da 0x92162c4fd112d 0x960df8b6314f6) (w 0x200439a88570e91 0x6fc012874d0806 0x1d540fd82c50ea2 0xe5c1744025853e))) (q (q (w 0x2dc40128b74853f 0xb161fc8714804b 0x44a166c1c50331 0xfec3ae48a5837e) (w 0x2db25b8ca6316db 0x2b625b6cb7109f6 0x2db43aa4ad989d2 0x112615584490eb2)) (q (w 0x1a825b6c15b1041 0x6c451a44498892 0x2cdc4b0876496e3 0xaac17084a5093e) (w 0x1d525bac2af05be 0x5d44524b7b87f6 0x1a842248b7b0eba 0xffc3aa44498eb2)))) (q (q (q (w 0x123a224c449114b 0x1f5c25a4b7b9006 0x120456c876496fb 0x2dfe241875495b3) (w 0x6ba5c0c22b04b1 0xe0449d41af8102 0x7ae0f581309707 0x1faa301c26b0c05)) (q (w 0xcc419447eb8102 0x2e1e16e82df170b 0x18043fb87d71589 0x3dc4cd4b898c12) (w 0xe8c0fd84c89717 0x2dee5bd8594971b 0x2e4610f8b8f849e 0x7ec5c9c0ef0d01))) (q (q (w 0xabc1558b91166e 0x1d443b2870d029e 0x2e565b2824e966f 0x23443048597029e) (w 0x14042358ad9166e 0x13a43b285030e1a 0xb8416d844908d2 0x1bd259bc75d0eb2)) (q (w 0x1c340a78b371722 0x140c56c84e90eca 0xb6c170846b08d2 0x2b663ae84490eb2) (w 0x1d2259bc1b30331 0xe041bd868100fa 0xabc155805d1266 0x2e463ae87510ec2))))))))) (q (q (q (q (q (q (q (q (w 0xc601d82ab0061 0x14444b080bd018d 0xe04340803102f2 0x18043eb84b706de) (w 0xb7c15582e1091e 0x2dd43a882af007e 0x2dfc5c8875d0ec2 0x2cdc36d40318eba)) (q (w 0x8245c940318062 0x85201dc2af0556 0x1c340d9803b0fc2 0x164190403b84aa) (w 0x151c48583d700a6 0x2ccc0c684b70e9a 0x165c3fb87d71576 0x18043a480e70b76))) (q (q (w 0x236435085ff0c12 0x6140ba848f1272 0x1bd401d86db0426 0x954386851112c2) (w 0xb845ba8b7f0062 0x18ec16e82d105be 0x1d840a7875d0e42 0x11a423587510136)) (q (w 0xb8416d84490eb2 0xdbc1f0403195b2 0xee16d82df1276 0x1d5201fc7610eca) (w 0xfc1a88735080e 0x11a43ae803109ea 0xb8416d84490eb2 0x26e447e403195b2)))) (q (q (q (w 0xc7413e8456807f 0xd743a68735099e 0x2e1c1a182a706be 0x5e61ea87490712) (w 0x168a12ac90f11a5 0x17bc0bc8375085a 0x26fc29f88fd0b9a 0x231c07882bd01d2)) (q (w 0x1f5c01d893b141a 0x18042dd880d0b2e 0xb4424785ff0c12 0xc432f87210c76) (w 0x1434386875d16fe 0x11a427a8765093e 0x5d43508ad90ec2 0x1d6416d82e108d6))) (q (q (w 0x17bc0bc42ab8892 0x208429f83750b9a 0x231c55582210876 0x20342cb87d7049e) (w 0x3a407880e30b76 0x24ec2ff86090c02 0xaac35f848f0076 0x13d43868765093e)) (q (w 0x18ec168850d16fe 0x11ac0a7875d0e42 0xb6c224875908d2 0x197c56c876105c2) (w 0x1054350403b8062 0x1d4407a870d02fe 0x1d64235875d0076 0x197c17082db0892))))) (q (q (q (q (w 0x229435040318062 0x5e604583248077 0x1d843b2880916a9 0x5d427d84ef0d7e) (w 0xec2358469029e 0x11243ac82db05c2 0x1424234403b8062 0xb6c224803b0e1a)) (q (w 0xee3ac803105c2 0xaae01d81bb0061 0x1d6416d82e108d1 0x3d43a842af8892) (w 0xc43ac82af0a0e 0x197a155c2ab0e1a 0xc401d82ab0382 0x2044309824e8063))) (q (q (w 0xc2445b84b28077 0x207a155c26b0862 0xd0419542af8102 0xc41fc875485a3) (w 0xb6e0fd81de8063 0x242c2c78067031d 0x1ce039819485bb 0x77a16fc3b71181)) (q (w 0x12ea170c22b03de 0x55c54b432b8866 0x10b61b085ea8713 0x2b52224c27d0639) (w 0xbf41554469901a 0x14460d8886c88d7 0x240a2f5c1cf10f5 0x9ac470461389fa)))) (q (q (q (w 0x1a341d487988c77 0x7540d3465f8ede 0x1ddc556876a8d43 0x11cc23b83108d7f) (w 0x1dac1d486888db7 0x121c240878c8deb 0x1e0452587768e1b 0x1c34243848901ea)) (q (w 0x1e2a390c4870f1e 0x1e0439e89210db6 0x105c39080f5090e 0x1c8624384810f1a) (w 0x1cd61cf838f1669 0x105c39c4749898e 0x1cf419e849a8e9b 0x2b9c3bb81bb082e))) (q (q (w 0x1c343908489090e 0x1d463fa860c8e1b 0x1c84243870d0e29 0x1c8624387148e1b) (w 0x1c323aac33d14bd 0x121c3c6470d8822 0x121c43386a88eb3 0x14ac31d475d8e1a)) (q (w 0x1d9607a87148ec3 0x1c3435481bf10f6 0x12243bb833b0f02 0x2472386c4870eba) (w 0x1e3a3f0c47508e6 0x1e0403887e10e1a 0x1ddc19a833b0ed6 0x1c363ae8489090e)))))) (q (q (q (q (q (w 0x24723aec7f50c75 0x1c343c647e180e2 0x2cb2386c481090e 0xe3c34047f5872e) (w 0x11cc1bd82aa90db 0x10443cb42ab88ea 0x1c3427e897e914b 0x292c5ac8788916f)) (q (w 0x26c3c8848b0efe 0x4ba487c70d0e3a 0xc4020412f8062 0x8b6018822c8083) (w 0x5ba453c031114d 0xc40b4416f8062 0x90e018824282d3 0x8ca4a5c0311295))) (q (q (w 0xc415842338062 0x177e01885de8563 0x8d20b6c03102d9 0xc450d42358062) (w 0xd9e018836692c3 0x2d4a09ac0310269 0xc442649bf8062 0x286e0188a5c909b)) (q (w 0x1c72018c0310f45 0x27ea3d1c70d12fe 0x1b6c3cb4a5d9516 0x1c343ce87a30a0e) (w 0x1e8e386890f0d62 0x25fa487c0e90d21 0x263c3bf4aad8e1a 0x1c7455687910916)))) (q (q (q (w 0x6fc0dd87a30e1a 0x1dfc24587908f47 0x2aee5058820955b 0x3d43c386db0f05) (w 0x1e8c27884ef09ce 0x2b66097870095ab 0x1e8c2788ad5134d 0x2bac188871a95ab)) (q (w 0x11cc23b8ad50d32 0x1e8c27984e70e1a 0x1c6c3f0870e8f47 0x1c3423a8473168a) (w 0x1e0c36d86a68fc3 0x2b9e07a878715ab 0x1a4a3d1c1bf0f45 0x20625a9c1070206))) (q (q (w 0x122c3c74b75841e 0xe961d282b096ff 0x1b1a5c3c7a30925 0x1aa25c8c6c30916) (w 0x1df25c9c69d07fa 0x122c3c04b7f96fe 0x122c3ba4b978eea 0x1aa424586a49733)) (q (w 0x1e2c24587789737 0x1fc620b87f0973b 0x1b6c5cd4b9f9726 0x1cf424587389743) (w 0x2e1c1a48b9e9747 0x6ec3844ba5837e 0x2ea60dd8712974f 0x2eae388848b0e29))))) (q (q (q (q (w 0x5344414bad8376 0xffc3c5414d878e 0x2ec620b8ba2975f 0x2ece19e834f172d) (w 0x2ed63b5848b0ecd 0x268a5dbc3ff0ed5 0x2ec25d9c0f51766 0x2e1c5d9833b069e)) (q (w 0x182c20b8ba6970f 0x2e1e3d18b87175a 0x182c2be87610d39 0x2e1c3518b9b0c1a) (w 0x2e943d1847508ee 0x139c3b84761837e 0x3d438747a38ee6 0x1c3442b8773143a))) (q (q (w 0x22dc30f4b878ec2 0x1c6a30fc70d0f3a 0x22de27384f301ea 0x2e1c038891d0c3e) (w 0x1e1a48ec47508e6 0x1e725c3c4e709e2 0x2292479cb8711e6 0x229635887890a0e)) (q (w 0x13bc2788ae71689 0x23cc25888a509e6 0x2ab2452c70d123a 0x1074577491d94fa) (w 0x139c27786af0e86 0x187e452870d0c3e 0x229638687611239 0x1dca48ec3110f2d)))) (q (q (q (w 0x187c38688a51656 0x2bac188869895cf 0x1c34239847701ea 0x2b9e57384f30c3e) (w 0x1ac43c485071239 0x187c386847308ee 0x13c456a491d95ce 0x187c573891d09de)) (q (w 0x142c27987888c3f 0xf541978aac923b 0x28f256ac85711e6 0x215c14284d989b2) (w 0x1e3c245877d147b 0x1c343b08ad509ce 0x1d141fe879095ab 0x1c3458688f295cf))) (q (q (w 0x2b543d1861f116e 0x1e5a30fc70d11e6 0x1ef428386150aaa 0x1dcc595860d0f12) (w 0x1c342398477114a 0x103c5d147a38c3e 0x22963b0885714fa 0x22de39d84030f01)) (q (w 0x1d8455088a5130d 0x1daa452c7a309e2 0x2dbc5958ad587f2 0x187c278818b114a) (w 0x26c3d187611542 0x1ef430a855495df 0x2bbc416860d161b 0x11cc23b88a516de))))))) (q (q (q (q (q (q (w 0x187c246870d0316 0x13c43b08aa10136 0x13645d548a58f46 0x13662798857050a) (w 0x1f82577c42909f1 0x1e8c27988a509b2 0x136630f84b10ec2 0x125230fc91d1689)) (q (w 0x1a4226cc76109b2 0x1ac23b0c7890746 0x11cc2aa47a3882e 0x1e8e3d187448fc3) (w 0x22965bf8ba11739 0xf3c48ec45b0081 0xf3e4a584e109be 0x126a5a2c1bf165d))) (q (q (w 0x237c3cd4b8789de 0x2e9638684d91743 0x1e325d3c1e31669 0x1dda5d6c77b0916) (w 0xf425d8c483090a 0x1ab25d9c41509b2 0x21d626c8bb310ea 0xf7a5d9c4110f25)) (q (w 0xf1c5c247358e6a 0x122c5dcc77b170b 0x2eee3b7878d050a 0x2ef61cc838d1669) (w 0x2efe27584f50f29 0xf1c198839b07c5 0x105c3a04bc189d6 0xf9e19c83e69787)))) (q (q (q (w 0xe661cc83431115 0x1e325e2c8830ef5 0xff43a04bc787f2 0x2f2e5ae84b49793) (w 0x1e4a5e6c7bd0c2a 0x1e125e7c4d907f2 0x136438c8bd181ea 0x2f5612081ac97a7)) (q (w 0x131a5ebc0b90561 0x104c39e4bd989d2 0x2f76206878297b7 0x1c545e9848312f9) (w 0x2eb25e9cbd30906 0xa0443a4bad9762 0x2cd2140cbd3174a 0xf925d2c3970756))) (q (q (w 0xb0610784470582 0x252a223c4eb09b9 0x2cd226ec4e30f72 0xbdc39a44e38f6e) (w 0x14ac31d87410672 0x1dbc4a5860d0afa 0x11dc2758bc11106 0x2e845d683c708ea)) (q (w 0xbde26c82810e1a 0x2f3c27a816d1565 0xcc45dd832d012e 0x2eb41e38875060a) (w 0x1e34140870d1742 0x2d0426e473589b2 0x1ef430a87e10f26 0x11dc39a876f0c1a))))) (q (q (q (q (w 0x2eb41e383d510ea 0x1e64140870d1742 0x10226ec4d905ee 0x2f3c04b845b0516) (w 0x2eb41e38331065a 0x1e34140870d1742 0x1b2a145c4dd09b2 0x10a421c847102ea)) (q (w 0xbd41ef836f0972 0x1d043c98b410672 0x14ac30a863b0fc2 0x1dbc306857d0f7a) (w 0x11dc17b87990516 0xf5443a847508e6 0x13645d08bad078e 0x1e84145c2810e1a))) (q (q (w 0xf7c1c6893085ef 0xbdc27a82f502da 0xca41968285012e 0x2eb41e388750662) (w 0xa0438684d91742 0xbde27589f8812f 0xbdc3c783eb168d 0x185431d88e10e7a)) (q (w 0x15f43de836f0a56 0x1dac038860d127a 0x2e841458483012e 0x1c3423a8477175a) (w 0x2c9a04bc28109b2 0x1dda140c0970382 0xa2e55684870912 0x126217bc5bf114d)))) (q (q (q (w 0x25c593828b0682 0x275c36542818502 0xca60fd820f0e02 0x1e6a196c919049d) (w 0x219a140c2810eb2 0xd4c43343df8682 0x137623a87a489b3 0x193c33686db0cd1)) (q (w 0x7402045bf812e 0x1c3607387c68db7 0x199a00ec01d0161 0x2b8239ac6630916) (w 0x25c39a87c78382 0x1ef41bd87aa8fc3 0x40c3ea818d176a 0x1f845bf88a509de))) (q (q (w 0x11dc5cd8b970e6a 0x193a3d5c09708e6 0x1eac5b1809712ee 0x239c39a47ab8502) (w 0xa043d584f1012e 0x292c55285be8fc3 0x13c40e089028b7f 0xa043d587e10b7e)) (q (w 0x1eae010829a8b7f 0x20545da82ab1746 0x6fc5ce8b97050e 0x2dfc27780970e6a) (w 0x252c0b347e189ce 0x2e8c1558bb490eb 0x2dfc3f08355069a 0x1cd427784e7173a)))))) (q (q (q (q (q (w 0x13723f0cb97012e 0x2296239837b1236 0x2dfa48dc3970561 0x2ed45d188a515c2) (w 0x2e5c3f088f9024e 0x1f8604b8735037e 0x1cd43f083531611 0x78239ac1bf012e)) (q (w 0x196a0f0c0411296 0x29f433082ab14f6 0x2d0c3348097037e 0x1cd426680970cda) (w 0x1cd41ef84e709de 0x1994452865a8557 0x126c336833b067a 0x209404b866115c2))) (q (q (w 0x13141cb89be87bf 0xf7a3f0c20f098e 0x23a439a81bf0556 0x16fc0df87350556) (w 0x7dc17b42818502 0xbde0bd83b28557 0xa041d9c3d10d59 0x6f446d8bac87a3)) (q (w 0x25c140866b07a2 0x13bc27887828503 0xf7e0e988e887a3 0x16fe3c484890ee9) (w 0x1cd63cb84890ef1 0x2082452c1d1092d 0x154386493181ee 0x24f608386c480ab)))) (q (q (q (w 0x120c4dfc4150d51 0x6f446d49f98502 0x25c33389f91497 0xa04241848d175a) (w 0x25c0b286ea812f 0x9be137879a82cb 0xa063b984890ecd 0x12263e2884313ad)) (q (w 0x23f44cd83b91255 0x15c03b85190a3a 0x183c406818d032a 0xdec25b861b0fee) (w 0x3ec24449f9893e 0x7ec36587010913 0x792552c799041e 0x1d424f88c308fa))) (q (q (w 0x15c03b89de9187 0x16443f48195049e 0x15e07d81590aea 0x132c1e982e90b41) (w 0xea440c8513016e 0x1dbc0258aa485d3 0x22c57149df8dce 0x86407b81a700ae)) (q (w 0x2a960ac83b7049e 0x1f6c03380770e19 0x165c3fb8587049e 0x1f6a556c9950c4e) (w 0x14ec460854900a6 0x3dc3ab86450eda 0x170450689ef019e 0x18942cb87f70b0e))))) (q (q (q (q (w 0x12ac1db89950c4e 0x170453c48c1830a 0xbf431086250f86 0x29e642187c493df) (w 0x2ace352804b0d45 0x19f2571c0ef0ce1 0x9ac43c4b0981de 0x12c3a148798206)) (q (w 0x2dfe3a686a49687 0x24e25cbc4170e89 0x1c341274939893e 0x4042cd88fc8e1b) (w 0x1bc25cdc0f707ae 0x2374382441f883e 0x5641964ba18d9e 0x2e560ac8b949747))) (q (q (w 0x2ec624786090b2e 0x10f44da80b90f69 0x20641e984cb0a26 0xf4e35183370752) (w 0x76c127810100a9 0x12ac10f87c50fb6 0x1c8c31e86f7030a 0x265435a463d8e8e)) (q (w 0x237420f47b58d86 0x2e8431e83370f6a 0x18f631e86a2883f 0x20663be89950e05) (w 0x2e8634289950ced 0x1a3a039c0730319 0x2eee5608bb59272 0x1bac3748b830ce9)))) (q (q (q (w 0x5c2bb863e9783 0x2a243924bcf8026 0x2f4e40685bb04c6 0x148c07d8b6b0fd1) (w 0x25a25b5c74b0d86 0x1c945b5496985aa 0x2f7e1db8a6c96d7 0x14c047805b11b1)) (q (w 0xdfc210893080b7 0x18c46c408f86e6 0x242c0394063830e 0x384076852297c3) (w 0x634080851497c7 0x1fdc23e830311b2 0x1aba181c48f0c12 0xb7c3b845159566))) (q (q (w 0xe5c06342df8efa 0x2f9e19f894c97cb 0x264a5d8cbb10d81 0x17e43614be9887a) (w 0x115407b853a97d7 0x151c5c580e709aa 0x2034073805b0a92 0x2ec25f6c8d10bfe)) (q (w 0x15240294bb183f6 0x14e535853b139a 0x27a407380f7141a 0x2a241db82fd05aa) (w 0x20345e98beb113e 0x165c3e185bb179e 0x2ec42ff86090c02 0x25241904bb1891e)))))))) (q (q (q (q (q (q (q (w 0xedc17e8bed11a2 0x1a7c31686a30d4a 0x8645d886a90d2a 0x2f9c04d812f035a) (w 0x1bdc5f689e897d7 0x1bcc4ae86f90c66 0x16ec4eb86d10dfa 0x123c30485970bfe)) (q (w 0x134c5808b9a97df 0x12ac3e288630fb6 0x1d2c3b387770df2 0x17fc40686df0c7e) (w 0x18043e186090fee 0x3dc0294b9b891e 0x11544f4805381ce 0x1bcc31986f708f2))) (q (q (w 0x265444f84d50dfa 0x16ec5e98b9b076e 0x18043e185ff101a 0x26c48c8b9b891e) (w 0x26540b588d09233 0x24640b5c6970d4a 0x31a48ccbe717d6 0x144c55a81fb17ae)) (q (w 0xea403e81fb098e 0x107c4eb86d097a7 0xc142468bd30f6a 0x17fc40685810696) (w 0x107e30487f70b2e 0x24645ebc34b1299 0x1a1456087669233 0x2fb43444beb8dbe)))) (q (q (q (w 0x10243714bf19582 0x2f7c4f482d517e2 0x123c2ff85bb179e 0x1a0a5f8cbeb076e) (w 0x14a5f8cbf101de 0x203444f84d508aa 0xedc30087c30bfe 0x14e16a826305fa)) (q (w 0x2fce00980170649 0x2fd6344827d0cf9 0x2fde13e83030639 0x2fc604d8bd717e1) (w 0x2464571891917ce 0x2e6c10f8aae9233 0x1e42557c09b17ae 0x2fee3588bf98812))) (q (q (w 0x2e8c35349199232 0x87c024824e9747 0x6144e280cf01f2 0x2e8c3624bfd8956) (w 0x2fc5fe86fb025e 0x1a9c320874f0136 0x18242cb85ff0b02 0x2e8e3c486e111a2)) (q (w 0x2f845ffca0d17c5 0x1fdc5d1868700c6 0x1a9c46886090b2e 0x1e243a787270c82) (w 0x2ec2031c9190dc2 0x1ed248cc1fb16ca 0x26c20f891917de 0x107e46885ff101a))))) (q (q (q (q (w 0x1be44ae89e90ded 0x26c0978b9b043e 0x2aba37bc5ff0b76 0x18c04a848d17a6) (w 0x254045841f0dee 0x27a220fc8d100c6 0x23441e985ff0b76 0x1a940b583b703f6)) (q (w 0x254045848d083e 0x5ae5fd80630126 0x2b8c031809517e2 0x1b12031cbfb02d6) (w 0x18c4a0416b825e 0x12ac0c2851a80c7 0x1a64204871487a7 0x1b02031c063083f))) (q (q (w 0x4bc36646f7825e 0xb7c1db8bec8f6b 0x24e43c7877d0ebe 0x16ec5e783050136) (w 0x24665fc848f0bfe 0x114c2d1854500b5 0x22141bf83730642 0x258c1db830301ce)) (q (w 0x1d9c3a38723093e 0x20342dd876b0ee2 0x123c30087d70bfe 0x15161db8bf68607) (w 0x99439283b70639 0x2f5c181495d84c6 0x2f9c48c80bf0136 0xedc5f9430380c6)))) (q (q (q (w 0x17fc2dd83030c7e 0xc0e5fc8be7091e 0xc94533854700b5 0xedc442827d08a6) (w 0xcdc1a586a50d3a 0x39c24f89390d46 0x1aa434f869b0d5e 0x20343eb83030d62)) (q (w 0x123c2ff86010b76 0x1a52181c0630136 0xc0c48cc6e30812 0x1a0c5c187708607) (w 0x2fec5dd8bd70d07 0x250403183031782 0x1c442a287088607 0x24e438783370696))) (q (q (w 0x2e0c24785ff0b76 0x1a6438987150e36 0x1b4c38386350e3a 0x18e04d80630606) (w 0xc0e097840b0d75 0x1bda19bc12f0d8d 0xcfc5e1434b869a 0x2daa19fc0630682)) (q (w 0x11ec45e889f0772 0x115440687b10fd2 0x93c01d85910b26 0x864181812502b2) (w 0x77c11e80410086 0x1fa201dc1fb016e 0x164c40687b1117a 0xedc55280570607)))))) (q (q (q (q (q (w 0x1ca43a98777066e 0x10402182190076 0x7ec05b81df047a 0xee18283570382) (w 0xec321840b0c71 0x15e20587388077 0x12ac4ca82fd1365 0x2b0a02bc057030a)) (q (w 0x83c21f89ef09f6 0x1b1c1db89951182 0x122418287770e7a 0xd5c01d87a700ae) (w 0x2eca01dc3050136 0x164202bc8a705ee 0x2d940ac824f0606 0xd5402b86cb047b))) (q (q (w 0x2ab202bc82b076e 0x1c04255821f030a 0x1cb432389df00ae 0xec1aa882b0eb6) (w 0xee19f8063060a 0x15e3bd834d0ecd 0xba60fd82e906ad 0x7ec174823d0695)) (q (w 0x8f602b83b71066 0x197c194807d018d 0x20cc05f84b106ae 0x31c1a6863c818f) (w 0x1fdc2c381db0166 0x6144ca86270b2e 0x8f438084ab043e 0x18c19f803b00ae)))) (q (q (q (w 0x1ec43e188508077 0x31e077868c80af 0x1a2211ec0ef0d09 0xd5458480ef0816) (w 0xee031803b018e 0x7041aa89b1167d 0xee031803b0d5a 0x16ec174c80b0aed)) (q (w 0x2d2c3fa42f78b22 0x17e2194c4c70607 0x86409786cf05ee 0x1e4413e81fb03be) (w 0x16f4174433f8d62 0x1a441be807500ae 0xba63c8827d067e 0x83c2ed84030f2d))) (q (q (w 0x61422786910d9e 0x15dc40385f8867f 0x15d43de85bb0b2a 0x1c0413e833f11ba) (w 0x1dfc3a2877305d2 0x7041a08355069a 0xec3cd86b10f22 0xc0448a403b80c6)) (q (w 0x148c080890b0b36 0x39c07b89f911fa 0x185440685b51602 0x127c1bd89630c1e) (w 0x1e34356879905d3 0xcfe3ad872d0c8e 0x1c943be82e90eed 0x1e3a174c63f0e96))))) (q (q (q (q (w 0x102c5a1434b8096 0xd541a082e90696 0xcfc1a08515067e 0x102c3a042e9860a) (w 0xd2e3c686ad067f 0x102c39b43579066 0xd3435184558ed6 0xba6174883306ae)) (q (w 0xbde17b88090bf1 0x1e6c3588355172d 0xee031803b05d2 0x1b9c371835516f1) (w 0x1b1201dc0630076 0x12c435382f7026a 0xd5e5a5891a85d3 0x1d443c4545898e))) (q (q (w 0xbf40e082e90d0e 0x1dd413e834d0ed2 0x1e041aa873b0682 0x83c2ed42e98d4e) (w 0x1bde2b187c48c7b 0x12ac3f4c1850206 0xbf435382e90e02 0xd343b483410eea)) (q (w 0xe1446142e98f0a 0x1a1c17b816a8feb 0x2d820b5c6a70fea 0x1c0217bc4530a72) (w 0x1e1c24f816b0fd2 0x1da417e827d05d2 0xd541a687750e76 0x1e0435381c10682)))) (q (q (q (w 0xec37087850f12 0x102c384403b80c6 0x1c6434c871506aa 0x2ca201dc0630076) (w 0x2544ad40638366 0x5ae45a823d012b 0x2cdc0fa80ef1741 0x17fc406816b0636)) (q (w 0x1dea0b5c8b5091e 0x5ac06342e9812a 0x1df20b5c03b116a 0xba401d8939012a) (w 0x1e3a174c16b0076 0x17fc4068b5700a6 0x2f3c4f4808b10fe 0x23442ff85bb17be))) (q (q (w 0xedc18d81b30136 0x14c025879880a7 0x14e01d816b05d2 0x5ae5eb84090ed5) (w 0xcfa04ac0950075 0x14c0b5878d1066 0x22d41a0823c80a7 0xba60778bf482d7)) (q (w 0x265431285c117be 0x22d4031870102d6 0x1d320b5c355091a 0x2f7a19fc3550682) (w 0x1e3c3a185c104fa 0x1c044ca804b0c4a 0x1a3a2e0c1b313b2 0x1704025862581de))))))) (q (q (q (q (q (q (w 0xd54246816b067e 0x14c1aa834d08aa 0x22d457140538076 0x2aca0b5c0530076) (w 0xc140b586af012a 0x2f5c351409580a6 0x145204ac053012a 0x188c4ca870100c6)) (q (w 0xbf413e831d0ffa 0x1a9434e86a3076e 0x1ab41a08355069a 0xec02986a9012a) (w 0x18e49f878480a7 0x14e02980958d4e 0x29640f80a512b5 0x107c029c0530076))) (q (q (w 0xcfe1fe870882d7 0x1c540b5871906aa 0x10243cd405380a6 0x14c0b5c7910d62) (w 0x123a01dc03b014a 0x1bf4255821f1422 0x2afc12740538f1a 0x4660b68118814b)) (q (w 0x2524247441f8042 0x1ba22e0c9e90a2b 0x2fac5da8ac10096 0x24e43be4623860a) (w 0x149e29380408e9b 0x149a3f4c4070dad 0x2ac0de88990036 0x2aa293c1bd0157)))) (q (q (q (w 0x93a055c1bd00fa 0x16042cb81db00aa 0x87c25585ff0c12 0x1be202ac00b030a) (w 0x1fd623c84ab0642 0x87c3788aa70df1 0x16ec40687f509a6 0x1fd6029848f0bfe)) (q (w 0x1ff63bb84070e71 0xc92403c7f5076e 0x17fc2dd823d05d2 0x3bc344480b891e) (w 0x26f4229822e9067 0x2c7402d82bd06e6 0x39c4638963093e 0x20343eb895d1032))) (q (q (w 0x123c2ff86010b76 0x8be3fa80530fd2 0x114c13e8a670e85 0x11f444289bd063a) (w 0x149c02e88d908f6 0x39c11e805b0a8e 0x16ec40687d712ba 0x1fa424785ff0c02)) (q (w 0x2ac40588330136 0x24c202dc09b045e 0xdfc1b980ab88a6 0x24ec58e8b0101ce) (w 0x1d2c3be863f093e 0x11e41fa84ce845f 0x20341178321064a 0x123c2ff85bb12ba))))) (q (q (q (q (w 0x39c52a808e845f 0x127c49d8b1d118e 0x8bc32187530f1e 0x16ec40687d712ba) (w 0x23e24785ff0c02 0xfda117c7e90dc5 0x11e456b413d827a 0x1c621fac5bb063a)) (q (w 0xfd2293c71507f6 0x24b43c143f5901a 0x8fc36280410f3e 0x22640d185df0432) (w 0x101c39d47e9837a 0x215405381168feb 0x161201dc03b037a 0x24ac31240a788fe))) (q (q (w 0x2aa23fc5ff101a 0x20345808b1d01ce 0x24ec2ff837f06e6 0x2ae24f83b7106a) (w 0xfec312c3ff0d59 0x214609786ca9033 0x2ada44cc4090d5d 0x227e5ff8be1030e)) (q (w 0x1f12460c043114d 0x18243fb87db00aa 0x230e40c89be80ab 0x24563b589390f1d) (w 0x21ce07d88730bf1 0x227e2cb87f7113d 0x2064461c8c30f19 0x1aec20186c89033)))) (q (q (q (w 0x206401d8a769263 0x16ec0bc83f49033 0xfd60fa897882f3 0x3e237bc1850ded) (w 0x2d541118221008e 0x127c0ac8439109e 0x16042ca8bfc808f 0x213e3e285750f7a)) (q (w 0x2342498c9310d8d 0x18fc39286f900aa 0x2a224a4c77b0e96 0x16ec406821905d2) (w 0x20d404585ff034e 0x1e32174c3b71016 0x6f4174880b9792 0x1ff41db8a6485d3))) (q (q (w 0x2bc04581a50432 0x7ec05b80410036 0x5e205bc1bd0ab2 0x265402986f104fa) (w 0x203405b8949076e 0x6f446885ff0b76 0xfec37140539016 0xa1447880530dce)) (q (w 0x8f2029c8190076 0xa14478805305d2 0x1eaa029c8190076 0xec525854b050e) (w 0x2062029c81900a6 0x24c08c40b79496 0x31c1fd883282f3 0x1a0a029c52700a6)))))) (q (q (q (q (q (w 0x1d343b3423d9776 0xc9416a80aa85d3 0x2fcc42a808b05be 0x23442ff85bb12ba) (w 0x2ae17483b7122a 0xb7e03e81bd0161 0x840208559100d 0x22c04982df0036)) (q (w 0x6f401d80ab10aa 0x2ae02980b71032 0x8f6311823d0db9 0xb7e3be8b830d09) (w 0xba6468887f08fd 0xba223fc0ef0ce9 0x17405842e9837a 0xc8423e818f0a97))) (q (q (w 0x1fdc0de82e90116 0x23442ff85bb0c12 0xba616f83b708fe 0x8402d808b011d) (w 0x8f416f83b705d2 0x206401d80b70156 0x1ffc5ab405b80a6 0x59c13e8219064a)) (q (w 0x6f405880210e82 0x12c3b7807d076e 0x31c3cc88550116 0x16c3c68a4b0ef6) (w 0x149c02988190076 0x1f6c3f486fa80a7 0x840de80ad00ba 0x107c1fc878280b7)))) (q (q (q (w 0x101c39d805b0126 0x234430485970fee 0x1c4c40c81bd0076 0x14c37087810f0a) (w 0x16e3fa878080a7 0x20640de849900a5 0x6f424c40538076 0x2ae0bc8854811f)) (q (w 0x1cea056c1bd1029 0xcfc38a40b787fa 0x6f40bc895a818f 0x1dec1fd877682f3) (w 0x100c2038792847b 0x1cdc400873e85bf 0x22d43c742df85be 0x204c1be837b0d12))) (q (q (w 0x1e2c17e826b05ca 0xedc16f876b0e7a 0x23c40298179047a 0xec40c81bd050a) (w 0x5e402d878482f3 0x8f63d0879282f3 0x1e3416fc40d0f15 0x1e14200878085d3)) (q (w 0xa6a19fc783064b 0x2064525829b850e 0x6f43e781790076 0x6720bcc0531032) (w 0x14c0de81a90146 0x14c302881902f2 0x28e0b580538076 0x6520b5c9c51465))))) (q (q (q (q (w 0x217c0514179820e 0x1d142038790883f 0x28c20f802108ff 0x1b3a029c0530f36) (w 0xffc3c840a3825e 0x129437b441f8d62 0xec53b80528a4f 0x1e6c1fd87908077)) (q (w 0xc8e045832280a7 0x2f0a2acc0b917c9 0xe4c1d24623929a 0xe9618089268727) (w 0x1a0e03d81cb15f1 0x1fdc29182dd13f1 0x12dc30d8597141a 0x125a16ec49f06f6))) (q (q (w 0x83c4b246f18396 0x1d3603389528def 0xe5e262839713d5 0x166a1dbc3b7158d) (w 0x18043e1857f00ee 0xf5c53584d28b37 0x56c47e859b06f2 0x17fc406824f02a6)) (q (w 0x166e304859701ce 0x13522acc1fb0ab1 0xe9226ac2d905ae 0x12ac38643a580ce) (w 0x1c4453d87088e1b 0x165c2c3870c8f57 0x1a3444e86e68b0f 0x41428c470d9072)))) (q (q (q (w 0x148c55c80728fd3 0x15644c9407391fa 0x15160fd85448ab3 0x22fa039c0e100e5) (w 0x1ec56d40e18b06 0x1fd607a86288b07 0x196209ac4b10269 0x994130872311c2)) (q (w 0x123c5c5859a84cb 0x1c8e09a86508b37 0x1dc391851d0b35 0x1fdc0c68195030e) (w 0x197402a86550c12 0x1c8a2cdc03b091e 0x15432a859b020e 0x1934247803b0cba))) (q (q (w 0x15601d8ac101ea 0x99402a80f50cc1 0x123c30087c30fea 0x230436240558076) (w 0xd7445e81071336 0x1d3c25880bf0716 0x163c4c685c90c82 0x11f44e688e1001e)) (q (w 0x1bec46c81950afe 0x20343fb87c30fde 0x123c2ff86090c02 0x1c9c320876900e2) (w 0x15601d80550cca 0xec02a8bd10cd5 0x19ac49c866c80ab 0xfc4463459b81ea)))))))))) (q (q (q (q (w 0x1f0c3eb819511c2 0x11f430486010fee 0x1e1c03888d9091e 0xec2cd86650f0a) (w 0x544330405580aa 0x15601d80550e47 0x13ec55a891b098d 0x63423d896e8feb)) (q (w 0x164c3d88591101a 0x1fd433481070f3e 0x923ffcaff0ca2 0x1ffc02a48018962) (w 0x25cc33347ff8076 0x2c0c334480782ba 0x1954244864f100e 0x3bc32687ff03f6))) (q (q (w 0x122602a803b0ca2 0x4d601d8aff026a 0x27722c3c1850b0d 0x1dc03385870c4e) (w 0x161e31486590cba 0x1f6c2ba880d13b9 0x176c33445878b0e 0xec09a86550b0e)) (q (w 0x2bfa09ac48900aa 0x122401d8135041e 0x87c0ef87a6826b 0x7ec57f44898432) (w 0x4d410f87a70912 0x58a09ac0550076 0x3d409a45878f5e 0x19560978686826b)))) (q (q (q (w 0x11f445e82b51021 0x20343d887c30c1a 0x5743cf85910b26 0x195436242b580e2) (w 0xad605f84b1056a 0x1fbc2ba880d12f5 0x19944c682b50df6 0x234a15ac03b026a)) (q (w 0xad232ac60d151a 0x151215ac0550912 0xe2a244c4b115e6 0x25642a2c9cd06c2) (w 0x182c2e6877505fa 0x3c439d80e30a7e 0x19043a784b1082e 0x41c0ca857d0a56))) (q (q (w 0x47453186a700e2 0x15d42c081db117e 0x19940388107032a 0x1bec10f81850956) (w 0x12c457980bf0912 0x173653186a68913 0x1994244c4891319 0x1ebc2ed86c48f5f)) (w 0x4d402a82b50f06 0x2b58076 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(10,161631296618535),(14,7969898764532966391953),(17,75264524615074624495222936),(18,9187320814756944642161),(24,16980353181),(26,14942214005766452543494),(29,1144037463540572278),(31,1724197954905493764576297409970182),(32,11678236816),(35,172884213530575338993302262954211277996038),(37,572025878663061589),(38,544759510679549856808502010001),(39,12349415569),(41,17047683198),(42,5152346125294678018966393788571701),(43,1878051627853062164),(45,123158725075040),(49,136354475016233),(57,6247175296520517348985672248197126),(71,136903694557337),(72,1252047977422446610),(74,136354475606112),(75,974901),(81,1144017120226426924),(82,4464404833901908197396),(83,1418700960750518322),(85,1085468676608696456),(86,136903493230745),(91,123158724927584),(93,122610177507483),(97,8154023897059201384501),(99,13423345728),(100,66498963705999737104867468),(103,11585104753182225350687),(109,1148535565274251415),(111,1507487),(112,14130777951703012884522),(124,237708063293511076214412017670),(126,49851485795126143728871316108232327184),(133,13503584177088541540398),(135,8117522257819062173820),(140,1085468676608737416),(144,1342133714939117611),(145,742854090684827965437199548428),(147,1153058407294771353),(151,12550774941),(153,8892253984817520418956),(154,345768926170824872671025706224710045933621),(155,8892253984817319059613),(158,108203214782563295147991087),(166,1153061708447359191),(168,1008922870401212441),(178,139652339499127),(179,12752068761),(180,132503030833310),(181,3568225410830828503389053222119651370225238022),(182,132503030800542),(183,132504104607902),(187,1769972930760245291),(188,169328347815956),(207,959369537115234457),(213,104465953972377),(215,117110941851805),(225,139101174407337),(240,1148536114828918928),(241,986392784616775837),(242,4612235508165166907412),(245,1062955627482316973),(278,106115691405456),(279,109963243364404),(280,1274554979637575684),(281,12953575568),(282,1153058406758056109),(283,1148550409084141744),(284,17114300603),(285,4686036011753440862270),(286,16644964464),(289,140200551866512),(290,1148557009912299708),(291,140203840626879),(298,8052879209406021828303816793202694),(301,563016479579480093),(306,1531340431739609141),(308,3791270979592536053018604915250385118984011782),(311,1144050659156230263),(314,9445872497405791477960),(316,140754468634821),(319,179226167279687),(320,1144031967324332116),(321,136904298930375),(322,1638599),(323,1753287),(325,17047404663),(333,972895181484925064),(335,1139532766213791901),(340,15053020595190753755202),(341,990894733969825940),(343,136903493329053),(344,1786060),(346,345768926170824872673276249545644129656885),(351,136902688047257),(352,5192923328738999977950260810457245),(353,1148557009912266936),(354,12885827648),(357,222849155454322850919979466756),(358,136902151209141),(359,71334740861516989100040349),(360,1121518367435964569),(365,139100973129885),(366,95044101763222289428626604916278516139623078101565444),(367,16107118694),(368,16980123835),(371,12396644407632368042000),(372,16644964454),(377,9445818464105129156753),(379,314473646569898379200141180978),(385,77380624540857926010773630),(391,517249969199395741771411336494911381028870),(392,4612235519707891253289),(401,15237690713304847761478),(402,136354475155552),(404,9445877019145481199742),(405,1711436585461579853),(406,175931927306288),(407,9372067508911399936200),(411,102814874124332),(415,136355549806688),(421,136352864993400),(427,1153060607660359837),(435,1139547607875788957),(438,1121528813467279513),(443,208915598630941),(451,7708078258233644407648668629573638),(452,3434468581164875986866982012495876718248116228),(457,16980353237),(459,633901772826531001116358737984),(460,1153045213960839369),(466,414377898519445523),(470,4464526443736230821913),(471,14955539120820718521864715124718321670),(472,209460522156052),(473,16644374648),(475,106390158108042179981795401),(479,12913153249393756520478),(480,12913288357932669026334),(481,1013430327178879174),(487,1153061708514386064),(488,1157565308677783648),(489,15237582626913455136821),(495,1153058408234295449),(499,9445746397715669582025),(506,139104932552885),(524,13422764145),(527,17047027838),(529,28683330126454147512456834814838538996538088325138),(531,15237560104519016996906),(534,170159961016922620890219972395906587910150),(547,1148557009174143198),(548,103367511472574634396368969),(551,3579060210200035606557),(554,116561655005225),(555,13503521126143666995246),(556,1139547608412856473),(558,16108085422),(559,17047609518),(564,15237839337042702377063),(565,37783433377468488107073609),(575,139651399532665),(580,2821383226073044204821900821403560741205024793),(590,1153058407294894233),(618,210015244378174),(619,1878047778421514265),(620,136904298537113),(622,1531289300422533193),(625,77380661411830275390292088),(630,1157564200911765568),(635,77380661308244735987097774),(636,8707705472689861009553),(647,5152346130130824023820918391767216),(648,139100369035433),(650,23019331702),(651,14352044320389790793794),(652,1769950938648330244),(653,1860053724232826930),(654,1787965337157812228),(655,1805979735667294212),(656,14794766178158820032578),(657,14610172612439680614406),(658,1842008532686258180),(659,4612217488267354218532),(660,292183169190877664491053121606),(661,3514709),(662,3547417),(664,3219725),(665,3350797),(666,14351918195407746891782),(667,77380661380305079072645321),(668,1878068122742308914),(669,14794640053176776130566),(670,3481969),(671,15089787958356128956422),(672,311984466277949301900057903110),(673,3252501),(674,57828314142947229433182057222967091220),(675,3252503),(677,972878684850552853),(678,2810137),(680,3449113),(681,3514649),(682,208915598884977),(683,3219739),(684,76472085204479465699311668),(686,1121528813467697353),(687,136904298897601),(688,3252519),(689,1391679362986295346),(692,3416365),(694,3481901),(695,3547437),(697,11252991316006586122306),(699,12618104419007823659030),(700,1878069770264944708),(703,1697907642758242324),(704,3383611),(705,828761848849604761),(707,2271823009066154195719340926566406),(709,9335016377732713349272),(711,14647012061241271173124),(715,3547457),(716,3187039),(717,623996738809029985996066431041),(719,3449161),(720,9335169526511678734456),(721,14499618272979467206722),(722,14610298737421724516418),(723,2150173130585465956269840052797468),(724,1711437685778554909),(729,1153061707172241598),(730,3449173),(731,187475122028636),(733,3383639),(735,1144037465016688736),(736,4464643542276626882582),(738,462804623993757532755614960456840637448198),(739,3219805),(742,1153058408837677096),(743,17114292378),(745,828757450534559880),(750,3514721),(751,102815948415129),(752,3449189),(753,3383655),(755,3449191),(756,513166913346801671765374270730758477168646),(757,139104932602025),(761,9408924968811891458193),(762,1157564209166024768),(763,4612235522459287830578),(764,1441187619047579689),(765,12953493677),(766,16980123829),(769,1697925785170124873),(770,16711876789),(773,140754200223945),(774,1387155418031472665),(776,25569468534),(777,1139547610023649464),(782,36876591299175193877299220),(783,1157562001888378944),(785,136352864993321),(786,136350717116519),(797,12544168821175697711129),(798,1139547611097047197),(810,983017481616946023962465476614),(815,9150580424255361155100),(832,119860458913820),(833,1121499123700441241),(848,74960485221614209822032022),(862,425883413369146834369548369936),(863,9187469421996084478036),(877,905319193217540233),(888,1153058408301502617),(890,1139532208605397020),(891,9445872508950931677341),(896,12483231802),(902,74960337553071181341818908),(912,105561640067136),(913,1008922874964770881),(922,1144046261109710960),(932,9445872512799558041720),(934,1531274456545533971),(936,1535774205734699033),(938,1139547609352446145),(940,136347965653111),(942,11400470688605705510937),(944,9372085521654668328988),(946,105559962165273),(975,1441214007528112173),(976,1966201),(977,139651399876734),(978,1531274456545771593),(979,16711630906),(980,1153061708514181295),(981,9187343340996653547584),(982,1148550411231879358),(984,3416373),(985,3088693),(986,1135009920971669548),(987,1153061707440677054),(988,9445818464106471301265),(989,208915598770235),(990,3449141),(991,1153060608667295957),(992,262470492037476332790507159556),(993,3416405),(994,169328750534692),(995,140204713123993),(996,140754199945385),(997,828759099802067089),(998,17181909173),(999,117110337872025),(1000,9445818456959444811921),(1001,1153058408100200601),(1002,140754200207513),(1003,3416445),(1004,3121473),(1005,169328750534676),(1006,3121461),(1007,9187455939787927240776),(1008,140754468315293),(1009,169328750534697),(1010,169328347856941),(1011,563017031751745644),(1012,118779396986070567821131782),(1013,117110539198621),(1014,117110606307485),(1015,1387155418434150425),(1016,1638441),(1017,1711436586065502237),(1018,1139547611097170077),(1019,3547445),(1020,1148548761964437694),(1021,14093884491596093177915),(1022,117661166936150),(1024,9335174000419928252529),(1025,3449209),(1026,12752191511),(1028,1507391),(1029,16644636792),(1030,3383679),(1031,11585253403306211369010),(1034,136903493353625),(1035,136903493329049),(1037,1013428677709832349),(1038,14362804376),(1039,16711590036),(1040,2150158270771006118235229424582662),(1041,1121515618522562712),(1042,1153058408234655928),(1043,314473646569911886701293961296),(1044,140754200232117),(1045,977391630326628438),(1046,9482581286284998475860),(1047,8892235973168326844569),(1048,9445818456959310561481),(1049,85768752865345),(1050,25233924183),(1051,1139547610023395481),(1053,8892344072204908544136),(1054,22885113974),(1055,106115221594285),(1056,3219755),(1057,2629941),(1058,797230050293841964),(1059,1531271707766587412),(1060,1121506820281933977),(1061,208915598639155),(1062,106114751733918),(1063,172879394713975057553417917618655452135430),(1064,1116995522462154796),(1065,96218878648456),(1067,136903493492920),(1068,208915598639163),(1069,208915598884909),(1070,208915733127213),(1071,11342651528),(1072,117110136447129),(1073,14093884494344469569567),(1074,136904298659993),(1075,16711876777),(1076,136903493492905),(1077,136903694655657),(1078,9335065932722917834780),(1079,1085468676877262984),(1080,9445872508950126370985),(1081,2398355981899217051668),(1082,140199075192976),(1083,140204713124056),(1084,3136315827835799674900),(1085,139104932602040),(1086,38388007008286936658591806),(1088,9445818456959310438553),(1089,1153061707440644286),(1090,14093884496544365551703),(1091,1153060607593291933),(1092,1153060607123529885),(1093,9445746396616225038537),(1094,117110337872029),(1095,1121520015763742889),(1096,136901815607465),(1097,1153060607593193629),(1098,1153060607928737949),(1099,1153060607928795293),(1100,1134999473396588647),(1101,1153060607593242781),(1103,8782597818727640525625098340900870),(1104,1148557008301646014),(1105,176480140107821),(1106,1153058408301600921),(1107,102815948316816),(1108,136902151151789),(1109,742841404158726820813009616908),(1110,139100570427549),(1111,139100369002653),(1112,12617949353),(1113,1139543211976917165),(1115,123158725009504),(1116,9445881516149381128361),(1117,1116991671687782437),(1118,1720444882952634419),(1119,11585127269531094761514),(1121,16644374630),(1122,169882936098924),(1123,208915733127276),(1124,10469974044),(1125,905324691983769753),(1126,3137845),(1127,8892344074404938514625),(1128,25233973369),(1129,1387155418031357977),(1130,209461327675440),(1131,4612235516959917588528),(1132,545000429655048212),(1133,14429913241),(1134,1387141124380270633),(1135,17046642807),(1136,12544168821175362166809),(1137,118210252054681),(1138,1153058408905482393),(1139,140754200305817),(1140,1153058408234418329),(1141,1531274456545697812),(1142,1531271707766628372),(1143,12544222866020493402132),(1145,1157562001888608352),(1146,1139547611097112745),(1147,959370087072440477),(1148,1153058408100077721),(1149,1153058408100274329),(1150,14462598659850004201478),(1151,12349513749),(1152,136905372475576),(1153,1153058408905760952),(1154,9187347844597354856534),(1155,92367097831464),(1156,37783433354950489835978772),(1157,119988322805682997972582406),(1158,309521886043776930732528926745),(1159,1144000075715321881),(1160,101167217877149),(1161,1531291499445788692),(1163,8117522257817988202537),(1164,98967321780276),(1166,1148550412170936464),(1167,136901949825174),(1168,136905372737737),(1169,4464643541176980774941),(1170,563000536660877337),(1171,3394583760614417907732),(1172,1121520017173307542),(1173,14093884498194169839678),(1174,1085478023464296593),(1175,140754602934459),(1176,131954818514988),(1177,563016480049242132),(1178,27918278774),(1179,66526023950356),(1181,69827377963100),(1182,1008900880973864997),(1183,123153423269929),(1184,123156577591392),(1185,123153423458400),(1186,17114341560),(1187,140200685936793),(1189,17114325136),(1190,13423149177),(1191,1148554809278390470),(1192,12618577332155284381778),(1194,10201538584),(1195,1148554809278431447),(1196,1531274456680013844),(1199,14021056788618216644628),(1200,140750441906345),(1201,208915733127260),(1203,2576145827663652890332513010057222),(1204,30830265051100522454581254),(1205,12953452713),(1206,14093884496544566927422),(1208,124827199257433100461260824),(1209,4685981958109330366512),(1210,38387896273766103323918406),(1211,10200883224),(1212,16711647413),(1214,123152147947545),(1215,1144037459110666265),(1216,14093884482798926413883),(1217,7379562355799399538697),(1218,16712081601),(1219,1080987063387955225),(1220,1135030259721707545),(1221,1008892084880941081),(1222,123155771826201),(1223,140754200305879),(1224,1261090910469521416),(1225,119860459110452),(1227,17181909185),(1228,12080021545),(1229,119688341966159519812812806),(1230,119860459208768),(1231,153933305774087),(1232,102766959772414902783942681),(1233,123158724870185),(1234,16980582593),(1235,1008898679870128153),(1236,1153058405347754028),(1237,1556503),(1238,4605269960899468232479710716852056722574983172),(1239,1966248),(1240,139104932995256),(1242,119860459012136),(1243,14093884494345543311407),(1244,14499523684189595672582),(1245,1860053724232704050),(1246,1720444884832141391),(1248,1531276106215890964),(1249,1387141124380237844),(1251,186922681524244),(1252,866660789736636187310775582740),(1253,3791295481418417005295087090829540971006623764),(1254,1531270608053706772),(1255,1139514621720625180),(1256,1157565308946219104),(1257,1157564200911765600),(1258,115457101795695838296940591),(1259,11806488200064876781609),(1261,15385134061505196023827),(1264,169328347783188),(1265,172876403707595627457809703618777637322758),(1266,2150158270771006118239079124484100),(1267,9445818456959444811977),(1270,1441214007528112169),(1272,138553096503420),(1273,8276064949556450608129404316434452),(1274,1010261835289819438783794733076),(1275,119686534126683053545955334),(1276,11602063203518345877517896107944154804949264498694),(1277,3791507817615253956627998588333557120564887568),(1278,186923151433795),(1279,193520556802127),(1280,14020088513050473832525),(1281,8264992624863697272860),(1282,8855288435223476666396),(1283,554629177676250378731163729936),(1284,1531274456948449348),(1285,25502392427),(1286,1441221704109383721),(1287,1711436583582261277),(1289,208915598368813),(1290,14094316844858378993726),(1291,1715922041267961924),(1292,572025880273657885),(1293,9445602263284059545757),(1294,140204444229816),(1295,5152177735525100379534804260659225),(1296,136901345779869),(1297,68725584339012),(1298,4612122914324446879769),(1299,16711589909),(1300,1387141124380139545),(1301,9445881507354026639573),(1302,9445818456959042101453),(1303,212949262507803467967247810566),(1304,140754200232129),(1306,102816686710957),(1307,136905372737752),(1308,102761830983060319459549189),(1309,1148554809278390456),(1310,9482775008695316816056),(1311,9187343339352150769708),(1312,176480005865580),(1313,1715938536156971058),(1314,1148557009912447166),(1315,1121513417553027224),(1316,117659892261016),(1317,14429790361),(1318,1153058408905744568),(1319,1148554808674230453),(1320,1878047777414856729),(1321,140754200305877),(1323,2810197),(1324,12581210934708829569094),(1325,35666780080896418228256788),(1326,284380818591168241207639526202356382006755680967622672),(1327,139104932790465),(1328,140754200109209),(1329,17181909161),(1331,980563363679120083354257047618),(1332,311984466277949300250790461446),(1334,12618104422856248696902),(1335,1582216129874555527191914881269764),(1336,16711884999),(1337,136902688022681),(1338,229251731456020),(1340,176475576115236),(1341,136903627710648),(1342,136903627808952),(1343,1008908575474925593),(1344,136903560339608),(1345,102763306790158905553362969),(1346,4612235510914080219156),(1347,119997251088368065889599494),(1349,208915598811243),(1351,21103644591356310488466182758950109190),(1352,16711663797),(1353,4612231007312170688537),(1354,140754200207561),(1355,51176860029092451087105306344711831556),(1356,119997251088368065554096134),(1357,119309360898197),(1358,1148554809278111897),(1359,1148554810351853737),(1360,140204444623032),(1361,170158797617887948390144828080598986915846),(1364,1121520015763841193),(1365,208915598762029),(1368,1523770),(1370,1139543210634739869),(1373,63140865323836744350787125590515384326),(1374,972870438916137096),(1375,176479736864788),(1378,1711537191580508205),(1380,117110136479901),(1381,114860497212369227316109332),(1382,9445818456959310536905),(1383,954846687443263509),(1384,12544348967910376710164),(1385,37782326446701833007431700),(1386,14228004948),(1388,95118292877370),(1390,1157562000948854848),(1391,1157562006384918640),(1392,140204713124024),(1394,9482747973347549380672),(1395,17047289982),(1396,1157562008532287552),(1397,1157562001888510016),(1398,1157562001754292288),(1399,6899875012220082593901),(1400,9187383873399676018840),(1402,17114292408),(1403,4612235504316674449433),(1405,9187433411344698343468),(1406,114857140193218324866244716),(1407,702645111263600664),(1408,14093884496543895527471),(1410,16711688379),(1411,1711437685778685997),(1413,1148554809278275768),(1414,169882936098929),(1415,9187455946936632549528),(1416,17114267823),(1417,136903493353624),(1418,1013431976647172250),(1419,99517144957015),(1420,37783433354947741056475161),(1421,9445877012549753766062),(1423,136905372475561),(1424,1531274456545304595),(1425,132503500595369),(1426,83571407511576),(1427,139648178249752),(1428,139100771778741),(1429,563003285439946777),(1430,139652608131198),(1431,1121528813467664568),(1432,9335174018563144925248),(1433,8032626513990533241755717719015430),(1434,136354073247864),(1436,12953542825),(1437,12544200348022960726041),(1438,1878069770264682516),(1440,9482743415871583944800),(1442,1121528813467664553),(1443,208915598860396),(1444,9482639858369324580908),(1445,140754468577468),(1446,1148557009912176828),(1447,1966121),(1448,115461271021070226872057908),(1449,94569274712101),(1450,4686035980413936468013),(1452,1143997876692328513),(1453,8302034751048126169245),(1454,1135043461646319725),(1455,1080962877890625573),(1457,16711868569),(1458,12617998399),(1459,138554572242985),(1460,98962891939877),(1462,144294678971646624732516993322805295824902),(1463,72543814273084859612110960),(1464,102816485318825),(1465,16711663785),(1466,1153060607123366045),(1467,13422698598),(1468,109963243216948),(1469,21542936694),(1470,229256563998828),(1471,117661167321174),(1472,1153027620096925880),(1474,1148541614467752134),(1475,1148554810352140472),(1476,207266330877997),(1478,9445872506202488266909),(1479,545000430460452912),(1480,117659287871532),(1481,13423149096),(1482,11806762986712758329385),(1483,139651399532585),(1484,1008923972261961824),(1486,131955757604976),(1487,1638568),(1490,1139547059998924920),(1491,74960927943476378172891256),(1492,1121519464933490752),(1493,117660630048832),(1494,16644751479),(1495,16107044905),(1499,14227767337),(1500,77078171598920197260378198),(1502,1117016417478811768),(1503,1157565307067269232),(1505,136352864600105),(1506,77380661411830274450194518),(1507,16643981425),(1508,136352864600167),(1509,114857251139427578583924856),(1510,93398817841267910732890232),(1511,1540348728224423943),(1512,1117015860943790105),(1514,17114292374),(1516,1148557009375428796),(1517,13422764134),(1518,131956428709984),(1521,14610172622886114926598),(1524,9335137999113988505652),(1533,139649252049017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2097872,get4 s2097872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2097872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c3de85950f3d 0x7ec4c545db8fde 0x1ebe36285db0f4e 0x1ebe3d7820f1319) (w 0xc0617f83010169 0x19943d784890d89 0x122431e898c8913 0x199415a87af0f06)) (q (w 0x4d602a803b026a 0x1c8a15aca630d45 0x183a244c03b026a 0x127c1bd896312e2) (w 0x1e0231ec6650cda 0x3d43c3849f0476 0x8ee244803b0c7a 0x3dc4fc810105b9))) (q (q (w 0x2dcc31ec64f05bb 0x196431486650cda 0x3d43d7c03b0cba 0x8ec10c82230442) (w 0x2a8a3ffc0550912 0x18544b18a011516 0x127c46987bd01e2 0x63c1ba89e4900f)) (q (w 0x258a408c7b1167a 0x20843de83750c2a 0x10cc21580f1152e 0x1fdc0788a968857) (w 0x40421588c70c36 0x1c9c3a786a7100e 0x1ebc3c38b730c82 0x86411182210ffe)))) (q (q (q (w 0x40624480550476 0x19743278a0d05b9 0x186c2cb86290cb2 0x183c406892b0772) (w 0x58a11dc37b12c6 0x23f429a85710fd2 0x1d3407b814113f2 0xee411d810d049e)) (q (w 0x196432e892b09a2 0x183c406849f0c52 0x18542da861b0b2e 0x18f211dc37b12c6) (w 0x2dcc31486590cba 0x8ec10c82230442 0x8ee01d86650cda 0x154244810101ea))) (q (q (w 0x10841ba85a285bb 0x258c07188fd057a 0x134450680f1118e 0x1ef440685950c2a) (w 0x13e21dcc49f0aea 0x234a0bdc8a702f6 0x1d3c1dc842b8206 0x281a29ac6410e4e)) (q (w 0x38c15e842106ea 0x231c4b1814101e2 0x165430a84d1049e 0x127c2ba87bd101a) (w 0x168e08388d28ae3 0x424408463d8ae2 0x2cf4268838308a6 0x127c2c88593101a))))) (q (q (q (q (w 0x231c214817a8e9b 0x161c58086210fae 0x1d3412780f101c6 0x1e9c31e86c50f02) (w 0x14d42b887ef11a6 0x1c9c3a78071131a 0x14d624f87830c82 0x8841118a0b140d)) (q (w 0x258c1ba88c7057a 0x234c07887bd0c2a 0x4dc0f182b08ae3 0x204209bc98d03ee) (w 0x24f231ec7d71556 0x15c408186a7026e 0x14d410c821f0f4e 0x8ec16e87870f06))) (q (q (w 0x15624480550202 0x1c8a080caab16d9 0x22f202ac03b00aa 0x1fdc0c8813787ae) (w 0xeb42ff8609101a 0x8ee0388719091e 0x11e416ec96d0e29 0x1fec38a430b8616)) (q (w 0x1bb21d6c575101a 0x12c416e84ab004a 0xc2c1be8679101a 0x15d42be880d0a56) (w 0x14d65768a628913 0x1c411d848911a5 0x1a64389803b0cae 0x11ec16e44898822)))) (q (q (q (w 0x15c61ff871485bb 0x15c4391ca630d31 0x8ec258848915da 0xec32b87130e1e) (w 0x2034185423b80aa 0x1c430087c30bfe 0x4de09b88d88913 0x123c2ff880d0912)) (q (w 0x1c3c32b80710e32 0x122602a87130076 0x1ebe1be88010cf1 0x16e43fb82dd0c19) (w 0x1c402b86210616 0x1fba02bc6990f5e 0x40c02b86ed075a 0x8ec32b870f0912))) (q (q (w 0x15e01d80550e26 0x1c438c857f091d 0x4dc16ec03b0cae 0x1c6424785ff101a) (w 0x1c4c387865700e2 0x1c8a09bc0550076 0xc2e2588aed0206 0x15411d8057026e)) (q (w 0x256447587aa80af 0x8ee02a82c4826f 0x123c30487f711a5 0x1c3c162c6570e32) (w 0x226a1d6c03b00aa 0x7ec1d68aed072e 0xe5e11d84b100aa 0x260a1d6c48f0e31)))))) (q (q (q (q (q (w 0x24438880a10c16 0xe9603883a512b2 0x151c1d2836f122d 0x3cc1d6852315da) (w 0x1ec42a9852b0c02 0x89411381910afa 0x19e41cb86ed030a 0x1c431a870b01d6)) (q (w 0xec389870f0cae 0x15411d80570962 0xb1601d82c48323 0xb121cbc89b0cf1) (w 0x8ec0c886990a6a 0x64625880550e1e 0xb741b7837d072d 0x8ee23085130e26))) (q (q (w 0x1fdc11d87ef0dd9 0x1c3c32b83ad0c12 0x1a6211dc0550076 0x962588103004a) (w 0x94162c0eb0cf1 0x26b2012c7130cae 0x1c2c09b85b101e6 0x12ac03886350e0e)) (q (w 0x6fc1138225030a 0x133a09bc1090d32 0x188407983d712ce 0xdc41bc86350e0e) (w 0x195c387813714a2 0x89c08181850956 0x1c4c11d80250dda 0x64402b803b00aa)))) (q (q (q (w 0x4de038857e804b 0x4dc1be82db0cf1 0xeb402b82190cae 0x154389870f0076) (w 0x146407988fc826f 0x894113810913b6 0x180409b86ed0956 0x18d4383870b075a)) (q (w 0x154389870f0cae 0xc2c0c880570076 0x9602a8191004a 0x1c4c32b8b2b0e35) (w 0x15438780250076 0xec206866a804b 0x25e41068afe80ab 0x15401d86650ca6))) (q (q (w 0x8645484055804a 0xec4aa866a80af 0x6460d88b28826f 0x199457f820d0fe9) (w 0x194c02a8669026e 0x1b8202ac03b004a 0x154012813781ea 0x1b941fc86e2844f)) (q (w 0xb764ea85868477 0x4f2185c0f500a9 0x14537413d8282 0x66e0d8819a800b) (w 0x20121b8c8b10d59 0x272c48943798362 0x89c4588094872f 0x22c435340958616))))) (q (q (q (q (w 0x254106898a874b 0x156185822700aa 0x1f3204ac20d12f1 0x7d4258810f097e) (w 0xfd43d343ad92f2 0x1e043c1815d12e6 0xeb428888f50d8a 0xec113830b00aa)) (q (w 0x89e01d859b00ab 0x1a32185c05d0335 0x4bc34743d7825e 0x12260d881a487eb) (w 0x12fe01d80f50ca5 0x19443eb85930bf1 0x25e4336820912c6 0x89c25f80ef0c9a))) (q (q (w 0x154336837b004a 0xec32780570076 0x144e1138025097e 0x199c22988ff04d1) (w 0x3dc12780e70282 0x165c2da865b09a2 0x186c30a8a7b101a 0x12c25b86630c1e)) (q (w 0x18a4289865d0392 0x9425f803b01ea 0x13341258305044e 0x12fa134c37b093e) (w 0x89c134802500ae 0x15e266824b060a 0x19b2009c013145d 0x15402b803b01ea)))) (q (q (q (w 0x156266824b060a 0x1aba02bc3d70d95 0x6c435742278912 0xf5e0df880884d3) (w 0x2632229c055127d 0x1e144bc84bf83e6 0x1bec01d866508a6 0x9402a86e1043e)) (q (w 0x114e266824b060a 0xc1401289790dc1 0x18c02a84cd0496 0x8244c6406380aa) (w 0x146607888fc8a27 0x1b1429ac15916a9 0x199422980630a26 0x9402a86e10076))) (q (q (w 0x151e266824b060a 0x4342a383ad0f0d 0xec18280250dc2 0xeb602a824b099a) (w 0x5641d68b8f0f09 0x114c03185130d8a 0x154370803b0cca 0x13341258305004a)) (q (w 0xeb60a0858680c7 0xc1401288b10dc1 0x18c35384cd0496 0x12fc37d445380aa) (w 0x72408944bf843e 0x1a9c25f824f029e 0x114c01d866500c6 0xc1401280550dc2))))))) (q (q (q (q (q (q (w 0x1b1445184cd0496 0xec33284530a26 0x92c18280250dc2 0x402031c055099a) (w 0x93c071854782a6 0x182430085970fae 0x24ec247838306ea 0x19043a780630f0a)) (q (w 0x12fc28986c50e4e 0xc1401286e108a6 0x92c266803b0cca 0x8344c6406380aa) (w 0x1e1c01d8665097f 0xc1401286e100c6 0x15422984cd0496 0x18e1ba84b680ab))) (q (q (w 0x37c089c16d0225 0x112617e844888a7 0x2aa289c2090e19 0x1d043c980ab8042) (w 0xe1450b87f28b37 0x18861fe878c8c17 0x20ea08bc021022d 0x127c305470d850e)) (q (w 0x1c8e1cf84c28c17 0x23b42d883230351 0xa1c14c41a984fa 0x16c640488728647) (w 0x1eae3eb8a8b1021 0xe0c03884d704da 0x278c46947af924a 0x1fa63fb80f10c1a)))) (q (q (q (w 0x1fd624f84b70c36 0x163a3fdc9910659 0xb9c23247ff801e 0x95612a860c9003) (w 0x3e2402c1c10ca5 0x93c22880d302c2 0x20342cb84d11256 0x3e624f860f0c36)) (q (w 0x2aea403c12f0d15 0x1ef430a881381e2 0x1d5c3228b5f11a6 0x234a40cc6e50e56) (w 0x27da41cc9ed1086 0xff433e484381c6 0x51409048558d12 0x1474165856503ba))) (q (q (w 0xb6416b89748acb 0x21ce3a582fd05aa 0x9342a985950ff5 0x1c4469857d0f7a) (w 0xe0c55147fb8032 0x88c3fa80f11416 0x1ef41dc86150442 0x1521dcc10311a6)) (q (w 0x1fd64d78b9f1242 0x226a43fc50711cd 0x83c264489d8746 0xe3c15848a38746) (w 0x7d42638b4b116b 0xe7c22184c8917b 0x23c61d1810e9183 0x23d639f83fd0f15))))) (q (q (q (q (w 0x223e1fc888f16ed 0x165c2688463049d 0x118e307861b101a 0x223c02a48fd8aaa) (w 0xd3c433488f8fea 0x1541fe873f11ff 0x223c489c78b0fea 0x562b08014911f)) (q (w 0x1fd402a84d90ccd 0x55c03944d987f2 0x165c3fb824f02c2 0x5862c7884280e7) (w 0x1b8c469860d0212 0x8842b0c6430e52 0x13442288560922b 0x20343fb89bd122a))) (q (q (w 0x127c463860f0c36 0x136626c83f90862 0x1d0a28cc0e30a31 0x15447f85618806) (w 0x223c26c878f0fea 0x223e1fe873e89b3 0x298a26cc4d91225 0x1543fa89138a0e)) (q (w 0x1f3437144d989b2 0x41c1d849158a0e 0xbf40d4491790ba 0x246e27e8a628353) (w 0x24e60e981c90ca5 0x15426c891b0fe9 0x6a651381a889b3 0x1a123fac40f0f15)))) (q (q (q (w 0x74c41b491b913a 0xe0c21b84b2906f 0x12ce09786fe886f 0x24f60788aa312c5) (w 0x12ca49fc03f0b89 0x10143c644b3843e 0xe5e23c83969293 0x134426984510b89)) (q (w 0x129c254839692a7 0x34032851c8953 0xe1424f860b03ca 0x22c40f9868d17c6) (w 0x6c446d877b05fa 0x1d6c373866b0e02 0x87c26c872d0c8e 0x59c333400d8442))) (q (q (w 0x6c42c140658802 0x864032800c8b07 0x118c3f9400d935e 0x144c3734463893e) (w 0x2c1c36545138d1a 0x1d6c33580f90a26 0x235458345138c8e 0x1034289460b82ba)) (q (w 0x1541ea84d908c6 0x2f1a006c9af001a 0x3c435e446389b2 0x123c30087d71516) (w 0x88449d837516e2 0x1f5c5008b070446 0x144e24f848f0c02 0x1fce33a812f0d65)))))) (q (q (q (q (q (w 0x1f5c5838a190a26 0x34231848f0c02 0x6c44884513935e 0x1b4433b86b511ab) (w 0x18043eb8b070a26 0x87c2318a19091e 0x23543464513935e 0x26bc26c86e70d96)) (q (w 0x3428980e90c16 0x38c4e089fa8c17 0x26bc0d8819c9223 0x1144078891100ba) (w 0x1f5c50084d1089a 0x20344de85131256 0x18043e1849f0bfe 0x182c24786090a5a))) (q (q (w 0x17fc4068b51001a 0x127c289860b091e 0x26bc10c8064801b 0x3c408406588c6) (w 0x267c132830d1516 0x1f0c3eb89bd11a6 0x180440687f70a5a 0x11f41c185ff0c12)) (q (w 0x1c446c8925091e 0xc1423180650136 0x3e2006c00d093e 0x191c396861b00e6) (w 0x2d7446340658eb6 0x3447e406580ca 0x2174364400d893e 0x1a2c30087d70966)))) (q (q (q (w 0x343c98a19091e 0x1242c3407389b2 0x93c1de81410202 0x20342cb892b09a2) (w 0x127c24785ff0c12 0x3e64b183750706 0x3e412781410bd1 0x18242cb805507aa)) (q (w 0x203426886010fae 0x1cc247849f0bfe 0x1d5c32289af021a 0x136400687930e56) (w 0x1ce200878e801b 0x343ca84d90f32 0x584007830c801b 0x1fdc46c88d308fa))) (q (q (w 0x123c30087c30c12 0x38c4a940f980e2 0xb6c34641018952 0x188408b874082c3) (w 0x22d208bc6ad037a 0x10043714451873e 0x12ce20d89068803 0x63a289c41b0c59)) (q (w 0x182e03385e9830e 0x118a1cfc39f10d9 0x1ec40bc4463881a 0x1ab2310c79f0b26) (w 0xa0c51b48119292 0x188e08686228507 0x25a2098c1f10261 0x122c2244017802e))))) (q (q (q (q (w 0x1d2628087488893 0x1246cc09711b1 0x140445e4005808a 0x22f604b8922808b) (w 0x12a217bc48705ed 0xe8c16044a9893e 0x1600880048583 0xbda008c0970a4d)) (q (w 0x12f416042f7894e 0x7ec0fc86728583 0x149e5928462894f 0x13343c68b630515) (w 0x149c2318481090e 0xa2c53d8b7688c7 0x11840068487099a 0x1204243878d036a))) (q (q (w 0x121c3718461001a 0x149e230800d012e 0x2632309c6130515 0x13640da8613012a) (w 0x2562938463099a 0x22b4309c0e90d19 0x149c20886ad0362 0x2d9204ac463012a)) (q (w 0x12cc04a48ad83ea 0x64629381910967 0xf5429384b10201 0x135430087c300aa) (w 0x123c07885ff101a 0x267c4e384630902 0x18043e186090a5a 0x4062408463091e)))) (q (q (q (w 0x19da47ec0e908c5 0x273a491c21f115e 0x40402e819b0f3e 0x64447e84b31246) (w 0x120424786090b2e 0x1b8a04ac527012a 0x12ce04b8191890e 0x254e373819109b1)) (q (w 0x5824adc47b1379 0x86447e852709b2 0x1b2a0b0c0950966 0x1a34038812f0c42) (w 0x25423184d90dce 0x254259816111fa 0x18344ad80f882c3 0x9943fb85ff101a))) (q (q (w 0x26c18286010f86 0x18242968071133e 0x12ce2318481091e 0x1c020b0c40d02c1) (w 0x88410f86d10966 0x254a259c161012a 0x149e04a8401012a 0x134428c844d02ed)) (q (w 0x160440688bf136e 0x12ac2ed81850aea 0x1c04323875b0fde 0x1364259816108c6) (w 0x4020b0c527012e 0x149c038816101d2 0xeca080c4630966 0xff42cd416189b2)))))))) (q (q (q (q (q (q (q (w 0x1b9c0d9810102c2 0x58626c878d0cd6 0x5de01083511075 0x29a1d9c3911669) (w 0x10941df88bf05fa 0x13442698457054e 0xa2c1a08604814f 0x1b8c0b084cd164e)) (q (w 0x121c3c68161090e 0x141c526416182c2 0x215c205865a854f 0x62c0b086610cd6) (w 0x11361fc876c884b 0x2d3c43f87cf0edd 0x92c24384250076 0x10960c58161099a))) (q (q (w 0x199a211c2bd0845 0x1f3c3b54463884a 0x118c212818b02c2 0x193c5878604884b) (w 0x62c0b086610cd6 0xdb42264463884a 0x1dac243803b089b 0x1f3c266824b0d46)) (q (w 0x62c0b08463084a 0x1dbc43086ac8967 0x58421284630966 0x6cc33544258316) (w 0xac2212c425036a 0x193a231c3a7072a 0x198419a89771502 0x12ce329809709b2)))) (q (q (q (w 0x12cc4bb88670c9d 0x59401d44b3884a 0x1b720b2c34106a6 0x1db20b0c42502c2) (w 0xec351841110fe 0x25c26c84cd0496 0x133401d876b089a 0x58404b84d90496)) (q (w 0x21fc11d41618966 0x133412581910076 0x26bc28387d48323 0x25c266824b0076) (w 0x109425981610322 0x10940b2886682c3 0x58425984cd0496 0x202a0c8c62502c3))) (q (q (w 0x6f4055844d82c2 0x4043c9866b0322 0x228a0c8c1610ede 0x6443c644b3887e) (w 0x238c386419182c2 0x2aa1a8c3510042 0x5841a54527837a 0x19603287928697)) (q (w 0x2a3c41080d31255 0x1ef42ca8a0d01da 0xaf404b8a0b070e 0x189c46384b706ee) (w 0x191c396889f0c36 0x1e6424f86e70eb6 0x34e21281610d5a 0x213c380804710a1))))) (q (q (q (q (w 0x191c35680d30d1a 0x19ac01d83d50eb6 0x1e6404b84cd0496 0x11e21281610dce) (w 0xd44069cbc70f25 0x1334125803b0432 0x19ac21286e7012e 0xf5403240ed82c2)) (q (w 0x1334125866b0076 0x1e6421286e7012e 0x19ac076852702c2 0x11e226804702c2) (w 0x1961cd850104e9 0x2b32076c1611021 0x3b413ac7930a02 0x19ac01d80470736))) (q (q (w 0x1b9c04b84cd0496 0xd2c0c8842502c2 0xd2e0b08bc681db 0x25c01d834700c9) (w 0xd2c3c940658dce 0x1334125806506a3 0x6440b0866b084a 0x4641a84047808e)) (q (w 0x6f40238021157a 0x92c01d834701da 0x10943738097099a 0x11e0b0866b0322) (w 0x1b2c01081750229 0x19ac45d81070d5a 0x1b9c1a58793008e 0x11e2268161084a)))) (q (q (q (w 0x133414081010e69 0x1a8c20e876c80cb 0x1a8a076c4d90e6e 0x1e2c08081158822) (w 0x11a076c0ed090e 0x2edc351411981d2 0x240c145419189b2 0x121c3718507036a)) (q (w 0x3b607684cd0322 0x136439b840f0ed9 0x1b7408086e48323 0x644032833b10d6) (w 0x1f2436e406581da 0x121c48a41918a0e 0x3b4032819109b2 0x11c26c815080cb))) (q (q (w 0x121c4be40ed80ca 0x196032804701da 0x25c54c858f0ac5 0x25c26c845481db) (w 0xbbc22082ce8323 0x92c48980248503 0xfe43b68097099a 0xa2e04b84d90d46)) (q (w 0x1daa167c1571085 0x25c26c81910516 0x6d440e406580ca 0x82444841918136) (w 0xd2e0f988f68517 0x1aa21a8c4330b4d 0xff43c5850714c6 0xfe439f4377881e)))))) (q (q (q (q (q (w 0x1a740df873d054e 0x1fc403282a786ee 0xe1e07a877486ef 0x26c07a8a810d4d) (w 0xdde3f88377008e 0x2a62212c44108e1 0x56c30d85230fee 0xa9c197443390ba)) (q (w 0x1941bb87f1099a 0x26c0df8b1280cb 0x9604b8024854f 0xcbe20184050d39) (w 0xcbc354841d0e79 0xd8c02f842286ef 0x1f6c463885901aa 0x1ec43eb81db1256))) (q (q (w 0x16442c98581101a 0x61410f8097093e 0xd2e0da834a81ab 0x127c2c889bb01a9) (w 0x3560748185012e 0x210a032c0651015 0x41c30d87f71532 0x2e9a211c22110ba)) (q (w 0x38c219444d83ee 0x10ce0838b5502a6 0xef4030806f0ac9 0x24ac268884710ba) (w 0x160440687c30fae 0x1be24f85910b26 0x50409d80e109a1 0x6c444640e18b0e)))) (q (q (q (w 0xdd417f81e48277 0x14b44d580a0877b 0x10ec21782a888ab 0x25b45808586885f) (w 0x10bc1df887c8ac7 0x54c29d853f0ba2 0x3d412780e301e2 0x2b543b643bf893e)) (q (w 0x159604d8a80885f 0x1e7a2cdc74901a5 0x1fba2edc10714f2 0x176a310c2fd0eba) (w 0x1d6402a45db843e 0x7cc0f886728c4f 0x19d40fb86b283e3 0x104435741f183e2))) (q (q (w 0x248447f89ae8ca7 0x824349470d80ca 0x104434a47358ce2 0x22fc09084d08eb3) (w 0x15543078581101a 0x4860c2849f012e 0x133426c80f50b7d 0xcf4386804702a2)) (q (w 0x1c3409b860500ca 0x13341258025008e 0x266434a41518e1a 0x1a9c1ff87808b7f) (w 0x1f3e07a80468ebb 0x1c3402380f50eb9 0x1c3443481508e1b 0xfe43c0415180ca))))) (q (q (q (q (w 0xc4c13982b08e1b 0x15dc045832c84e7 0x16ec2cb80f1002e 0xffc42e860f0c36) (w 0x1c0457b805702b2 0xa2410f82230442 0xbf4023849f00ca 0x13340a8826f0ef6)) (q (w 0xcb64dc81e48627 0x27428e8271108d 0x16ec2da8577011a 0x24f2405c60f0c2a) (w 0x5c40584371416 0x3c450680e30a46 0x1cb40328289008e 0x1dec24f875b0c8e))) (q (q (w 0x5e266815104de 0x231c1dd83eb00dd 0x164c40687d71256 0x1cb41ff80170b22) (w 0x11c074877b0c8e 0x1c04266815104de 0x11c074853500ae 0x27ca00bc31302a2)) (q (w 0xbf40ee811f1372 0xbdc1c1891080af 0x6245908061014e 0x17542f78057016a) (w 0xeec28c853f0aae 0x14b42da892b01c6 0x18540ad8581101a 0x2d540a9860f0c36)))) (q (q (q (w 0x1c04365821f10ba 0x1a340cc81f30412 0x5c35681b115ee 0x127c3ad86470e5a) (w 0xbf402383d50202 0x13340a8826f0ef6 0x1ab200bc1510f32 0x8643c683ff0912)) (q (w 0xbfc196405782a2 0x165c1df851906ea 0x21745aa81530c36 0x1d6c323872d008e) (w 0x1b2a030c49f02a2 0x1ab40d880611646 0x1e4c3c6848707fe 0xc6c0a8876f0202))) (q (q (w 0x1dbc3cc801700ae 0x1134380401782a2 0x15e0a88219043e 0x15c0fb802f0265) (w 0x87c38080e90d1a 0x1c448b86cb02ea 0xee435681010f26 0x1d6c3238047012e)) (q (w 0x214202bc1510e5a 0x1d3453a406182a2 0x1d6c323872d0b26 0x11c038809702a2) (w 0x158c46687da80df 0x18407180f10e02 0x3a4346806f049e 0x245c24f878d00ae))))))) (q (q (q (q (q (q (w 0x11c04b83b900e2 0x544396875b0c8e 0x1dbc3cc80170dce 0x544313401782a2) (w 0x5e0a8876f002e 0x148c30d87f70ca9 0x38c07881530a8e 0x3c4234057849e)) (q (w 0x206c309406191a6 0x194037c343008e 0x184a053c151002e 0x10ca099c8b10412) (w 0x4bc309415b8846 0x56c365821f0e02 0x1d6c3cc80a70dce 0x544023872d0c8e))) (q (q (w 0x203450a83e084df 0x4bc38087e30aea 0x1e4c34682f5073a 0x5c1a1841101d2) (w 0x56c365809700ca 0x1d6c3cc80a70dce 0x544023872d0c8e 0x2104090401784de)) (q (w 0x191c0ad81570a32 0x1d6c06a824f0e5a 0x3c4070804702a2 0x3540c2824f01c6) (w 0x3a4346812f0e02 0x25c24f826f002e 0x29c373815b0d96 0x1cb4323875b0f32)))) (q (q (q (w 0x5445e88151008e 0x1d243134017808e 0x5c08c868d041a 0x5443b781010f26) (w 0x2e340f185a0814f 0x1c04074868d03f6 0x14040238219043e 0x5c0a881010f26)) (q (w 0x1ab443886ca81c3 0x48637388bb020e 0x12a426983b513cd 0x15f41d1880d0a56) (w 0x3a4469868d0aea 0x140417a80e10242 0x25c09a807107aa 0x133412580a70dce))) (q (q (w 0x1d6c3968065008e 0x1dbc0808793002e 0x22c4408404782a2 0x5440378046814f) (w 0x176c13a406f80ca 0x7ec10787010d96 0x194023801702a2 0x1a3403786e70b36)) (q (w 0x12c418281190cbe 0x11e00b8151008e 0x54402387cf0f09 0x1a12032c3fb008f) (w 0x2f6a037c6f903e6 0x19433340e187f6 0x1204308885c80cb 0x486010886e8233))))) (q (q (q (q (w 0x198209ac4150d5d 0x1334125803b00aa 0xc320a8c0470902 0x78c5f4426f926e) (w 0x19d428081fb171a 0x103402342758dca 0xbfe0c288d885ef 0x382186c7b50d1d)) (q (w 0x10543d086a90a4e 0x196023806507f6 0x23042648b8d10d9 0xdd450440e1894e) (w 0x1a4c25986708627 0xee6355832d8a02 0x140433a84b30d65 0x4860e381208777))) (q (q (w 0x18721dfc3ed118d 0xeec37243eb830a 0x140421f80e08777 0x38444e867281c3) (w 0x140437b44238a02 0xeb607183ac8867 0x14221bc8b10d5d 0xe8c2194051803e)) (q (w 0x12041d684d08867 0x3a434543ad808e 0x15408088b3025e 0x10fe0fa80470902) (w 0x7d43648b950d55 0x154080843f008a 0x120424786090b2e 0x10ac1dc4045808e)))) (q (q (q (w 0x40409280e90776 0x123c30487f700aa 0xee602280470902 0x1b2435580fb11a5) (w 0x2274436442b8dca 0x10fe28084c71696 0x19ec31587e90ce9 0x1404074889d0cfe)) (q (w 0x1fdc02283b90856 0x154080848f0c12 0x148a226c0470902 0x1acc31786b904aa) (w 0x1354127815901c6 0x20340788a0d089a 0x18243fb85970bfe 0x1140238481091e))) (q (q (w 0x168c19642558772 0x3a421582550d2a 0x15408080450772 0x120424786090fee) (w 0x22cc3454045808e 0x82c074810f0746 0x19da12ac4b10136 0x19ca196c4b111e2)) (q (w 0x12c419689d711e2 0xcb44788670865b 0xcb6258809b01d2 0x1fbc33b84330dfd) (w 0x49412a80e90776 0x4041828045065a 0x18243fb859700aa 0x1160238481091e)))))) (q (q (q (q (q (w 0x120425485c509a5 0xcb628c89b904ab 0x93c0a9804901c6 0x19143ab86c9115a) (w 0x1444074843f0e56 0x1541ea810103ea 0x18242cb85ff101a 0x120424786010f86)) (q (w 0x7d602284b1008e 0x49407480e1100d 0x11c24080550202 0x1b2432a884281c3) (w 0x1cac32287570dca 0x123c30487f70202 0x49611080470902 0x49421185a304e9))) (q (q (w 0x1fdc02a81010432 0x11c240848f0c12 0x49607480e103ea 0x1b2432a81530a45) (w 0x40439586450dca 0x120424786090fee 0x10f42ac4275808e 0x19d412a8b8d00ba)) (q (w 0x12c41ea86310daa 0x9521dcc50109aa 0xee40388265133e 0x38c13a842302a6) (w 0x49426a824f0092 0x26c0fa80e101d2 0x203402a83d5060a 0x182429685970bfe)))) (q (q (q (w 0x120424786010f86 0x952070c4b1008e 0x83426881410616 0x191437f868b0956) (w 0x12c430087c30e56 0x123c2ff880d09aa 0xb72092c0490902 0x22cc35a862f0956)) (q (w 0x9520fac4d5139e 0x66a13ac4d5138e 0xe2c4fe419b841a 0x9d44dc82a1054a) (w 0x18043e185190b8e 0x7d40a984d50962 0x12407183d5024a 0x1542ff880d021a))) (q (q (w 0x3a4491824f0202 0x18242cb80e1008a 0x4960238481091e 0x267c315805d0335) (w 0x182429680e9024a 0x1140238481091e 0x234c08386b4808b 0x1bfc33b86d10866)) (q (w 0x50401f8254824b 0x134431886d50092 0x1fbc07184d5049e 0x3a4092821f0956) (w 0x40425880e1008a 0x17fc406805507aa 0x1f0c30487f70b2e 0x11c240848f0c02))))) (q (q (q (q (w 0x14b450589fa807f 0x3c411082230f86 0x123c30087d70c12 0xc3449d838306ea) (w 0x11c240803f01d2 0x32c01789b4808b 0x1054338869303c6 0x62c0f8804500ba)) (q (w 0x864186893b06de 0x26f4023803f01d2 0x17fc406830d093e 0xfc0238481091e) (w 0x3fc091404581d2 0x284423801281c3 0xa400280010012 0x102422b400981c2))) (q (q (w 0x171426780090546 0x14b42ff880d0952 0x18043e186090ade 0x21042988481091e) (w 0x14644dc80350bda 0x404324872f0d5e 0x120401f805507aa 0x88c0eb80e9008e)) (q (w 0x11412680f10442 0x123c30087d710ba 0x2602280470902 0xd64de849f0ebd) (w 0x4c2022ca0b0d79 0xe0c214804502ea 0xc3449d88c706ea 0x3430087d701e2)))) (q (q (q (w 0xd400482210446 0x123c2ff880d007e 0x3607480470902 0x89c0068119008d) (w 0xfc01a8009021a 0x120424785ff101a 0x1fca004c219008e 0x1ffc469400d80e2)) (q (w 0x211c28d87f3008b 0x174426789c905fa 0x27ec421853b0842 0x3c400689c7133e) (w 0x14b43fb805507aa 0xfc01a87c30c12 0x88411185ff101a 0xe0c1ba849f0012))) (q (q (w 0x18043eb88c71276 0x3860238481091e 0x1c431886d5151d 0x38455580f113f6) (w 0x14b449d83750706 0x18043eb87c30c12 0x17fc406803f006a 0x88c0238481091e)) (q (w 0x210a070c0090442 0x1c4306826f008a 0x1fdc32486e90e5e 0xd430087c30c12) (w 0x123c2ff880d007e 0x38408cc0470902 0x46450c82210012 0x2602382210012))))))))) (q (q (q (q (q (q (q (q (w 0x1084098885d0d79 0xdd41c184290282 0x127c49d88c709a2 0x17fc40686010fae) (w 0x38c1278049029e 0x123c30485970012 0x65a070c0470902 0x54c13a805d04d2)) (q (w 0xf5408683f50d9a 0x203430087c300aa 0x38c12780490bfe 0x38434781f30c92) (w 0x18242cb800901d2 0xfc0238481091e 0x1abc506832c8247 0x384324872f0246))) (q (q (w 0x18043e1805507aa 0x17fc406803f006a 0x38c074824f0092 0x123c30485970012) (w 0x151a070c0470902 0x1c400686310daa 0xe0c0a0842113f6 0x24ec46384d106ea)) (q (w 0x1f5c3e1852d093e 0x203401f80350c02 0x3a412780490bfe 0x18242cb800901c6) (w 0x3840238481091e 0x54c25483ac801b 0x1cbc08c807102aa 0x38400686490dd2)))) (q (q (q (w 0x24127804901d2 0x165c02a83d50202 0xd430087c30c12 0x123c2ff880d007e) (w 0x204a004c0470902 0x203401a86010fae 0x88c240848f0bfe 0xdd437786330442)) (q (w 0x1c0c023893b0706 0x3601f8009043e 0x161c0b186370ae5 0x504210841510ba) (w 0x231c26883750706 0x1f5c080849f1276 0x203401f80350c02 0x38c12780490bfe))) (q (q (w 0x123c3048597001a 0xcb2070c0470902 0x1cbc25584d10282 0x1541ea86490e06) (w 0xfc01a86010f86 0x12400485ff101a 0x3407180e9049e 0x120424786090b2e)) (q (w 0x18a004c0e1008e 0xe0c195400d8946 0x1262788882807f 0x1561de89cd1041) (w 0x220a031c0490e49 0x38636286c31692 0x77a080c4850b81 0x864464811983e6))))) (q (q (q (q (w 0x1dec54f86a48247 0x50621d84ba8263 0x1dea0b1cb411789 0x1cc20cbc7850ff2) (w 0x18e396872700c6 0x524232829105cd 0x524400419b8066 0x1c01440338066)) (q (w 0xc7a0f8c12b0252 0x211c14683c1013a 0x16b40cd80331446 0xa429785310b32) (w 0x4a42328007056e 0x15bc2da853d0256 0x186c30a86170b76 0x52417e84350c1e))) (q (q (w 0xa3401940078286 0x16ec2f8831d08ca 0x7c41e085670ad2 0x148429985ab0ba2) (w 0x50c0a482a90a2e 0xe0c15d83088053 0x15bc07f81288067 0x2a4434641f58c36)) (q (w 0x3a410c8b6503e6 0x5061c181408443 0x48a111c943091d 0x2ea091c22101d2) (w 0x145453640bb86d6 0x2d1c2474221890a 0x32212ac7d71006 0x2cd4064c3a1005a)))) (q (q (q (w 0x1ab213ac45b0082 0x26e402a428d9492 0x7c202ac4a5023e 0x14c402a812b0066) (w 0x186c2b780f10a32 0x129425a86150b6a 0x6c4588845c8067 0x65c0b184f51022)) (q (w 0xf54095c31b1106 0x1460b6805083e3 0xb41f483590c4a 0x2cd402082ef0742) (w 0x1edc22d83c90f1a 0x2d043c984e109be 0x574019416d87aa 0x1dec17e816d086a))) (q (q (w 0xc1404d86cb03e2 0x1d6c323872d0012 0x240954033817e 0xf2413a412b87aa) (w 0x1e4c27084df0f6e 0xa320b6c3d51682 0x824095816d1292 0x1c04004809b0066)) (q (w 0x20a2019c61317a2 0x4ae48f84e1064e 0x86c10c8a910065 0xce0918701043a) (w 0x6b40f8c09b0131 0x2a443cd42758792 0xce10c80330012 0xfc146c0f11041)))))) (q (q (q (q (q (w 0x1f5c00682919516 0x2aac14642a18c02 0x137c1e4891c851b 0x402151c4f509c2) (w 0x13841da82a59356 0x48e0918ab0856f 0xaee16a8a6d0e95 0xac4352802d00a1)) (q (w 0xa044da42dd806e 0xa340d882670d26 0x27413181a7108e 0xb7408082210116) (w 0x402146c00d05f6 0xa34342867106f2 0xaec20a85f306b2 0x283c25b836f0706))) (q (q (w 0x16ec3e187d7179e 0x2eb424785ff0c02 0x220c27087b7076a 0xc1404d84f50546) (w 0xa363d084a5091a 0x1a9a111c0f50445 0x12dc1bd84150912 0x129411186010fae)) (q (w 0x48c10d821d051a 0x1ac2091c0330432 0x48c00484150912 0x1f42019c2190066) (w 0x6d451d41238742 0x11b422086ca8447 0xf92146c14f02b2 0x1f9a16ec2ef0742)))) (q (q (q (w 0x1a9434984850872 0x1a7c34d82a085cf 0xacc410430b8a26 0x1cb4323875b166a) (w 0x18340228846861b 0x186c30a87f70b6a 0x2cac3c2431f80e2 0xa3c13f43278dce)) (q (w 0x15745bc427f87ee 0x1b8c07486750742 0x1b9c27887b71326 0x1d62147c0330432) (w 0x1b9c019821916e6 0xa3e019828f0dca 0x19d401680511231 0x264c13e86d701d2))) (q (q (w 0x1b7c1da82210dc6 0x220c270803705f6 0x86427a82a30f6e 0x1b42110c28f0066) (w 0x1004147432b825e 0x88601982210dca 0x35e06b80d90201 0x2dfa06cc4f514c5)) (q (w 0xa3e143809b0046 0x58c06c84f51106 0x144350416387aa 0xbbc01685f306b2) (w 0x2cd40f8868d0546 0x1edc182824b0136 0x13d427083c91106 0x11243fd86a883e3))))) (q (q (q (q (w 0x2d4c46985750b76 0xed418282770502 0x26c06c802309c2 0x7c427a8883050e) (w 0x884492836f070a 0x1a7213bc2190066 0x36401182770fe2 0x13d444182870136)) (q (w 0x24941b7838503e2 0x9de10c80330442 0x9dc33888790cf9 0x7c406c80230562) (w 0xbf4492836f070a 0x1edc441828702c6 0x864004809b09ea 0x58e11080710066))) (q (q (w 0x1e2c4768a570891 0x9de0df8b0b0e7e 0xd3c40c813909ed 0x9dc35584170e7e) (w 0x24941b783750706 0x13843bc83b501a2 0x58c3c984f10092 0x88403880330432)) (q (w 0x18540718a5c82c7 0x18342be87bd0a56 0xe0c1ba807108fa 0x12841f54277924a) (w 0x2413b85411042 0xe0c1ba80f1012e 0x1ebc2a780d1124a 0x4e422e432d80e2)))) (q (q (q (w 0x191c3ad8461065a 0xe841f0432d8442 0xa42175c2eb0c26 0x542c442918c2a) (w 0x179c3f7822907ee 0x25c00482910f7a 0xf8414b8852802b 0x173c05c8369042e)) (q (w 0x5410e870103be 0xd6c1e1813904f6 0x8641258b3508ba 0x118411080330962) (w 0x434225875b0c8e 0x1d0419c82eb0f1a 0x561e38163065a 0x5205cc00d0521))) (q (q (w 0x65c3bd800900c6 0x202200ac21907aa 0x92c019809b03aa 0x6fc5884015802a) (w 0x65e207873880c7 0x1a9210bc1bf1616 0x5402482170822 0x1fba00ac1630432)) (q (w 0x242a082910f7a 0x1ebc2de8448842f 0x1d0400f829c852f 0x85c09c8041052e) (w 0xf241ee83db01a2 0x86427284df076a 0x1d6c078892506ea 0x884323872d02c6))))))) (q (q (q (q (q (q (w 0x1e3400a831b050e 0x77c0fb8b48852f 0xa5c35681d50b62 0x24125809b09be) (w 0xe1434680330432 0x34410b821b0e02 0x191c3ad80f100e2 0x58c49283750e5a)) (q (w 0x4e4230845d0442 0x1cb43ad80f1042e 0x24941ba80d10c8e 0xa214bc22102c6) (w 0x1e21a80071516 0x24941ba80f1042d 0x2f3c2a6899e8053 0xc2c642178636))) (q (q (w 0x1fbc4238229001e 0x1fdc3e1860b11a6 0xa415d85c30b7a 0x85c068831b0012) (w 0x992001c09700e2 0x8a604b826314b2 0xc09c846108b9 0x138426f83b50452)) (q (w 0x5417e829709e2 0x864182809b02c6 0xb5c15d40038442 0x191c3ad8290802b) (w 0x12d20b1c615001a 0x1f5c469826f07e2 0x182430087f70f86 0x8a646c848f08f6)))) (q (q (q (w 0x88403880970006 0x886490873c8007 0x4da148c42908e1 0x2dba14bc0330006) (w 0x18f43d586c502f6 0x9bc25a800f0852 0x1fdc3e187d711a6 0x182430086fb0d0e)) (q (w 0x11ec0c28383070a 0x26c46c8933091e 0x1d3c0388097060a 0x5ee59586410e4e) (w 0x298c14ec3ff0d4d 0x2cac1e882eb8f02 0xc14b817b064e 0x3c4534432d8066))) (q (q (w 0x1044353433981c6 0x5ec193821916e6 0xa5c595832d0066 0x1c446c40038006) (w 0x2e630a80b8852f 0xa040fb81e31659 0x1eac31e87970d9e 0x234c137800f04ce)) (q (w 0x180434887f70f86 0xdbc1c183850c12 0x1d8c3258933091e 0x1e2403880970e62) (w 0x107a0fbc0091656 0xa0619d8009168a 0x1e5c1eb84110d61 0x1c140fb879b0502))))) (q (q (q (q (w 0x1bac59587890432 0x1dfc00480030066 0x1e8a196c0030012 0x2dcc492836f0aba) (w 0x1e2438281f70f36 0x86401986eb1656 0x1a1b4c0090006 0x1a44051813f05fa)) (q (w 0xa41ba8383070a 0xda43cb80f1124a 0x1d8c325832d01a2 0x1c1459580970e62) (w 0x2400180330dd6 0x1dfc17e83ea800f 0x2e43cd87970502 0x1fbc0c287bd052e))) (q (q (w 0x1c252821b043a 0x25c59580710f12 0x192c3b186eb0e62 0xe00480330006) (w 0x13845a583cb0561 0xa620a8226800f 0x4da019c41b0d4d 0xf2c14f40a39142)) (q (w 0x89e20086e6827f 0x1df43c380490f31 0x86454887988503 0xa214fc0030dd2) (w 0x1ba414f80030432 0x139c09540298006 0x1a095c8a117a2 0x16cc158400793a2)))) (q (q (q (w 0xcb62748ab517b2 0x3d44c6820d000d 0x241a003c2191142 0x1c10c841b0912) (w 0x28a003c2190256 0x1e01480070432 0x1c8a051c20d0659 0x13a43db82b1087a)) (q (w 0xcb627588968257 0x1a121b4c20d070e 0x1c36f836901d2 0x14444c40078052) (w 0xe8401685f306b2 0xbec3db89f10f1e 0xc141518bbf006e 0xa63ca848d0636))) (q (q (w 0x24fa016c1190e05 0x146001821b0f86 0x1d7c3248219005a 0x3c4001868f0e5e) (w 0x26ac074810101ea 0xa7c41a860101ae 0x1c00182190dd2 0x184c5d28892805b)) (q (w 0xf2404c81ac8233 0x8645488118853f 0xda62758bd08233 0x46610c8a910232) (w 0x261a1b5c20d03bd 0x83419682190146 0x8341ab88928147 0x6c407a803286af)))))) (q (q (q (q (q (w 0xce10c808b034e 0x3d416b80510df5 0x4042bb826306d6 0x2f3c05180f10066) (w 0x35c2ff86010b76 0x2fc106832d091e 0x86408c84850636 0x16cc5a582b08067)) (q (w 0x13ac15b4051898e 0x86408c8033131a 0x18e031845c8067 0x130a045c1bf15c1) (w 0x16fa051c43d0756 0x1c01680330116 0x35e20686e48117 0x13ac2618993087a))) (q (q (w 0x13ac3db86e70746 0x40407486748203 0xb4019808b0432 0xb40198137000e) (w 0x10243c74007800e 0x234c1f7826e805b 0x182430087f70f86 0xc3cc8097091e)) (q (w 0xa02019c00700e2 0xc019848d01ea 0x11542e1408b8432 0x1d0c35784490032) (w 0x1e3c1d0855d01b2 0x15843c740d993e2 0x4660df8b0b0203 0xed406c87950ca6)))) (q (q (q (w 0x3a434787b709c2 0x1e1c00488f30432 0x1c4019808b01ea 0x24a2019c003000e) (w 0xfec3c0408b878e 0x9fc3c040d98f0a 0x15242ce80910142 0x5240a3851f0a4a)) (q (w 0x23842a088d3001e 0x178c3fb852d0f86 0x180423e8185030e 0x123c46c85ff0c12) (w 0x1e1439386410e9e 0x38c0038071012e 0x24600480f501e2 0x23640c282db0df1))) (q (q (w 0x244450877b0d0a 0x1c038821901d2 0x2645ea40918066 0x146a0a3c31b0136) (w 0x15d42be852b13ea 0x86c3f781850a7e 0x13841e481470e02 0x1d6c396878509d6)) (q (w 0x34410b80330432 0x1c4048809705fa 0x34607a80f1000e 0x17241c5835d0549) (w 0x99413789cd008a 0x18042bf87f70f86 0x34446c848f0c12 0xbf410b80e901ea))))) (q (q (q (q (w 0x864182809b0122 0x1c03880970006 0x346450891a8123 0x7ec0a3cb4d0561) (w 0x3444c68775027e 0x34627380e901ea 0x34209fc70d0f05 0x34601980910432)) (q (w 0xacc1d580051155 0x29bc0964005817e 0x130c00984290002 0xacc00283ab0142) (w 0x1d3c32080710562 0x51c10780e1020e 0x123445083cb131a 0x154c00484e709c2))) (q (q (w 0x1fbc2bd856d0afa 0x607a80f101d2 0x1a141d18063021d 0x93400087750256) (w 0x86c10e80e901ea 0xc1404d80d10e02 0x291424680070006 0x604882190066)) (q (w 0x43a002c0db17a9 0x614493836f14c6 0xc1404d80050e02 0x123400380710006) (w 0xc6c048803309ce 0x243a000c00105fa 0xc3ce8007912a 0x44bf80010012)))) (q (q (q (w 0xbfc38240138012 0xc3ce8691113a 0x24000878900e2 0x1e6c00986eb01d2) (w 0x4e07a80010012 0x1dfc009898f0f11 0x1e42009c0010012 0x1a42019c79707f2)) (q (w 0x3d4009406383f6 0x1d8410684ca8027 0xc3ce80e90d22 0x24607a80010012) (w 0x1c1426580e900c5 0x23642bf818506de 0xc000879d091e 0x18e03880970012))) (q (q (w 0x1e6c068c0f511e5 0x1bac009800300c6 0x18e00080090122 0x18c25e88b117f5) (w 0x1e6c001879d0026 0x25e2048c0010012 0x43ce8063097a 0x2404880130006)) (q (w 0x274c126819a8123 0x3d415c85af1086 0x23642bf826f008a 0xc3ce87630c96) (w 0x1c400480010e62 0x18043e186090fee 0x25c24786070a7a 0x4c03184290f36)))))))) (q (q (q (q (q (q (w 0x400480910dd6 0x24001801301a2 0x83418188928027 0x4004805280c7) (w 0x1c40c289268123 0x7ec1b786eb0e0a 0x34426284c3041a 0x2400180010f3a)) (q (w 0x51e048801305fa 0x1e2447f86210e89 0xc1404d80f5021e 0x438280130006) (w 0xca40fd84c10012 0xc3ce80630dd6 0x2434881470122 0x24400180d10002))) (q (q (w 0x151a000c0e90012 0x93c001c141001a 0x2d02009c5970fae 0xc3a031c6cb02ba) (w 0xac2048c03f001a 0x9542ca40d185ba 0x57421a824f0b26 0x93c0718090821f)) (q (w 0x1f4409183b2828f 0x164c3eb8bca8247 0x5263c9815f049e 0x5220afc46102d9) (w 0xa3459a41498002 0x134236416d849e 0x12d425b842906de 0x136c0b685930fae)))) (q (q (q (w 0x252c09182fb078a 0x12941b8815f0492 0x12940a484f50e02 0x245e882390e02) (w 0x13634683710002 0x8e415180c90561 0x52627087b70792 0xf1c52484150d49)) (q (w 0x1f441c880d082bf 0x57c0b6c94b01a3 0x1a920a4c09b0292 0x57e52487790836) (w 0x3220c3c8b10d55 0x5340af40c9855a 0x61a0a4c09b0292 0x10243c5414d881a))) (q (q (w 0x52427a814d0836 0x22c44a041499192 0x52607a8149029b 0x252c06483c50561) (w 0xadc124824102da 0x57e45886708193 0x61c0ab88b10615 0x66c27a80c88337)) (q (w 0x165c071824f02be 0x4242848f0c12 0x3d40a4814d082a 0x105421b404d809a) (w 0x1bfa026c04d0f32 0x48a064c6b5021e 0x10d446b414989ea 0x7840a4879302ba))))) (q (q (q (q (w 0x2c5c346877b078e 0x26c35681b11622 0x3d43c282090d96 0x1a340f98701094a) (w 0x1f441e7414d8002 0xdbc3c98b4102bf 0x1f5c25a84b7086a 0x1dec1e385f90b26)) (q (w 0x129407a87850012 0xc6c13a419b8002 0x824365814d0336 0x7cc38080f50f0a) (w 0xb7459a419b8d1a 0x1e1427a87b70336 0xc4a0cdc68d01ea 0x4b41868a6f04e2))) (q (q (w 0x15bc2da811f023a 0x1d6c30d861503ea 0x4b607f84390c8e 0x159c21383ff0215) (w 0x14c42f7811f01fa 0x129428c853f1042 0x3f6071843902b2 0x6241f982710595)) (q (w 0x16042f081d903ba 0x47409485670ad6 0x4b425c837501fa 0xacc21c80ff01c6) (w 0x191c396875b0012 0x1294021846102b2 0x5241e282b10002 0x3d43c2819b1296)))) (q (q (q (w 0x1c0410486cb029a 0x17e207ec68d03e6 0x3f43c984351482 0x1c0436584a5029a) (w 0x434681f30412 0xf1c0b684e081fb 0x3d437d806f09ea 0xf2404c406f83e6)) (q (w 0x1a940d884e1034e 0x26627a809b0f5a 0xf1c26d87b90d49 0x13d404c816d1296) (w 0x146402a81d88133 0x123c0a9847708ea 0x16d4401824f01c6 0x186c30a85810b2e))) (q (q (w 0x216c25280010c1e 0x1d3c39384a500ab 0x10c50180f50c82 0x1a9c0d88b1103c2) (w 0x3d403780990eea 0x10c02a406f81fa 0x1cac0d88b1103c2 0x43c32286ab0eae)) (q (w 0x10e00080c9094a 0x1de202ac40d1409 0x1bc02a810f0086 0x8240f980fd0002) (w 0x1bcc00186b48087 0x2742bb40558dde 0x54c2a389fb04c6 0x38c0068bcf1556)))))) (w 0x1be18d801501e2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46733606772761),(1,63140865311457343588993939417979928582),(2,140202095370392),(3,633902076238726140428395487257),(4,69824693149721),(6,208915598630997),(8,562995037357908004),(9,589438348051857381298065994126041144344582),(10,1540348728224424015),(11,138546988908609),(14,7969898764532966391953),(17,75264524615074624495222936),(18,9371954912322101698613),(20,347129889505237083075139647980880188334165),(22,138546787590185),(24,16980353181),(25,17047617662),(26,1720513604644421711),(29,1144037463540572278),(31,1711436585461522509),(32,11678236816),(33,2843682604327322926809412637767600520900608025),(34,8052879209406132567316154389045254),(35,8523808833),(36,1148554809278390462),(37,572025878663061589),(38,5172638445671313396842088020279321),(39,12349415569),(40,1153061709319487676),(41,17047683198),(42,63142102753858938755902719674592509958),(43,29231426665708743249229240135158213034115676184582),(45,123158725075040),(48,841892317212285217310381342725),(49,636376139939749049193256722481),(50,8523358232),(55,34714477776868437571816880353580462099267374653465),(57,138546787590257),(69,1148554809278390422),(71,136903694557337),(72,63140865380784101851885930578404687878),(74,815221359126421569),(75,974901),(81,1153060609002676381),(82,4464404833901908197396),(83,1116996073828581489),(85,1085478023464296601),(86,136903493230745),(91,123158724927584),(92,571695147906733516524789480485724849643526),(93,14966554779),(97,8154023897059201384501),(99,13423345728),(103,11585104753182225350687),(104,9445818456959444295825),(105,16644964472),(106,794795893228024235897945235481),(107,131953475919924),(108,16644833376),(109,1148535565274251415),(111,1507487),(112,631406850358223115970627158060),(118,8052418694804713302122335026855940),(124,20106966971053466642040220409735094278),(126,42374172871221942418511791963058176025),(128,138551887888497),(137,132503500562590),(138,116559507759188),(139,136349710483496),(140,77078319280965773117325425),(144,8892235966570518880409),(145,633900262407274883257673588856),(146,51180409844478224349779350863439167513),(147,1153058407294771353),(149,1148557009375469758),(151,12550774941),(152,77077913294945972004765736),(153,74960079316677344010706969),(154,138549740404857),(155,1008905276939993113),(157,117110136447133),(158,13208400238161615527983),(159,16107962464),(160,1711436583582408749),(163,517282369375238861697134510673914855890950),(168,1008922873286893592),(173,2576175528250072234376140119285766),(175,77380661380305079206904023),(176,1121466134257213464),(177,571715585030644291231707300642738917326873),(178,9372067505061565464729),(179,12752068761),(180,132503030833310),(181,3568225410830828503389053222119651370225238022),(183,132504104607902),(187,8892344063958369771673),(188,169328347815956),(189,67706487289302248801607705),(195,1080967276809551912),(200,136903560437785),(203,117661166870614),(207,959369537115234457),(212,616549756830074485911375749193),(213,104465953972377),(215,117110941851805),(225,139101174407337),(240,1148536114828918928),(241,986392784616775837),(242,4612235508165166907412),(245,1062955627482316973),(248,2843682612968197481434019947813175294305730585),(251,5152202513064347030171693317791769),(267,4353823461293957480455),(272,1121528813466730568),(273,1148554809278390453),(275,136351522365492),(276,37783396506494488251932692),(278,106115691405456),(279,109963243364404),(280,1274554979637575684),(281,12953575568),(282,1153058406758056109),(283,1148550409084141744),(284,17114300603),(285,16107601972),(286,16644964464),(289,140200551866512),(290,1148557009912299708),(291,140203840626879),(301,563016479579480093),(306,1531340431739609141),(308,1135008823070654504),(311,12544330952411214946324),(313,990911779286196425),(315,381137022431007978496899696703839513288720),(316,140754468634821),(321,136905372737735),(322,1638599),(323,1753287),(325,1121495824628785309),(327,75264524615081769306865689),(328,1153054009718079597),(331,544982287713189913),(333,972895181484925064),(334,123156577443936),(335,9408852910117939036312),(336,513166580796332100809089048007460717273094),(337,1148550411231674512),(339,136903493230617),(340,15053020595190753755202),(341,990894733969825940),(343,136903493329053),(344,1786060),(346,1153058408032272424),(349,12618536781615085559887),(351,136902688047257),(352,76473413595257497529589917),(353,1148557009912266936),(354,864776896872185881),(358,136902151209141),(359,119687825457325455005917190),(360,1121518367435964569),(367,16107118694),(368,16980123835),(371,64683877786017481995788328),(372,16644964454),(373,140754200297568),(377,9445818464105129156753),(379,8523751489),(384,10404346509172259651611),(391,517249969199395741771411336494911381028870),(392,4612235519707891253289),(399,983039544587026542780024561670),(401,963884682957062280),(402,136354475155552),(403,74961665768168691168092185),(405,810743051219058740),(406,1148557008301424797),(407,109962437992551),(411,102814874124332),(412,311984466351758802790975217670),(415,136355549806688),(421,1121513417754452125),(424,170159961016954812772403817338100926398492),(427,140754468380829),(435,1139547607875788957),(436,77682892889264569566371865),(438,1121528813467279513),(443,13423149169),(452,3434468581164875986866982012495876718248116228),(457,16980353237),(459,462804624541409830061243905413651257065492),(460,1153045213960839369),(463,1139534415615197212),(466,1008909682771492904),(471,14955539120820718521864715124718321670),(472,209460522156052),(475,106390158108042179981795401),(479,208915733127205),(488,1157565308677783648),(489,15237582626913455136821),(495,1153058408234295449),(499,9445746397715669582025),(524,13422764145),(530,9445818447612454764717),(534,170159961016922620890219972395906587910150),(535,16107864148),(537,1139543211976794269),(547,1148557009174143198),(548,12618036868861838139465),(551,3579060210200035606557),(552,16980386013),(553,16174743721),(556,1139547608412856473),(559,17047609518),(561,14832803997),(564,15237839337042702377063),(565,37783433377468488107073609),(575,139651399532665),(590,1153058407294894233),(607,9335061411529560170521),(619,1878047778421514265),(620,1121466134123159617),(622,1531289300422533193),(625,77380661411830275390292088),(630,1157564200911765568),(635,77380661308244735987097774),(636,8707705472689861009553),(647,5152346130130824023820918391767216),(653,1860053724232826930),(654,1787965337157812228),(660,292183169190877664491053121606),(661,3514709),(662,3547417),(667,77380661380305079072645321),(668,1878068122742308914),(669,14794640053176776130566),(671,15089787958356128956422),(673,3252501),(674,57828314142947229433182057222967091220),(677,972878684850552853),(680,3449113),(681,3514649),(682,208915598884977),(687,136904298897601),(690,136903560339481),(694,3481901),(695,3547437),(696,12885426217),(700,1878069770264944708),(703,1697907642758242324),(704,3383611),(705,815246651652546713),(707,2271823009066154195719340926566406),(709,9335016377732713349272),(711,14647012061241271173124),(715,3547457),(719,3449161),(720,9335169526511678734456),(722,14610298737421724516418),(723,2150173130585465956269840052797468),(724,1711437685778554909),(730,3449173),(731,187475122028636),(733,3383639),(742,1153058408837677096),(743,17114292378),(745,828757450534559880),(750,3514721),(751,102815948415129),(756,169328347611155),(757,139104932602025),(761,9408924968811891458193),(762,1157564209166024768),(763,4612235522459287830578),(764,1441187619047579689),(765,12953493677),(766,16980123829),(769,1697925785170124873),(770,16711876789),(773,169330495365139),(774,1387155418031472665),(777,1116978477548445721),(783,1157562001888378944),(785,16644636713),(797,12544168821175697711129),(832,119860458913820),(833,1121499123700441241),(863,9187469421996084478036),(877,905319193217540233),(888,1153058408301502617),(890,1139532208605397020),(891,9445872508950931677341),(896,12483231802),(912,105561640067136),(922,6973684503756694421532),(936,1535774205734699033),(938,1139547609352446145),(940,98967321714740),(942,15033761888),(946,105559962165273),(975,1441214007528112173),(976,1966201),(977,139651399876734),(978,1531274456545771593),(979,16711630906),(980,1153061708514181295),(981,567611759503682254963597924585465068961796),(983,69288544861289337764097563979617083398),(984,3416373),(985,3088693),(987,1153061707440677054),(989,208915598770235),(990,3449141),(991,1153060608667295957),(992,262470492037476332790507159556),(993,3416405),(994,169328750534692),(995,140204713123993),(996,140754199945385),(997,828759099802067089),(998,17181909173),(1000,9445818456959444811921),(1001,1153058408100200601),(1002,140754200207513),(1003,3416445),(1004,3121473),(1005,169328750534676),(1006,3121461),(1007,9187455939787927240776),(1008,140754468315293),(1009,169328750534697),(1010,169328347856941),(1011,563017031751745644),(1013,117110539198621),(1014,117110606307485),(1015,1387155418434150425),(1018,16106963017),(1019,3547445),(1022,117661166936150),(1025,3449209),(1026,1121498024120844312),(1030,3383679),(1031,11585253403306211369010),(1034,136903493353625),(1035,136903493329049),(1036,2676334455044181342687442379373408499481690137),(1038,14362804376),(1039,16711590036),(1040,2150158270771006118235229424582662),(1041,1121515618522562712),(1042,1153058408234655928),(1043,314473646569911886701293961296),(1044,140754200232117),(1045,977391630326628438),(1046,9482581286284998475860),(1047,8892235973168326844569),(1048,9445818456959310561481),(1049,85768752865345),(1051,1139547610023272601),(1052,279800140950518734896113156121),(1054,22885113974),(1055,106115221594285),(1057,14610172622886114893830),(1058,797230050293841964),(1059,1531271707766587412),(1060,1121506820281933977),(1061,208915598639155),(1062,106114751733918),(1066,13423050780),(1067,136903493492920),(1068,208915598639163),(1071,11342651528),(1072,117110136447129),(1073,14093884494344469569567),(1074,136904298659993),(1075,16711876777),(1077,136903694655657),(1081,963840147433627727),(1082,140199075192976),(1083,140204713124056),(1085,139104932602040),(1088,9445818456959310438553),(1089,1153061707440644286),(1090,14093884496544365551703),(1091,1153060607593291933),(1092,1153060607123529885),(1093,9445746396616225038537),(1095,131954818023527),(1096,136901815607465),(1101,1153060607593242781),(1102,1153060607928787101),(1104,1148557008301646014),(1106,1153058408301600921),(1107,102815948316816),(1108,136902151151789),(1111,139100369002653),(1112,12617949353),(1114,139103322218700),(1115,123158725009504),(1116,9445881516149381128361),(1118,544986138151395357),(1120,9445872500153832145069),(1121,16644374630),(1122,169882936098924),(1123,208915733127276),(1124,10469974044),(1125,905324691983769753),(1127,8892344074404938514625),(1128,25233973369),(1129,1387155418031357977),(1130,99517413531805),(1132,66524010659860),(1133,14429913241),(1134,1387141124380270633),(1135,17046642807),(1136,12544168821175362166809),(1138,1153058408905482393),(1139,140754200305817),(1140,1153058408234418329),(1141,1531274456545697812),(1142,1531271707766628372),(1143,12544222866020493402132),(1145,1157562001888608352),(1146,16107765872),(1148,1153058408100077721),(1149,1153058408100274329),(1151,136904298799273),(1152,136905372475576),(1153,1153058408905760952),(1154,9187347844597354856534),(1156,37783433354950489835978772),(1157,119988322805682997972582406),(1158,309521886043776930732528926745),(1159,1144000075715321881),(1168,136905372737737),(1170,563000536660877337),(1171,3394583760614417907732),(1174,1085478023464296593),(1175,140754602934459),(1176,131954818514988),(1177,563016480049242132),(1178,27918278774),(1180,1121498023382646808),(1184,123156577591392),(1186,17114341560),(1187,140200685936793),(1189,17114325136),(1190,13423149177),(1191,1148554809278390470),(1192,12618577332155284381778),(1194,10201538584),(1195,1148554809278431447),(1196,1531274456680013844),(1199,14021056788618216644628),(1200,140750441906345),(1203,2576145827663652890332513010057222),(1205,12953452713),(1212,16711647413),(1215,1144037459110666265),(1216,14093884482798926413883),(1218,16712081601),(1220,1135030259721707545),(1222,123155771826201),(1225,119860459110452),(1227,17181909185),(1229,119688341966159519812812806),(1230,119860459208768),(1231,153933305774087),(1232,102766959772414902783942681),(1233,123158724870185),(1234,16980582593),(1235,1008898679870128153),(1236,1153058405347754028),(1239,1966248),(1240,139104932995256),(1242,119860459012136),(1245,1860053724232704050),(1249,1387141124380237844),(1254,1531270608053706772),(1256,1157565308946219104),(1257,1157564200911765600),(1264,169328347783188),(1267,9445818456959444811977),(1270,1441214007528112169),(1277,3791507817615253956627998588333557120564887568),(1279,193520556802127),(1281,8264992624863697272860),(1285,25502392427),(1289,208915598368813),(1293,9445602263284059545757),(1294,140204444229816),(1295,5152177735525100379534804260659225),(1296,136901345779869),(1298,4612122914324446879769),(1299,16711589909),(1300,1387141124380139545),(1301,9445881507354026639573),(1302,9445818456959042101453),(1304,140754200232129),(1306,102816686710957),(1308,102761830983060319459549189),(1310,9482775008695316816056),(1311,9187343339352150769708),(1312,176480005865580),(1313,1715938536156971058),(1315,1121513417553027224),(1316,117659892261016),(1317,14429790361),(1318,1153058408905744568),(1319,1148554808674230453),(1321,140754200305877),(1325,35666780080896418228256788),(1327,139104932790465),(1328,140754200109209),(1329,17181909161),(1331,980563363679120083354257047618),(1336,16711884999),(1337,136902688022681),(1341,136903627710648),(1342,136903627808952),(1343,1008908575474925593),(1345,102763306790158905553362969),(1346,4612235510914080219156),(1347,119997251088368065889599494),(1349,208915598811243),(1353,4612231007312170688537),(1354,140754200207561),(1356,119997251088368065554096134),(1357,119309360898197),(1358,1148554809278111897),(1359,1148554810351853737),(1360,140204444623032),(1364,1121520015763841193),(1365,208915598762029),(1374,972870438916137096),(1375,176479736864788),(1378,1711537191580508205),(1380,117110136479901),(1381,114860497212369227316109332),(1383,954846687443263509),(1384,12544348967910376710164),(1385,37782326446701833007431700),(1388,95118292877370),(1390,1157562000948854848),(1391,1157562006384918640),(1392,140204713124024),(1394,9482747973347549380672),(1395,17047289982),(1396,1157562008532287552),(1397,1157562001888510016),(1398,1157562001754292288),(1399,6899875012220082593901),(1400,9187383873399676018840),(1402,17114292408),(1405,9187433411344698343468),(1406,114857140193218324866244716),(1410,16711688379),(1413,1148554809278275768),(1414,169882936098929),(1416,17114267823),(1418,1013431976647172250),(1419,99517144957015),(1420,37783433354947741056475161),(1421,9445877012549753766062),(1423,136905372475561),(1429,563003285439946777),(1431,1121528813467664568),(1432,9335174018563144925248),(1433,8032626513990533241755717719015430),(1434,136354073247864),(1436,12953542825),(1437,12544200348022960726041),(1438,1878069770264682516),(1440,9482743415871583944800),(1445,140754468577468),(1447,1966121),(1452,1143997876692328513),(1453,8302034751048126169245),(1459,138554572242985),(1460,98962891939877),(1463,72543814273084859612110960),(1466,1153060607123366045),(1467,13422698598),(1468,109963243216948),(1469,21542936694),(1470,229256563998828),(1472,1153027620096925880),(1474,1148541614467752134),(1475,1148554810352140472),(1476,207266330877997),(1480,117659287871532),(1481,13423149096),(1483,139651399532585),(1484,1008923972261961824),(1486,131955757604976),(1487,1638568),(1492,1121519464933490752),(1493,117660630048832),(1495,16107044905),(1500,77078171598920197260378198),(1502,1117016417478811768),(1505,136352864600105),(1508,136352864600167),(1510,93398817841267910732890232),(1511,1540348728224423943),(1512,1117015860943790105),(1517,13422764134),(1518,131956428709984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2097872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c0378a490e69 0x38c02a84a5096e 0x1f0c3eb8bcf049e 0x18042dd85970a5a) (w 0x121424785ff0c12 0x404d80430636 0x105410481f301fa 0x10e07e88c901fa)) (q (w 0x26241e384f501a1 0x156588877d03c2 0x2c5c02a80730f29 0x9a404d868f0f32) (w 0xb402680430d5e 0xb602680430f32 0xe92021c8910d49 0x10e021822301ea))) (q (q (w 0x1a943bc88ff032d 0x13624682230262 0x10d412787d915f9 0x1be3c1805582ba) (w 0x13450186a7153e 0x10e000804301ea 0x6a2026c1b51541 0x6d439f878b173a)) (q (w 0x2e440d440738636 0x1cc02a86c70d76 0xd3c104831b036a 0x402684f11052) (w 0x280a021c04312f2 0x3d4026804300de 0x10e016800112f2 0x13634282231319)))) (q (q (q (w 0x72447f81a90cf9 0x1344c686890916 0x10e01680430ce2 0x12942fc84391481) (w 0x1560f98238809b 0x1b12037c4f10f99 0x1c0451080f5009a 0x1bc246800100aa)) (q (w 0x20a41a78854809b 0x1344c6804d09e2 0x402021c02d0086 0x1abc54f879515e2) (w 0x10c01681b50136 0x1345508b66809b 0xb60168043036a 0x1b9a021c15701f1))) (q (q (w 0xdbc0af404d845e 0x1561e384f5124a 0x98439684d71269 0x1ff43bd406f812e) (w 0xbbc158405580aa 0xdbc1f183e9078a 0xc6c1ac84f5124a 0x134182809b00aa)) (q (w 0x165c3eb814680ab 0x1832039c6090c02 0x1fdc2da88e1008a 0x18542a782771086) (w 0x2443d781570c36 0x93c3ad86470f26 0x104c00080f101c6 0x123c0ab82a08133))))) (q (q (q (q (w 0x1d0439986390e7e 0x32600080e3049e 0x244068c31f1085 0x38c3ad879302ae) (w 0x24604b8071042e 0x1bc04b80990191 0x1d6c3d587928133 0x135c55f899f001e)) (q (w 0x1ec446985950aa2 0x1c42c98b3d0706 0x154026806f0132 0xbd41e383e6809b) (w 0x1294195405589ea 0x12d2037c6b30cea 0x53c001806f0522 0x165c3eb824f01c6))) (q (q (w 0x120c24786090c02 0x18c436a86e70dc6 0xa8a001c0010db2 0x90436184b515de) (w 0x180437c80570fae 0x11ec0c283750706 0x1a1414b8933091e 0x25c3bd863f0e96)) (q (w 0x4127814f00e2 0x1b2c2128b3480df 0x93c0a7875b00ae 0x13d44f383c505ea) (w 0xdd41c182290002 0x1bc10b892506de 0x1be02a8071012e 0x1cb4392883d108d)))) (q (q (q (w 0x25c02a806f04c2 0x13d429b406f80e2 0x1c0412081f08133 0x200c3f7836f091e) (w 0x164c2ca87b1167a 0xc038809700de 0xe02682f509ea 0x2b62026c0d70dcd)) (q (w 0x1b2c0b187bd0fde 0x93c3cf80e302ae 0x382037c72d0002 0x1eac1208105025e) (w 0x234c3f7803f0e02 0x1bc2c987b10fae 0x1d6c03883d50012 0x93a037c6470e5a))) (q (q (w 0x24639680010122 0x1ec43e180610f55 0x24941c180910b26 0x191c346879300de) (w 0x8a4038875b0e5a 0xc026809700e2 0x18600080728007 0x1b8c490840b0dad)) (q (w 0x253c147406f8d2a 0xc2788a630506 0x161c13e813c80e7 0x25c03882170d52) (w 0x9b407640918bca 0x242c2be852b11c2 0x20840468a870942 0x640aa80a11086)))))) (q (q (q (q (q (w 0x85c17e80570122 0xe0c1ba809700e2 0x3c4071824f124a 0x1a6a00cc54f0002) (w 0x18ea02bc7290816 0x6617e80190f86 0x2363a9840b0d3d 0x282a00cc0570032)) (q (w 0x5544218821063e 0x6438f87330d3a 0x412780e301e2 0x25c038821708c2) (w 0x15e492838306ea 0x90427089510359 0x1ec43f787a70123 0x15c2c885930b76))) (q (q (w 0x1bc04b807305fa 0xc2788a631242 0x1d6447f8b7880af 0xc3a037c6e30dca) (w 0x1e2c3bb815701a2 0x38c39487530c86 0x2862788a6280e7 0x3263bc89ed0d49)) (q (w 0x1cc064832f0031 0x24944a783750706 0x1bc0508289050a 0x1a7200cc001049e) (w 0x2062039c73f13da 0x26d2064c6ab02aa 0xf8c1e280c913da 0xe0c039834f1116)))) (q (q (q (w 0x64492836f06ea 0x13c4000824f01c6 0xc02b806f0142 0x36c0d64019805a) (w 0x1fbc3d382410092 0x26c00c85930f62 0xb4001805700de 0x3d40bd86e08007)) (q (w 0x1e9c2dd80908033 0x278408180110aea 0x1cec19e877505fa 0x124c0388097082e) (w 0x13bc5958a630d4e 0x4609b8019064e 0x183423e804511c1 0x2e442187bd0b6a))) (q (q (w 0x412780e302ae 0x2cac320874f0e4e 0x11f451c87aa8033 0x1f5c469860d007e) (w 0x642c987b10f86 0x1d3c320801116de 0x4dc59580710e4e 0xb4182809b0006)) (q (w 0xa4441877c8007 0x11840c287030482 0x101c3c7401189ea 0x9ec00f82988033) (w 0xed41e4831d0082 0x2564133836f07ca 0x1543be82fd108e 0x643a182f51172))))) (q (q (q (q (w 0x16ec295813509ea 0x4430685750afa 0x4603880970136 0x1e5400cc0430149) (w 0x1d7c32480010022 0x4603880970e5e 0x1d0c53184170d5d 0x443cc84f11242)) (q (w 0x408188388053 0x443cc81190d5e 0x262437480290f2a 0xe01680030d1e) (w 0x248433884170cf9 0x13a405387928023 0xc106835709ce 0xb61ab80028053))) (q (q (w 0x13a41068415030d 0xc014802d081a 0x23243e6868c8053 0xa4464868d09ce) (w 0x119c1f240298006 0x264c1e28447005b 0x1161d184c30146 0x114372822700de)) (q (w 0x4dc01486750006 0x13a402640458052 0xc014804509ce 0x62c3f781248053) (w 0xe8c01684c2808b 0xcb41e384470582 0x1f42016c3a30986 0xac4095894b078a)))) (q (q (q (w 0xe5a026c3a30146 0x146c02bc4ad095e 0x1de40c282fd00df 0x13439587570dfe) (w 0x1c404b84b1005a 0x255a016c89d07aa 0x54037404d8746 0x15f4295802c802b)) (q (w 0x227401480450aea 0x574052402d8006 0x1c400087010d6a 0x15c4078b14808b) (w 0x252c1f282f1166a 0xf5425888a1078e 0x1be396875b0746 0x47c08e836113f5))) (q (q (w 0x273402b81d903b6 0x1bc3bd82fd12b2 0x1d6c39680e301e2 0xf5425880010d96) (w 0xc042a2892680df 0x47429d855b0b96 0x61402b81d903b6 0x1b0c02bc0e301e2)) (q (w 0x431f874b0e4a 0xf5403880030962 0x15f429585750b02 0x52039c0290fde) (w 0x13403982fd04ca 0x14ac300848f00de 0x1ec42c085bb0aa6 0x1fbc0c285750afa))))))) (q (q (q (q (q (q (w 0x2274107802d008a 0x12c4182809b065a 0xa403880970006 0x298c008401587aa) (w 0x5434588c90d1a 0x1edc12384468023 0x8442218681078a 0x131c2618957000a)) (q (w 0xe7c0c5824b0136 0x4423088c90d1a 0x160148003002a 0x180404b848f17a1) (w 0x4653f87ef0f62 0x560fd824100a1 0x15d42c0807100ad 0x1d3c393857d0a56))) (q (q (w 0x43f780f50c82 0xb43f086c4805b 0x5400887a701ea 0x1401480030962) (w 0x2742002c005131a 0x643c2401181ea 0x4393874f0c82 0x4407a8071012e)) (q (w 0xa400284e709d6 0x90427140038006 0x4613c8298800b 0xa00cc94b0545) (w 0x1ac568400381d2 0x10412187a88053 0x1162f98018805b 0x141c53189210f45)))) (q (q (q (w 0x1e6c4bf80030012 0x2401980030012 0x38c00940338006 0x424786090c02) (w 0xc39887630c96 0x237c009c0330012 0x1a4445882090d9e 0xc004803301d2)) (q (w 0x10a427c8040809b 0x7dc25a8139047e 0x1b3c38287d70b0e 0x180403080e301e2) (w 0x4c23d8185029e 0x1c414b80a5091e 0x43402686eb012e 0x1cc43b1864b0002))) (q (q (w 0x2401980e90d22 0x105401940138006 0x2400180130d62 0x1e74457890e8027) (w 0x13600480030026 0x3d43c489d3000d 0xcc20d80030012 0x13435880130f3a)) (q (w 0x274a003c0090006 0x614382889d0086 0x3a446c80a50d22 0x1cc43b1864b0002) (w 0x1e2403880130f3a 0x1c375809701ea 0x600480030066 0x1472001c0bb09c1))))) (q (q (q (q (w 0x22e427b40078212 0x1db452687828013 0x13c4526401387a2 0x10e02f851c8067) (w 0x4ec3b7404d831e 0x163c02640518002 0x1e341cc8bc8809b 0x1e142668063000a)) (q (w 0x4a40a18842800b 0x186c2cb856f049e 0x41c21c8ac51532 0x4a419c824e80af) (w 0x15ec3de856d0b2a 0x191c266800500ae 0x43b7872d0eb6 0x14437381070872))) (q (q (w 0x163cc81d70d96 0x1c0425288c50f89 0x1b9c0838439000a 0x3d4365879900a2) (w 0xf1409140058d5a 0x34c27580190b42 0x43b784eb0f7e 0x10ba002c00517a2)) (q (w 0x140df8aa10002 0x445b801280a3 0x6fc550803310ae 0x4e07a800500a2) (w 0x1a8c028c4f114a5 0x1400989a70002 0x4e54a8b92800b 0x26202bcbb90edd)))) (q (q (q (w 0x1dbc02b8285177a 0x1f743ed40578636 0x14309406190b2 0x18e00082b5000b) (w 0x133403180f51059 0x6fc00940638002 0x1be0028063104a 0x4c03785650009)) (q (w 0x28f2009c00500c6 0x18c009881d037e 0x269c00281bf0136 0x16002801309e2) (w 0x2d41b283630641 0x4bc38084a503b6 0xe7400440138d1a 0x2f42004c2f50686))) (q (q (w 0x31202bc00100ae 0xa7c2704063817a 0xf141798b3480df 0x1bc00c87d109b6) (w 0x1a3402b8bd1073a 0x14000876f0136 0x2c343ed401981d2 0x1b40214057894a)) (q (w 0x1b9c39680570087 0x210c3cc87930266 0x191c09787010436 0x1be074868d0eb6) (w 0x76c127842d0969 0x1ef42c085950c2a 0x12943ed80610aea 0xbc0314073830a)))))) (q (q (q (q (q (w 0x1edc27083c9166a 0x16441c4824e805f 0x1b42c285810f7a 0x252c017406380e6) (w 0x76c05980c50056 0x614039805d00c6 0xe740978701094a 0x3c407a868d0f0a)) (q (w 0x1e4c03780e901c6 0x1e6409986e70032 0x1cb43ad8647000a 0x66000876f0d5a) (w 0x1dbc00c8b750c25 0x1f6a00cc0050002 0x10c3cc84a5179a 0x13d4380821b1086))) (q (q (w 0x3d43468785025e 0x1cb43ad864701d2 0x1ab400c81330dce 0x167c149402b800a) (w 0xa542aa87410c2a 0xc545ad826705c6 0x2e1419883c704f6 0x8c4009402f873a)) (q (w 0x1cb4323860f0b76 0x4bc3808185012e 0xd841a840138d1a 0x4c42c8a8b096a) (w 0x12941ea806303b6 0x1cc02f806d030a 0x4346812f0e02 0x4e323875b0e5a)))) (q (q (q (w 0x27c009802f0ef5 0x1294039805d013a 0x3c4346812f0e02 0xf545a080e901c6) (w 0x1cb43ad8647099a 0x4cc37380010ede 0x1e6400286ad0032 0x641b48bd10056)) (q (w 0x1dac1fe87368027 0x1a8c0df87691616 0x6607a80010026 0x2092015c4a50e01) (w 0x6fc40e81bf147a 0xbe00980190136 0x62021c4ef0925 0xbc4d3801300a2))) (q (q (w 0x25c5c4848e8027 0x1340828a988033 0x1360bf8236805f 0x1a5c35784a505cd) (w 0x1fac56481b1082a 0xc5c199894c80a3 0x6c4231808100a2 0x18e2b8869880a3)) (q (w 0x1c62036c20d0fd9 0x6cc33581af01ea 0x6d403680510f0a 0xc5c1a18bc280df) (w 0x6c435684630102 0x1bc03681b500a2 0x1bb2028c081033a 0x1b638d86b71426))))) (q (q (q (q (w 0x1b4a037caab14cd 0x1342039c03b012e 0x20611281d9028a 0xdcc15480f30a7d) (w 0x127c0c2808110c6 0x43374091812e 0x1c6204cc0470ee6 0xffc1fd869914c6)) (q (w 0x133438a83f909da 0x27e0c287e4813b 0x15d430783bf0319 0x1f0c3eb895e8143) (w 0x29621a84ba8147 0xe0437686830cf1 0x29e25a84bb094a 0x29c38e8a9d0e25))) (q (q (w 0x72c43240a7918e 0x2eac0d487108167 0x2bac37883410e2a 0x72c05385a90862) (w 0x2d6570871c814f 0x2d426687210075 0x16d430a80a70e36 0x19e4059871311de)) (q (w 0x207c0e5805d00f6 0x212403140a78e12 0x205c38740a7814e 0x12c57540a7814e) (w 0x13ec03640b395ba 0x289c47540b58e2e 0x185453d85b50e12 0xdec05980b50e22)))) (q (q (q (w 0x84c0da8aed15ba 0x1c3a059c71709f6 0x85410980b3055e 0x1b4a059c71709f6) (w 0xa9c05ac02512f2 0x2ba405a40b989de 0x2d6575871709de 0x23743de861500d9)) (q (w 0x2e434c89790da6 0x1bb435b8aeb15d2 0x1b6059871709f6 0x18a039c0a700e5) (w 0x18e063834910ce 0x1c5c2778aeb004a 0x19e2059c6d315d2 0x2b7405a80eb03e6))) (q (q (w 0x13bc039865700da 0x2d60598ae90e2e 0x2b7405a834b0589 0x13bc039865700da) (w 0x1b60598ae90e2e 0xc5c1ca83a71339 0x185450580908167 0x15d43de8581101a)) (q (w 0x174030818f06fe 0x18d438587070166 0x288436986ed030a 0x24424888228123) (w 0x1cc56e8aed0cae 0x13bc5758025025e 0x2884369871715d2 0x195c56e82c500da)))))))) (q (q (q (q (q (q (q (w 0x2ba438b84ef00e6 0x96012871c80db 0xec57080a910ed 0x2463e686d280e7) (w 0x1c6a054c06d0925 0x15f42958a83013a 0x1c44389802511a6 0xd3c19e870f0cae)) (q (w 0x276054834906aa 0x40c04e84170e11 0x298c34c806d0122 0x13f427380248123) (w 0x1b60368090813b 0xd0c280839b1061 0x2a6206879a8123 0x244515879714a6))) (q (q (w 0x13ac05440918686 0xf5404889d309fa 0x2461a1839b04e6 0x972054cbaf0d55) (w 0x5bc12e40b38466 0x9c11980af0126 0x2961c080a4804f 0x1692057c09707a5)) (q (w 0x2d65558141001a 0xaf42d3835f0a35 0x25c42c8a0b096a 0x1f5c2ff84a5030a) (w 0x17c2f440b98c02 0x2ee208806c80bf 0x2f64cd82cf049d 0x17c05e80071531)))) (q (q (q (w 0x1e3fb859701e2 0x1e4202fc12f0df9 0x4c33340bd8472 0x5cc43a40c5891a) (w 0x3141aa808e818f 0x10a047c7910d52 0x3463c880c986aa 0x34e02380130f21)) (q (w 0x13fc27e82450075 0x36e2ef86a881af 0x17fc04b83070a35 0x61430087d7096e) (w 0x38630487f70fb6 0x21d2076c38d0561 0x69207cc1bd0f96 0x2da435440fd9296))) (q (q (w 0x40620d878c81ff 0x212455087f50e79 0x41620886a88207 0x1e4400086670206) (w 0x40e0da848d008e 0x1e2a084c4170e79 0x1e440da81031542 0x40e2468715008e)) (q (w 0x1cf2085c8570211 0x6d4085410f90ae 0x11c38a410b8d52 0x3ac33341198f22) (w 0x144344810b10c2 0xcf44d086668217 0x11ac3bb411d86aa 0x3ac3338341023f))))) (q (q (q (q (w 0x16d4302811d0e7a 0x24043c580a50c2a 0x1e3c36384a506fa 0x8040fe86fd0d12) (w 0x1dac08181e903fe 0x40e0da83d50216 0x261448484350f15 0x1e3c36384a5070a)) (q (w 0x7a410081fd0dfa 0x403582fd0e2a 0xd4c19d86670eee 0x1e2a085c1030f02) (w 0x141c3c88715012a 0x1c5204ac4f10a16 0x42c000868903fe 0x25447284970cce))) (q (q (w 0x2560818781036a 0x1dac2af80330231 0x12340818781012a 0x2560da8199036a) (w 0x10543c641039186 0x6c422987a08217 0x25604a878d0206 0x662081c4130f19)) (q (w 0x23a43bb411d83fe 0x1aa40bb873c8247 0x1f4a092c4150826 0x1ecc24741298396) (w 0x1b8c04b8b7a8257 0x25c247412d812a 0x4ce04a86e30263 0x4bc09ac1070d8d)))) (q (q (q (w 0x20cc09bc0950dc6 0x1743ed81950dfa 0x18243fb80950dc6 0x1bdc09a41398266) (w 0x25437184e90752 0x2da407c86a88277 0x1fdc37e87c5029e 0x25437181330c12)) (q (w 0x190c305851c827b 0x1f6c3e2800b0e52 0x1b8c09986090fee 0x129429c4141812a) (w 0x1e409d80590f1e 0x2ccc2a181410ed6 0x1f14005813d01ce 0x190c37e81850fb6))) (q (q (w 0x25437180970ea6 0x180430487f7025a 0x20cc05f809b0266 0xaac56286c68017) (w 0x4dc0c6884b06de 0x5202cc0950dc6 0x2c02c878f09d2 0x1f5c30487f71066)) (q (w 0x2e09c81330c02 0x2c00ac0f50ccd 0xec00a400b8f22 0xf5404b800b099a) (w 0x2e04a86e30496 0x16600580470179 0x2c02385cf0f21 0x176202cc0590182)))))) (q (q (q (q (q (w 0x1e61bd83d90af2 0x1e3c03c83b5125d 0x1e4427780591136 0x1dac005878d008e) (w 0x1e63b5826b05c6 0x13bc03c8a610e79 0x2c02387910f1a 0x1e63b580010cce)) (q (w 0x433380d10211 0x2c3c680470ed6 0x11c40ba86c6817b 0x185425d84290872) (w 0x9ac17e83090b6a 0x2f435483df0eee 0xdec03c80d10e7a 0x199c02c889b0f1e))) (q (q (w 0x1e44277876b0002 0x166005878d008e 0x1e608688f90189 0x13bc02c87d50029) (w 0x2c3c680470f22 0x1aa454a810880b3 0x11c3c884ef00f2 0x1e4203cc00b0f1a)) (q (w 0x2c3c680470f8e 0x1e43b580010cce 0x2fe07b816a817b 0x1cf43bb82fd0f49) (w 0x2fc354808f07be 0x190c067860b031a 0x1e4427787530e52 0x614005878d008e)))) (q (q (q (w 0x160425280010cce 0x186c3fb85970c1e 0xdec42c86150b6a 0x2f43c780790ed6) (w 0x25437180590dfa 0xbc037400b9066 0x80c37e86c7094a 0x1d4c394864303da)) (q (w 0x20ba017c0950dc6 0x1660058715036e 0x2f6c037c9850f19 0x166005871500b2) (w 0x1c540db892d0465 0xe458d40798016 0x1f5c017408f85f2 0x182430086890fee))) (q (q (w 0x1e343c788d11526 0x95c12e85090a06 0x254371800b0e2a 0x1c540db817f00f2) (w 0xbe02c86670016 0x6dc01789450f21 0x1e32017c00b0e2a 0xbc39e841314c6)) (q (w 0x164284810280b3 0x2c38a802f0e7a 0x97c0c1822c805f 0x1aa202cc1ed04b2) (w 0x1bc38a4079882e 0xbc35484150016 0xbe07487148017 0x131a037c00b0f41))))) (q (q (q (q (w 0x36a05ec1f901ae 0x186c3fb819516d2 0x25437184310976 0xe0402e800b0f16) (w 0x25c04180bd0f1e 0x4bc34480950dc6 0x143a041c00b05d2 0x8ac0d18093109a)) (q (w 0x25c57a803b160a 0x1c54582878c8127 0x13fc0778714817b 0x2943c781010faa) (w 0x3ec0ca87bd0c2a 0x254371800b0f16 0x1aa40de8092814b 0xf5404a86e3014a))) (q (q (w 0x1f4344805d0016 0x7bc27f84c68127 0x20c04986c6814b 0x3d417087148127) (w 0x2f2060c0930cce 0x24e049866701ea 0x2364300847b16f9 0x1e3c21a8093091e)) (q (w 0x25c04186c70182 0x2c3c580950dc6 0x6ec12c408380ba 0x13fc59889810432) (w 0x203407a8715040e 0x1f4333818f0aea 0x20c37e818500ba 0x254371806f0f1a)))) (q (q (q (w 0x3ac47d86668127 0x1cc33340bd89fe 0x24c34480bd005e 0x25437183d5012e) (w 0x1e3a017c06f0f1a 0x254371802f00ae 0x1bf402e800b0f16 0x1f4419402f8106)) (q (w 0x2c5a74057802a 0x1aa40e78a7c80fb 0x15c38a877700fa 0xbe037878d005e) (w 0x15e27f84e70075 0x1ddc35481cf14f5 0x10c44868a1f16d2 0x438a800b0f16))) (q (q (w 0x2543718791093e 0x1c5427f878f09e6 0xbc3b586670002 0x1f6005878b16ee) (w 0xa1454282d10eed 0x28c2ec83d9076a 0x1cf4005878b05ca 0x11e4493408386f6)) (q (w 0xdec02e808308f6 0x25c1ea80570f1e 0x2b4a041c0950dc6 0x2da40c9409396d2) (w 0x222051c0950dc6 0xec425d4089812a 0x4bc363843501f6 0x174005878b0112))))))) (q (q (q (q (q (q (w 0x15c3c7876b06f6 0x254371809707aa 0x1fdc05140898d52 0x1bf40c288590c36) (w 0xdec02e86a90112 0x25c1ea80570f1e 0x2263b580950dc6 0x8414d81d314f5)) (q (w 0x1f404183550112 0x1fd203ec02f0ed6 0x265c03940838016 0x2541ea86e3012e) (w 0x20c39e407380fa 0x28e03e81270113 0x24a060c1c10245 0xdec0608a8508f6))) (q (q (w 0x28c35480730f1e 0xbc3b5805d0dc6 0x21a039c07d012a 0xbe0178073012a) (w 0xbc039c40d0f19 0x2d2017c00b0f16 0x3c0ca407d8a3a 0x3f2007c07704de)) (q (w 0x1bf2043c1bd0036 0x7041614093813e 0x21dc22c803a8147 0xbc18b40b5812e) (w 0x3161bd88588183 0x1e2a067c2ab0d8d 0x36e00580d7883a 0x2c3c580870209)))) (q (q (q (w 0x1b8c04b83d50076 0xd5405840e7812a 0x1bf421a80ce81ef 0x1e2c01780c50976) (w 0x1e92067c37b0016 0xbf406786150b6a 0x2c434483410eee 0x1e340e0802f01de)) (q (w 0x1c541bd80e700de 0x33c07b873c819f 0x1bc3c681c1005e 0x2b843c740cf81ce) (w 0x1bc3c681c1019e 0x1b8c04b83d50076 0x251c3c840cf812a 0x74446d87770096))) (q (q (w 0x12e03780cf0f1a 0x12c00583770f15 0x39e11981a48097 0xbc0258355003a) (w 0x1bc3c680cf03a2 0x33c0e8887a803b 0x1bc3c6801d0f1e 0x1dac1a68316803b)) (q (w 0x1bc3c6802f003a 0x452f8714803b 0x7433380c10ed6 0x1c52025c06f0f1a) (w 0x1cf403c80010bd6 0x1e340258777067a 0x30600e866700de 0x30422788870d11))))) (q (q (q (q (w 0x1c5405286fd030a 0x199c04a86e30002 0x306037878d003a 0x1dac1a480db0e79) (w 0x1bc3c6804b0182 0x222405e86888097 0x1dac02580d30e2a 0x199c037878d0182)) (q (w 0x139c08c404b803a 0x1bc3c6804b09fe 0x743b286668097 0x3cc0728966817b) (w 0x17741db837f06e6 0x183c40688850c32 0x12d408780c1893e 0x1ca432181cf0862))) (q (q (w 0x2cac35f876b093e 0x1e44017800b0f16 0x1bc3c680bd09e6 0x7433380950dc6) (w 0x2c4d7804b0f1e 0x1dac0178318817b 0x1e3c04a86e31656 0x33e00e86670096)) (q (w 0xbe01781ed0195 0x33c0f182c70561 0xbe11581ed005e 0xbc065c0eb0d11) (w 0x34a017c01d0cce 0x2c0178715169e 0xbe037801d0cce 0x1e2a00ac01d0029)))) (q (q (q (w 0x1b8c0c2800b0622 0xbc37e84a5012a 0x126a017c04b0f1e 0x20c39e80cf8692) (w 0x1c5401786a9039e 0x2f4595876b002a 0x74333804b0f1e 0x254371806f0f1a)) (q (w 0x1bf421a8336802b 0x18043eb88590976 0x25c549848f0d12 0x541b7800b0f16) (w 0x8d200ec0950dc6 0xbe00e878d0406 0x12ec0608a1d0f21 0x190c01786c7086a))) (q (q (w 0x1ddc00a836f0e52 0x1e34067873d104a 0x1b8c595876b003a 0x32c005878b012a) (w 0xc400a402f8eca 0xbe065802f0f1e 0xea4025c0e90d11 0x5438a80010ed6)) (q (w 0x1bc0dd802e80df 0x1a403886f48107 0x65205ec0950dc6 0x18243fb81b701fe) (w 0x2f4041878d091e 0x254371809700de 0x1e32037c02f002a 0x73c4d74083803a)))))) (q (q (q (q (q (w 0x1e3c041800b0eca 0x1a22017c02f00de 0x13fc3c640318062 0x15fc38a878f091e) (w 0x25c00080711656 0x541b780950dc6 0x7b40ef406f805e 0x1bf411580eb0d12)) (q (w 0x1e3427f878f00c2 0x541b780950dc6 0xea4065402f805e 0x54017801d0f1e) (w 0x1a2200ec06f0ed6 0x1b8c00e806908c6 0x1bc3b58015012a 0xb24222401d8eca))) (q (q (w 0xbe25880150016 0xbe017817103d5 0x7433380c70235 0x7433383d50076) (w 0xbc04a86e3012e 0xbc043803a80df 0x25c00e866707aa 0x199a017c0950dc6)) (q (w 0xbc037801d037a 0x41c2a58194805f 0x4cc3c681d306aa 0x1fdc40180890042) (w 0x10d425d861b0c2a 0x254371802f0d8e 0x541b7800b0f16 0x2c2017c01d0cce)))) (q (q (q (w 0x199c04481d30042 0x1e34030805d003a 0xdbc01786fd081a 0x1b8c005878b002a) (w 0x47c39e406f812a 0xd341aa83410ed6 0x199c206878d00de 0xbc37e84a5003a)) (q (w 0x541b7800b0f16 0x1e3c1c98014805f 0x49c5bb406f805e 0x1e2c1ea809700ae) (w 0x1e3c00e86670016 0x7604a86e3005e 0x743c688bd0061 0xbc3c7806f0ed6))) (q (q (w 0x541b780950dc6 0x760e08494802b 0x2e0058015135d 0x1bf447681850ea1) (w 0x25437180710b16 0x1e0427e89030cce 0x1e400581cf120a 0x22d426340158e7a)) (q (w 0x541a78a30805f 0x56005878109fa 0x1e0400a855f0ed5 0x11406b40158016) (w 0xe6c39e800b0f02 0x1dac3c88091068a 0x1c5400080d3008e 0x199c0058781002a))))) (q (q (q (q (w 0x13c408c4015891a 0x123400587810a16 0x2c2af87808063 0x1e0420b8220808b) (w 0x23aa02bcb4f0016 0x1be04a86e300e2 0x103c19d8b2f0f15 0x15f429588ed0eee)) (q (w 0x25437180710fde 0x2c3c08aa90e7a 0x12340698715039e 0x1e602b86a90cce) (w 0x1bf403c8a4d0ed5 0x2c3c080311436 0x12340698715039e 0x20e02b86a90cce))) (q (q (w 0x10c4083884504b9 0x234c23d84b90456 0x16d43fb86150c1a 0xe1437e806f0b72) (w 0x1a24022876b00f2 0x2aa40e7873d0106 0x15c35480d30e2a 0x123400a878f0062)) (q (w 0x2c3c080950dc6 0x11617480158cce 0x5fc026808f01cd 0x1e34209873d008a) (w 0x438a804d802a 0x14343d040578cce 0x543c6800b0f02 0x199c000871500df)))) (q (q (q (w 0x2304017405780ae 0xbe0058781040a 0x1e8202bc0570ed5 0x54039407988c2) (w 0x136037804c80e7 0x1f1434484330269 0x199c00587811452 0x1e32037c0950dc6)) (q (w 0x25437180150262 0x1a40bc86c68107 0x2274263868903f2 0x18243fb806f0dfa) (w 0x25437180450106 0x2c3c0839b0cce 0x13ac17b8790808b 0x2c3c085010f16))) (q (q (w 0x15c0268715008a 0x16044068080809b 0xbdc05080f10b0e 0x35410f80e3049e) (w 0x199c04b87530c86 0x129404a86e3030a 0x236403480b880df 0x25c3a98729091e)) (q (w 0x543c683050cce 0x1b8c02b800b030a 0x15e026878f012a 0x25437180970fcd) (w 0x543c6804d0f1e 0x1a41f681948103 0x1b1c09786890256 0x199c04b80810872))))))))) (q (q (q (q (q (q (q (q (w 0x1343c780950dc6 0x15c37e80150f1a 0x1a243f28336809b 0x236430480690fee) (w 0x25c026847b091e 0x1e3404a86e30cce 0x13602b86fd002a 0x2c3c08505005d)) (q (w 0x1aa400a810a805f 0x6dc354404d809a 0x1c540268057882a 0x543c686670002) (w 0x5402b878c80d3 0x245ed4057809a 0x56c004c79109ea 0x1e043a987290c86))) (q (q (w 0x1a43b586670016 0x543c6804d03aa 0x25437180570e2a 0x22040c0730f16) (w 0x1dac005878100de 0x1340ea810d00d2 0x15c38a80150f1a 0x204039878b012a)) (q (w 0x12c04086c700be 0x2633380570e2a 0x1d4c3948643000d 0x13ac3c886e30cce) (w 0x140404186090f16 0x1a43b58715008a 0x2c3c0809500ae 0x492003c0090f1e)))) (q (q (q (w 0x1943c84009850a 0xc40e9849a802b 0x2c3c0800706a6 0x1163d0878d135e) (w 0x10543c680d1173d 0x133402280070d52 0x1cf402a82868097 0x2c3c08413024a)) (q (w 0x12c1b6878d000e 0x1c0058781008a 0x56003809b002a 0x1f2022c4a501c1) (w 0x11437e404b8c16 0x1a2402586c7025e 0x1d4c394864304b6 0x18243fb800f0fae))) (q (q (w 0x123c30087c30ed6 0x1e041a383530f1a 0x1b8c04b80070016 0xbc38a400f812a) (w 0xbe007878f002a 0x1bf40f781b91701 0x1c04a86e311ba 0x1e0400a87150a0a)) (q (w 0x5f411640458016 0x7340f7825f04b2 0x1b1c02286a90126 0x3c3c78505005e) (w 0x25c24786090fee 0x1e3400a87150dc6 0x1c005878106a6 0x239c3c0400f812a))))) (q (q (q (q (w 0xbe00380310016 0x1aa442680211579 0x5438a841b0832 0x1aa2010c00f000e) (w 0x14340bf88810c46 0x1e0400380150e2a 0x843c540318016 0x543c680c30062)) (q (w 0x2ca010c0950dc6 0x1c00a8715039a 0x143444082fb129a 0x1c5401082df119e) (w 0x3c0058781000e 0x254371878d0186 0x863c7802f002a 0x3c2868a2d01d9))) (q (q (w 0x1e43c580210ed6 0x2c3c080150e2a 0x7340bf80b2805f 0xbc00788cf05f6) (w 0x1e0400a87150a1a 0x1e43c580070016 0xc40dc80268063 0xbc467888105f6)) (q (w 0x1c5403c878b0a1a 0x2c3c08007002a 0x157c3c64027801e 0x1e04010876b004e) (w 0x8600a87150016 0x8428288810011 0x1e0400a8715000e 0x1e32004c7a10016)))) (q (q (q (w 0x3c0038009114a 0x5438a80210a0a 0x1e04228800b0f02 0x6aa003c0210016) (w 0x11a004c84d04a2 0x11f4484400b8902 0x1854565400f88f6 0x64c2be87bd0a56)) (q (w 0x3e1c28075001e 0x19a402380130f2d 0x12340e781d30e2e 0x8653e8015821a) (w 0x1992013c3f9000d 0x28743c4402f91a6 0x912018c0010e26 0xffc00340458726))) (q (q (w 0x265c38980050097 0x23cc3ea8665091a 0x81402240058f12 0x1144c68712808b) (w 0x1f54332800516ea 0x163c3878911e6 0x140238ae505d5 0xff40034005891a)) (q (w 0x1c4a026c73b008b 0x74c5704055932e 0x17e1aa80a280af 0x1e2433280570eb9) (w 0x25c02a84d90002 0x15600287690f0e 0x1542fa84d911e5 0x25c3c380050ed2)))))) (q (q (q (q (q (w 0x94c0d5884c800b 0xfec0034055839a 0x1600280d880af 0x1e1c00281c30dc1) (w 0x1b8425f819880d3 0x1c4c3328787000a 0x1437081b100d2 0x1ce241800680df)) (q (w 0x5443c4804f10e9 0x1a4389819d00fe 0x1b84037809b038e 0x1b82027c941000a) (w 0x1a63c380050bfa 0x199437883550099 0x1437087690002 0x1a4389804711e6))) (q (q (w 0x4a037c04f0f0a 0xd244d14075821a 0x199403a86a71052 0x14370806f0252) (w 0x1c4c02388f30f12 0x16027878500d2 0x123402380750f11 0x1a60238788809f)) (q (w 0x293c38980750539 0x20a2037c007091a 0x1bc3c4804715ba 0x1be00383f9091a) (w 0x1be03783350321 0x438981c51439 0x1e0a03cc06f0ed2 0x1c4c39d8901081e)))) (q (q (q (w 0x224203ec7690002 0xb34389407f83fe 0x2c6421c86c48103 0x29ec3ba808103fa) (w 0x1fc34381c500fa 0x1bc3b480010e26 0x1e43c48005093e 0x1be00383ff0d4e)) (q (w 0x123456e83d100d1 0x4a40d4876880d3 0x23a439d87751732 0x19940e58069093a) (w 0x2da03cc40500de 0x1a9c03786651092 0x12037c00700f2 0x124a00cc6c50032))) (q (q (w 0x173203cc46100d2 0x1e1423080691346 0x1bec057803080fb 0x2ea4343857500b2) (w 0x3c01782fd0e26 0xcf43b487750002 0x1421c807d152a 0x1e42308069020e)) (q (w 0x6409f86650f0a 0x1274026400f8d8a 0x3c0e0802700d2 0x661fd8784801f) (w 0x22c2007c007001e 0x1bc00c402f83fe 0x3e003800f0dc2 0x1e0a00cc04f01b1))))) (q (q (q (q (w 0x16a018c0050aaa 0x3c5ee81751196 0x19940de80190cca 0x2a82026c7850032) (w 0xfc3e0404f83a6 0x1dc0338a8b001a 0xd043ba82fd1486 0x190440a84990ed2)) (q (w 0x1294332874f0e4e 0x1b840c28005012e 0x1e0c37d81d300de 0x12340b08789009e) (w 0x3602680190cca 0x1f6c3de86150061 0x1bc37086fb094a 0x5843c4804f000a))) (q (q (w 0x64332804d091a 0xec57a800d801a 0x25c12580190cca 0xc600c8665037a) (w 0x1cc1c28603091d 0x1e143b486870e76 0x1bc0cf85830242 0x3c00280310dc2)) (q (w 0x1600680190cca 0x36002806f067d 0x74c00d85d3001d 0xec43a80190cca) (w 0x25c12580190cca 0x1e0c192800d0dc2 0x1a424a4005800a 0x4fc23080570f0a)))) (q (q (q (w 0xa740028713036e 0x18c38c4005800e 0x1ac2006c02500ae 0x2641a483ff10ce) (w 0xff43a280970076 0x15c00680470f36 0x13bc54a400d800e 0x13fc273800c801f)) (q (w 0x19fc444870a8033 0xd3432e80eb01ea 0x1d7c1ea80190926 0x294a00cc3fb0eb6) (w 0x1d7c00c800509fa 0x1cca00cc3fb0eb6 0x1d543ad40258816 0x28c32e403187f6))) (q (q (w 0x1c2c26c80010ec6 0x25c012833d0062 0x1972018c3fb0eb6 0x1364000876300be) (w 0x2944e186f2807f 0x19740388b3b06de 0x1d6c01f870b08b2 0x1fdc3a582fd07f6)) (q (w 0xaec2de87c30b86 0x9404b82d70062 0xfe1fe87328063 0x1361aa88370169) (w 0x197400089a50e15 0xc434f803f009a 0x1d6c3af80190e8e 0x11c385401987f6))))))) (q (q (q (q (q (q (w 0x22c0d080488063 0x10443ab40338066 0xa1c01280230093 0x1d8c00980750066) (w 0x1c2c00080470e8e 0x28c432e83fb0eb6 0x1d8a011c3fb0eb6 0x1d6c278850b0062)) (q (w 0x1f6c50d87008063 0xe143fb81cf0cfe 0x1c2c52d85c30d3e 0x403884490816) (w 0xd3c3a587470e66 0xb5404b833b068a 0xc400c875b05ae 0xfec018802307f6))) (q (q (w 0x127c41340238cba 0x100c58f87568067 0x1d8a026c3fb0eb6 0xcf424d84f30066) (w 0xdec0388a5b0e96 0xb6416a82d3012e 0x215c3a3403385ae 0x73c02687330066)) (q (w 0x13600283fb0eb6 0xca027c1bb10ad 0x1d6c02787470376 0x1974011800507f6) (w 0x13434f80250032 0x96011865d0032 0x13bc019c4050ead 0x102c39983490926)))) (q (q (q (w 0x3400080130e8e 0x197401180250e16 0x1d6a011c3fb0eb6 0x12401183fb0192) (w 0x12742848032804b 0xf54012803b03a2 0x8c1fd875b012e 0x1401888e6804b)) (q (w 0x8c1fd875b004a 0xbf42944025807e 0x1d1c3a5800506f6 0xb4c1a6834106a6) (w 0xfa019c2d705aa 0xee0e98509093a 0xec0068033170d 0x74c00c809706da))) (q (q (w 0x1d6c01180250d3e 0xfe43ab400d87f6 0xcc24c400d801a 0x8e00680068033) (w 0x175c3b1880d0069 0xdec38589ff09e6 0xc400284b10002 0x13cc3854025891a)) (q (w 0xd3c00240318ec6 0xd627880048067 0x1201dc3450009 0x142c002403f8676) (w 0x1361a980048093 0x12027c5070009 0xbd400240598a1a 0x161c7800480b7))))) (q (q (q (q (w 0xac2005c00b09b1 0x162638b4b000a 0x9c3ab84fb0f99 0x1d6c003800d0db2) (w 0x1f3436c405f80ae 0x1b62006c007001a 0x5c3b14063836a 0x1d6c02480350e16)) (q (w 0x12c34f401780be 0xd2401186d910d6 0x18a034c0570eb6 0x105c39940638046) (w 0x219c34f406f80d2 0x15c3ad833500de 0x8c40b86d880df 0x1b62038c0570eb6))) (q (q (w 0x1c404680231492 0x1a6034873300de 0xcf400088730061 0x11cc53984990cba) (w 0x8c36c80690e8e 0x1972018c00d00c6 0x34018802514e6 0x1a43a3805f0ebe)) (q (w 0x1972011c0230db2 0x17c3af80250032 0x3403180690e8e 0x27fc2ec87c309ba) (w 0x1d1c006801706f6 0x123402f875f00d2 0x1d6a006c0230e66 0x1ada006c00d00ae)))) (q (q (q (w 0x193a00bc6510002 0x403d866b082a 0x5c10488b11442 0x235400b401980f6) (w 0x105438c402380f6 0x6401186991442 0x27200cc07b002e 0x3405f402389fe)) (q (w 0x9601d8492801b 0x1dba018c057008d 0x1a02fc0570f9a 0x5d4238406388d2) (w 0x1be019849a80d3 0x14e029884915cd 0x1c602980eb0cdd 0x11bc22f803d0225))) (q (q (w 0x1640bf81b100b6 0x1c4206879708fe 0x187c24a403d8d22 0x6c4038803d0f36) (w 0x1c7401786910e3a 0x15c523879a805f 0x19bc00087730362 0x2ca017c02f00a6)) (q (w 0xf60de81110036 0x44400d823302cd 0xf2029c1bd00aa 0x14c4b081bd0012) (w 0x20ac3ef87408013 0x3e40c08874807b 0x156043885e80a7 0x2438880310efd)))))) (q (q (q (q (q (w 0x1b92018ca4b00aa 0x194375840d00a6 0xa6a029c09b0dce 0xc6c02286d706aa) (w 0x1bac43a801b0062 0x2b402986dd0016 0x2c1fd86e68017 0x29cc5cb400b800e)) (q (w 0x4c3cd401b8d62 0x1c6408b866b008e 0x1ab40db80de80a7 0x25ac3568053109a) (w 0x1ada029c0530d5a 0x13bc28486cf008e 0x11c03a86ce80ab 0x1642f586b680b3))) (q (q (w 0x12c34986cb0ca2 0x49c1fe86ba80b7 0xfe43644071800e 0x11c367807109de) (w 0x1ada038c0070d96 0x1b2a038c0710012 0x74365405580aa 0x1044349401d8ca2)) (q (w 0x7402a86c900e2 0xd4249401d8ca2 0x11c36086cf0076 0x26c36586b7002e) (w 0x92c4d44017803a 0x5e36580170092 0x16e00e809b00b5 0x1aea038c9a90d95)))) (q (q (q (w 0x1644d44073882e 0x1b2a03bc6cb003a 0x1dc3498073152a 0x403840738d82) (w 0x183a038c01d00e6 0x5c1bd84b700c6 0x127c0dd80550d92 0x1c436584f30d9e)) (q (w 0x24c200bc05b0d9a 0x1b0442b807100aa 0x5e36581bb002e 0x1c402a84110d91) (w 0x1adc00e80590d26 0x125a00bc057002e 0x6ec24c401d8076 0x11bc0a584de80ab))) (q (q (w 0x24e424c405988b6 0x1b943ac848d00ea 0x1b4c02386eb0086 0x1a02ac48d00aa) (w 0x1b4c24680130816 0x436e83490dae 0x125440281bb0da6 0x15611d805509de)) (q (w 0x2ea02dc0a70cad 0xa2c33c40639152 0x195c031869901d6 0x193a031c8a9014e) (w 0x205c32640718026 0x3d4028806301de 0x2440e405180c6 0x198c000876680c7))))) (q (q (q (q (w 0xa24246803d0692 0x146028801680e7 0x1de3cb804700d9 0x195a03cc9850ed9) (w 0x25543358065134a 0x6fc570866e80cb 0x19603289550cd6 0x193a03ec20b002d)) (q (w 0x196003806507fe 0x8c4cb407f8cda 0x438b8793060a 0x29ec477873e8047) (w 0x12457680290ef2 0x1ac00a80010e2e 0x18542d440298cd2 0x12456f80290b6a))) (q (q (w 0x19a40008aed0e2e 0x5408e40298f26 0x20603383ae80d7 0x18a004c0090cd1) (w 0x8603c8021002a 0x123459c8701144a 0x18c1b3879480c7 0x1be03788f480f3)) (q (w 0x5434580790092 0xa400a806e80f3 0x1e4010848d0136 0x8c3ca406380c6) (w 0x8e010848d00c6 0x1ac34580290f91 0x8404d80230dca 0x223a004c009091a)))) (q (q (q (w 0x1c5c03a8669057e 0x12340048077002a 0x5a004c23d000e 0x17ec00b4015946a) (w 0x8e00480a88043 0x5a014c83f002d 0x5cc00b40638412 0x1be220801680d7)) (q (w 0x5a03cc8a7002d 0x1a400b408382d2 0x1240138076802f 0x12013c04f091a) (w 0x13404c400580fa 0x76246801d092e 0x2c62024c1b50051 0x19e4388805f0862))) (q (q (w 0x20a451f803f0076 0x16c002871b093e 0x6d400e871d00da 0x1f32002c049004e) (w 0x144002c005006a 0x9e03182c4803b 0x6e24680470035 0x2a14207803d0931)) (q (w 0x129440f805d000a 0x45424680150e02 0x6c2778023003a 0x8e04d804900b6) (w 0x1a3c01080ef00b5 0x1ec04d80050046 0x6c02d4021903e 0x26c01084ff09ce)))))))) (q (q (q (q (q (w 0x21d403580f88037 0x12402d8047005e 0x6e246809b0036 0x1402d802712f1) (w 0x457d80848043 0x212011c81f003a 0x8401186610032 0x6c40f801d09e6)) (q (w 0x264024805a8043 0x6c00e848d0042 0xa401381988047 0x6c01080990046) (w 0x6d400e8005091a 0x8607780048037 0xbf400a802b03c9 0x19340e588e90d0a))) (q (q (w 0x1234000881f00ba 0x6c02f800506f6 0x207c00c8021003a 0x1600e801b00be) (w 0x6c02f800100fd 0x1bc2002c005003a 0x207c00281cb1536 0x29c04240058036)) (q (w 0x17c002881f0032 0x16024801d0036 0x265a004c0090d55 0xcc021401589de) (w 0x18a40e9862c8033 0x1a740e9865a8037 0x1b42468013008a 0x12c5508461002a)))) (q (q (q (w 0x1c200cc019003b 0x7c038402187fe 0xffc01b80390db6 0x118400a806d091a) (w 0x16dc184401f800e 0x19b4330837b05fa 0x19b400087708047 0x1d401080068003)) (q (w 0x54230806d091a 0x8c13383228043 0xcf403984390042 0x10c1aa8001003e) (w 0x540368019001e 0x4c011402188c2 0x10a414c83ff04ce 0x20c003847114e2))) (q (q (w 0x64277848d0042 0x1b419e8073006e 0xd5400a801f08c2 0x42010c00f0086) (w 0x7c021800f14e2 0x192008c4ef0042 0x1b443b835501ea 0x7e00c8461002a)) (q (w 0x165c3fb800d0f89 0x314030861b00ce 0x1e4001400d86f6 0x198400687a703ce) (w 0x252c07a86290cb2 0x1b4246800100e2 0x704066800500aa 0x4400c8461002a))))) (q (q (q (q (w 0x20c00b800f003e 0xe55084ef08e2 0x864330808103b5 0x138456780130036) (w 0x3341e687db0fc6 0x1042c089bb0fee 0x1eec02c860f0c36 0x415884a506b6)) (q (w 0x44230806d09de 0x1bc214800f012e 0x61400a801f0006 0x1c04550800500aa) (w 0x1655081c1091a 0xb427083cd0561 0xc03780050486 0x173a001c01109de))) (q (q (w 0x90c01684e101ba 0x152002c01109de 0x186c3fb809f0f9a 0x1c0427784390f76) (w 0x40018005091a 0x54036800f003e 0x62778a6108c2 0xac422d83cd0081)) (q (w 0x13bc4a584df09c2 0x600082ed05f2 0x25c252837b0bed 0x400e4003830a) (w 0xff405587448003 0x1b402386b10382 0x42468461160a 0xbf4001400587fe)))) (q (q (q (w 0x26c440a879d0ee6 0x704017800b0062 0x118403680470d62 0x1438083ff0002) (w 0xe0038985091a 0x70424d87cd02c9 0x2294001804f0002 0xe001804f009a)) (q (w 0xc04c885715cd 0x16000848d008e 0x1184002898500d9 0x1ac454a8b96800b) (w 0x6ec03680470132 0xc000848d08c2 0x262005c04f000a 0x11840e7806d004a))) (q (w 0x140018001091a 0x2d62002c00b009e 0xc036848d008e 0x1423089850002) (w 0x41fc80088003 0xe0298001800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2039848),(1,983080),(37,41),(43,121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2097872 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (w 0x12c02b80010d59 0x15c08680028003 0x2 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h52 h58 h64 h81 h91 h105 h122 h123 h125
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2097872 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1539,(R u52 Z2652 52),Z3859⟩,⟨Z485,Z1788,(R u57 Z3000 57),Z3970⟩,⟨Z878,(R u57 Z2074 57),Z3304,Z4062⟩,⟨Z1227,Z2345,Z3589,(R Z4148 u115 115)⟩⟩,⟨⟨Z187,Z1562,(R u37 Z2703 37),Z3882⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z1874 37),(R u57 Z3110 57),Z3989⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2193 u44 44),Z3324,Z4082⟩,⟨(R u91 Z1373 91),Z2370,Z3661,(R u91 Z1373 91)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u91 Z1592 91),Z2795,Z3925⟩,⟨Z688,(R u101 Z1934 101),Z3204,Z4008⟩,⟨(R u7 Z1139 7),Z2259,Z3412,Z4111⟩,⟨(R u91 Z1430 91),Z2406,Z3722,(R u91 Z1430 91)⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1666 1) 37),Z2859,Z3951⟩,⟨(R u16 Z761 16),(R u101 (R u71 Z2000 71) 101),(R (R Z3260 u123 123) u125 125),Z4027⟩,⟨Z1202,(R u37 Z2285 37),Z3501,Z4129⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2483 u80 80),Z3778,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1543,(R u52 Z2656 52),Z3864⟩,⟨(R (R Z491 u66 66) u73 73),Z1818,(R u57 Z3011 57),(R Z3975 u115 115)⟩,⟨(R u50 Z884 50),(R (R Z2138 u44 44) u58 58),Z3308,Z4067⟩,⟨(R u57 Z1254 57),Z2351,Z3609,Z4152⟩⟩,⟨⟨(R Z269 u5 5),(R Z1579 u27 27),Z2753,Z3895⟩,⟨Z588,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),(R Z3994 u115 115)⟩,⟨(R Z1098 u30 30),(R (R Z2217 u105 105) u123 123),Z3333,(R Z4093 u115 115)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2374,Z3670,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R u91 Z1598 91),(R (R Z2804 u114 114) u117 117),Z3935⟩,⟨(R Z702 u80 80),(R u101 Z1939 101),(R Z3208 u125 125),Z4013⟩,⟨(R u7 Z1149 7),Z2263,Z3427,Z4115⟩,⟨Z1435,Z2418,Z3745,Z1435⟩⟩,⟨⟨Z452,Z1723,(R Z2906 u116 116),Z3956⟩,⟨(R u16 Z770 16),Z2034,Z3292,Z4032⟩,⟨Z1212,(R u101 Z2311 101),Z3528,Z4133⟩,⟨Z1527,(R Z2487 u80 80),Z3801,Z1527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1547,(R u52 (R u50 Z2660 50) 52),Z3874⟩,⟨(R Z519 u27 27),(R u52 Z1830 52),Z3097,Z3979⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2143 u44 44) u58 58),Z3313,Z4071⟩,⟨(R (R Z1312 u28 28) u58 58),Z2359,Z3614,(R Z4161 u115 115)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1583,(R u50 Z2764 50),Z3903⟩,⟨(R Z598 u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3158,Z3998⟩,⟨(R (R Z1124 u82 82) u85 85),Z2250,Z3373,Z4101⟩,⟨(R u91 Z1422 91),Z2380,Z3707,(R u91 Z1422 91)⟩⟩,⟨⟨(R Z386 u80 80),Z1634,Z2815,Z3941⟩,⟨(R u16 (R u7 Z713 7) 16),Z1958,(R Z3233 u64 64),Z4018⟩,⟨Z1183,Z2267,Z3434,Z4119⟩,⟨Z1439,Z2432,Z3754,Z1439⟩⟩,⟨⟨Z456,(R u50 Z1732 50),(R Z2911 u116 116),Z3960⟩,⟨(R u16 Z775 16),Z2052,Z3296,Z4053⟩,⟨Z1219,Z2330,Z3545,Z4138⟩,⟨Z1531,(R u50 Z2560 50),Z3827,Z1531⟩⟩⟩,⟨⟨⟨Z161,Z1553,(R u52 Z2664 52),Z3878⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1867 u116 116),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3984⟩,⟨(R (R Z1021 u83 83) u116 116),(R (R Z2168 u105 105) u122 122),Z3319,Z4076⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2366,Z3620,Z4165⟩⟩,⟨⟨(R u71 Z321 71),Z1588,(R u50 Z2771 50),Z3915⟩,⟨Z635,(R u37 Z1910 37),(R (R Z3183 u30 30) u58 58),Z4003⟩,⟨Z1129,Z2254,Z3385,Z4106⟩,⟨(R u91 Z1426 91),Z2392,Z3715,(R u91 Z1426 91)⟩⟩,⟨⟨(R u1 Z396 1),(R Z1655 u80 80),Z2831,Z3946⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1974 7) 37),Z3247,Z4023⟩,⟨Z1193,Z2273,Z3445,Z4125⟩,⟨(R Z1469 u30 30),(R (R Z2456 u44 44) u64 64),Z3759,(R Z1469 u30 30)⟩⟩,⟨⟨Z462,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z2924 57),Z3965⟩,⟨(R u16 Z780 16),Z2056,Z3300,Z4057⟩,⟨Z1223,Z2340,Z3566,Z4143⟩,⟨Z1535,(R u52 (R u50 Z2648 50) 52),Z3835,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1540,(R u52 Z2653 52),Z3860⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1813 u67 67) u97 97),(R u57 Z3001 57),Z3971⟩,⟨(R u50 Z879 50),(R u57 Z2080 57),Z3305,Z4063⟩,⟨Z1228,Z2346,Z3591,Z4149⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1563,(R u37 Z2710 37),Z3883⟩,⟨Z574,(R u37 Z1876 37),(R u57 Z3111 57),Z3990⟩,⟨(R (R Z1049 u5 5) u17 17),(R Z2194 u44 44),Z3325,Z4085⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2371,Z3663,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩,⟨⟨Z334,Z1594,Z2799,(R Z3929 u115 115)⟩,⟨(R Z699 u80 80),(R u101 Z1936 101),(R (R Z3205 u122 122) u125 125),Z4009⟩,⟨(R u7 Z1143 7),Z2260,Z3415,Z4112⟩,⟨Z1431,Z2409,Z3724,Z1431⟩⟩,⟨⟨Z446,(R u37 (R u1 Z1672 1) 37),(R u52 Z2866 52),Z3952⟩,⟨(R u16 Z764 16),Z2011,(R Z3262 u123 123),(R Z4029 u115 115)⟩,⟨Z1205,(R u37 Z2291 37),Z3519,Z4130⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z2484 u80 80),Z3784,(R (R Z1497 u85 85) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1544,(R u52 Z2657 52),Z3866⟩,⟨Z493,Z1819,(R u57 Z3013 57),Z3976⟩,⟨(R (R Z938 u17 17) u27 27),(R (R Z2140 u44 44) u58 58),Z3309,Z4068⟩,⟨Z1288,Z2353,Z3610,(R Z4158 u115 115)⟩⟩,⟨⟨Z287,(R u91 Z1580 91),Z2755,Z3897⟩,⟨(R Z593 u80 80),(R u101 Z1889 101),(R u57 Z3118 57),Z3995⟩,⟨(R Z1100 u30 30),(R Z2218 u105 105),Z3337,Z4095⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2375,Z3689,(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z1606,Z2806,Z3937⟩,⟨(R Z704 u80 80),(R u101 Z1940 101),(R (R Z3209 u122 122) u125 125),Z4014⟩,⟨(R u71 Z1163 71),Z2264,Z3430,Z4116⟩,⟨Z1436,Z2420,Z3746,Z1436⟩⟩,⟨⟨Z453,(R u50 Z1726 50),(R Z2908 u116 116),Z3957⟩,⟨(R u16 Z771 16),Z2048,Z3293,Z4033⟩,⟨Z1213,(R u101 Z2317 101),Z3530,(R Z4135 u115 115)⟩,⟨Z1528,(R u52 (R u50 Z2553 50) 52),Z3823,Z1528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1548,(R u52 (R u50 Z2661 50) 52),Z3875⟩,⟨(R u91 Z525 91),(R Z1840 u44 44),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3980⟩,⟨(R (R (R Z1018 u82 82) u83 83) u116 116),(R (R Z2164 u105 105) u122 122),Z3315,Z4072⟩,⟨(R (R Z1313 u30 30) u58 58),Z2361,Z3615,Z4162⟩⟩,⟨⟨(R u7 Z305 7),(R u91 Z1584 91),Z2767,Z3907⟩,⟨Z599,Z1905,(R (R Z3179 u58 58) u64 64),Z3999⟩,⟨(R Z1126 u85 85),Z2251,Z3380,Z4103⟩,⟨(R u91 Z1423 91),Z2381,Z3708,(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z389 1),Z1641,Z2817,Z3942⟩,⟨(R u16 (R u7 Z714 7) 16),(R u37 (R u7 Z1962 7) 37),(R Z3234 u64 64),Z4019⟩,⟨Z1184,Z2268,Z3437,(R Z4122 u115 115)⟩,⟨Z1440,Z2433,Z3756,Z1440⟩⟩,⟨⟨Z457,Z1749,(R u57 Z2919 57),Z3961⟩,⟨(R u16 Z776 16),Z2053,Z3297,Z4054⟩,⟨Z1220,Z2332,Z3551,Z4139⟩,⟨Z1532,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3829,Z1532⟩⟩⟩,⟨⟨⟨Z184,Z1555,(R u52 Z2665 52),Z3879⟩,⟨Z546,(R Z1868 u116 116),(R (R Z3103 u116 116) u123 123),Z3985⟩,⟨(R (R Z1022 u82 82) u116 116),Z2170,Z3321,Z4077⟩,⟨(R (R Z1337 u89 89) u122 122),Z2367,Z3645,Z4166⟩⟩,⟨⟨(R u71 Z322 71),Z1589,Z2773,Z3918⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1912 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4005⟩,⟨(R u7 Z1132 7),Z2255,Z3386,Z4107⟩,⟨(R u91 Z1427 91),Z2394,Z3716,(R u91 Z1427 91)⟩⟩,⟨⟨(R u1 Z401 1),(R Z1656 u80 80),Z2841,Z3948⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3257,Z4024⟩,⟨Z1196,Z2276,Z3446,Z4126⟩,⟨(R Z1470 u30 30),Z2467,Z3760,(R Z1470 u30 30)⟩⟩,⟨⟨Z478,Z1765,(R u57 Z2925 57),Z3966⟩,⟨Z875,Z2057,Z3301,Z4058⟩,⟨Z1224,Z2341,Z3568,Z4144⟩,⟨Z1536,(R u52 (R u50 Z2649 50) 52),Z3837,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1541,(R u52 Z2654 52),Z3861⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R Z1814 u67 67) u97 97) u115 115),(R u57 Z3002 57),Z3972⟩,⟨Z881,Z2117,Z3306,Z4064⟩,⟨(R u57 Z1242 57),Z2348,Z3593,Z4150⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1568,(R u37 Z2716 37),Z3885⟩,⟨Z576,(R u37 Z1882 37),(R u57 Z3112 57),Z3991⟩,⟨Z1076,(R Z2195 u44 44),Z3327,Z4087⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2372,Z3665,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z1595,(R (R Z2800 u114 114) u117 117),Z3931⟩,⟨(R Z700 u80 80),(R u101 Z1937 101),(R (R Z3206 u122 122) u125 125),Z4010⟩,⟨(R u7 Z1145 7),Z2261,Z3424,Z4113⟩,⟨Z1433,Z2411,Z3742,Z1433⟩⟩,⟨⟨Z447,(R u37 (R u1 Z1677 1) 37),(R Z2883 u64 64),Z3953⟩,⟨(R u16 Z765 16),Z2028,(R (R Z3263 u123 123) u125 125),Z4030⟩,⟨Z1209,(R u37 Z2294 37),Z3521,Z4131⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2485 u80 80),Z3786,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1545,(R u52 (R u50 Z2658 50) 52),Z3868⟩,⟨Z497,(R u52 Z1824 52),Z3052,Z3977⟩,⟨Z970,(R (R Z2141 u44 44) u58 58),Z3310,Z4069⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2356,Z3611,(R Z4159 u115 115)⟩⟩,⟨⟨Z288,Z1581,(R u50 Z2758 50),Z3899⟩,⟨Z596,(R u101 Z1891 101),(R u57 Z3123 57),Z3996⟩,⟨(R Z1102 u30 30),(R (R Z2219 u105 105) u123 123),Z3339,Z4097⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2376,Z3690,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z363 71),(R u16 Z1614 16),Z2808,Z3939⟩,⟨Z705,(R u101 Z1941 101),Z3211,Z4015⟩,⟨(R u71 Z1175 71),Z2265,Z3432,Z4117⟩,⟨Z1437,Z2424,Z3749,Z1437⟩⟩,⟨⟨Z454,Z1727,Z2909,Z3958⟩,⟨(R u16 Z772 16),Z2049,Z3294,Z4050⟩,⟨Z1215,(R (R Z2325 u105 105) u125 125),Z3531,Z4136⟩,⟨Z1529,(R u52 (R u50 Z2554 50) 52),Z3824,Z1529⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1550,(R u52 (R u50 Z2662 50) 52),Z3876⟩,⟨(R u91 Z529 91),Z1845,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3981⟩,⟨(R (R (R Z1019 u82 82) u83 83) u116 116),(R Z2165 u105 105),Z3317,(R Z4074 u115 115)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2362,Z3616,Z4163⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1585 91),Z2768,Z3909⟩,⟨(R Z621 u5 5),(R u37 Z1906 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4001⟩,⟨(R (R Z1127 u82 82) u85 85),Z2252,Z3382,Z4104⟩,⟨(R u91 Z1424 91),Z2382,Z3710,(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z392 1),Z1647,Z2824,Z3944⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1971 7) 37),(R Z3235 u64 64),Z4020⟩,⟨Z1187,Z2269,Z3439,(R Z4123 u115 115)⟩,⟨Z1446,Z2435,Z3757,Z1446⟩⟩,⟨⟨Z459,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z2921 57),Z3962⟩,⟨(R u16 Z777 16),Z2054,Z3298,Z4055⟩,⟨Z1221,Z2335,Z3563,Z4140⟩,⟨Z1533,(R u52 Z2600 52),Z3830,Z1533⟩⟩⟩,⟨⟨⟨Z185,Z1556,(R u52 Z2666 52),Z3880⟩,⟨(R u16 Z547 16),(R Z1869 u116 116),(R (R Z3104 u116 116) u122 122),Z3987⟩,⟨Z1025,(R Z2191 u44 44),Z3322,Z4078⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2368,Z3651,Z4167⟩⟩,⟨⟨(R u71 Z330 71),(R u91 Z1590 91),Z2793,Z3921⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1913 37),Z3199,Z4006⟩,⟨(R u7 Z1135 7),Z2257,Z3388,(R Z4109 u115 115)⟩,⟨(R u91 Z1428 91),Z2401,Z3718,(R u91 Z1428 91)⟩⟩,⟨⟨Z440,(R Z1657 u80 80),(R (R Z2855 u115 115) u117 117),Z3949⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125),Z4025⟩,⟨Z1197,(R u37 Z2278 37),Z3449,Z4127⟩,⟨(R Z1471 u30 30),Z2469,Z3762,(R Z1471 u30 30)⟩⟩,⟨⟨Z479,Z1773,(R u57 Z2928 57),Z3968⟩,⟨Z876,(R u57 Z2067 57),Z3302,(R Z4060 u115 115)⟩,⟨Z1225,Z2342,Z3569,Z4145⟩,⟨Z1537,(R u52 (R u50 Z2650 50) 52),Z3854,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z1542,(R u52 Z2655 52),Z3862⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R Z1817 u67 67) u97 97) u115 115),(R u57 Z3010 57),Z3973⟩,⟨(R u50 Z882 50),Z2124,Z3307,Z4065⟩,⟨(R u57 Z1245 57),Z2349,Z3596,Z4151⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1569,(R Z2722 u49 49),Z3886⟩,⟨Z581,(R u37 Z1885 37),(R u57 Z3116 57),Z3992⟩,⟨(R Z1097 u30 30),Z2203,Z3328,Z4089⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2373,Z3666,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R u91 Z1597 91),(R (R Z2802 u114 114) u117 117),Z3933⟩,⟨(R Z701 u80 80),(R u101 Z1938 101),(R (R Z3207 u122 122) u125 125),(R Z4012 u115 115)⟩,⟨(R u7 Z1146 7),Z2262,Z3425,Z4114⟩,⟨Z1434,Z2414,Z3743,Z1434⟩⟩,⟨⟨Z450,Z1712,Z2888,(R Z3955 u115 115)⟩,⟨(R u16 Z768 16),Z2033,Z3291,Z4031⟩,⟨Z1210,(R u101 Z2304 101),Z3527,Z4132⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R Z2486 u80 80),Z3787,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1546,(R u52 (R u50 Z2659 50) 52),Z3873⟩,⟨(R Z514 u27 27),(R u52 Z1828 52),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3978⟩,⟨(R u52 Z989 52),(R Z2142 u58 58),Z3311,Z4070⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2358,Z3613,(R Z4160 u115 115)⟩⟩,⟨⟨Z293,Z1582,Z2762,Z3901⟩,⟨(R Z597 u80 80),(R u101 Z1895 101),(R u57 Z3124 57),Z3997⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2220 u105 105) u123 123),Z3372,Z4099⟩,⟨(R u91 Z1421 91),Z2378,Z3691,(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2811,Z3940⟩,⟨(R u16 (R u7 Z707 7) 16),Z1957,(R Z3232 u64 64),Z4016⟩,⟨Z1182,Z2266,Z3433,Z4118⟩,⟨Z1438,Z2427,Z3750,Z1438⟩⟩,⟨⟨Z455,(R u50 Z1729 50),(R Z2910 u116 116),Z3959⟩,⟨(R u16 Z774 16),Z2051,Z3295,Z4051⟩,⟨Z1217,Z2329,Z3534,Z4137⟩,⟨Z1530,(R u52 (R u50 Z2557 50) 52),Z3825,Z1530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1552,(R u52 (R u50 Z2663 50) 52),Z3877⟩,⟨(R u91 Z538 91),Z1851,(R (R Z3101 u122 122) u123 123),Z3983⟩,⟨(R (R (R Z1020 u82 82) u83 83) u116 116),(R (R Z2166 u105 105) u122 122),Z3318,Z4075⟩,⟨(R (R Z1335 u82 82) u89 89),Z2365,Z3619,Z4164⟩⟩,⟨⟨(R u71 Z320 71),(R u91 Z1586 91),(R u50 Z2770 50),Z3911⟩,⟨Z628,(R u37 Z1909 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4002⟩,⟨(R Z1128 u82 82),Z2253,Z3384,Z4105⟩,⟨(R u91 Z1425 91),Z2388,Z3713,(R u91 Z1425 91)⟩⟩,⟨⟨(R u1 Z395 1),(R Z1653 u80 80),Z2829,Z3945⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),(R Z3236 u64 64),Z4022⟩,⟨Z1191,Z2270,Z3443,Z4124⟩,⟨Z1447,(R u16 Z2439 16),Z3758,Z1447⟩⟩,⟨⟨Z460,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u57 Z2922 57),Z3964⟩,⟨(R u16 Z778 16),Z2055,Z3299,Z4056⟩,⟨Z1222,Z2339,Z3564,(R Z4142 u115 115)⟩,⟨Z1534,(R Z2620 u49 49),Z3833,Z1534⟩⟩⟩,⟨⟨⟨Z186,Z1557,(R u52 Z2667 52),Z3881⟩,⟨(R u16 Z557 16),(R Z1870 u116 116),(R u57 Z3106 57),Z3988⟩,⟨Z1032,(R Z2192 u44 44),Z3323,Z4079⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2369,Z3654,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R u91 Z1591 91),Z2794,Z3923⟩,⟨Z652,(R u101 Z1932 101),Z3200,Z4007⟩,⟨(R u7 Z1137 7),Z2258,Z3390,Z4110⟩,⟨(R u91 Z1429 91),Z2404,Z3719,(R u91 Z1429 91)⟩⟩,⟨⟨Z443,(R Z1658 u80 80),(R (R Z2858 u115 115) u117 117),Z3950⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1999 71) 101),(R (R Z3259 u123 123) u125 125),Z4026⟩,⟨Z1200,(R u37 Z2281 37),Z3469,Z4128⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z2482,Z3763,(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z482,Z1787,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3969⟩,⟨(R u50 Z877 50),(R u57 Z2070 57),Z3303,Z4061⟩,⟨Z1226,Z2343,Z3570,Z4146⟩,⟨Z1538,(R u52 (R u50 Z2651 50) 52),Z3858,Z1538⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
