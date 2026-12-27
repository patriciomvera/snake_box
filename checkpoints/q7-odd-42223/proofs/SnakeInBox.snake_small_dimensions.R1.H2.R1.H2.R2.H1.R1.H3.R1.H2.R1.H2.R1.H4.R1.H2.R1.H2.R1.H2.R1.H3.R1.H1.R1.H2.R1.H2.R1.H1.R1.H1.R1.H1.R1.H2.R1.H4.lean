import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953526455) (lf 15973802182) (lf 3482023)) (node (lf 1234000593027235859) (lf 1614019) (lf 110621361574202983892762670) (lf 139648178307096)) (node (lf 12819095703) (lf 62128917192777) (lf 8523604031) (lf 105565599039546)) (node (lf 58827831894059) (lf 53332555816989) (lf 3359011) (lf 16912449615))) (node (node (lf 1122439) (lf 12416524441) (lf 1925227) (lf 3473791)) (node (lf 14295441557) (lf 1630279) (lf 132507192107217) (lf 131951865233436)) (node (lf 87046200935750735069642768) (lf 51132995510293) (lf 17249067249) (lf 12885549120)) (node (lf 7449468967) (lf 139103322218709) (lf 3408193) (lf 139652339056726))) (node (node (lf 24740957888517) (lf 1564735) (lf 68727060930637) (lf 14227767303)) (node (lf 18143619768341) (lf 1695949) (lf 843831) (lf 131952670539816)) (node (lf 1368103) (lf 972894631594852500) (lf 3260675) (lf 15033172035)) (node (lf 35737416605713) (lf 140202833862875) (lf 3244363) (lf 35737416605713))) (node (node (lf 1695919) (lf 140200551833775) (lf 139104396091565) (lf 92369177608216)) (node (lf 10404369013426501156891) (lf 15906513101) (lf 16846119099) (lf 139649520484396)) (node (lf 10920940892388331929636) (lf 15101272279) (lf 3260687) (lf 15301640264)) (node (lf 1466515) (lf 9445746397715736690848) (lf 3514795) (lf 1466515)))) (node (node (node (lf 1597587) (lf 12953526455) (lf 130857387475110) (lf 3449251)) (node (lf 1220629) (lf 46734412161093) (lf 140203773485287) (lf 102265050841116)) (node (lf 18144022470681) (lf 101553310987325458780586000) (lf 141304358985951) (lf 12482895930)) (node (lf 1417261) (lf 68725987057749) (lf 3457321) (lf 117661971955796))) (node (node (lf 1122313) (lf 9224227823600260169882) (lf 16846266603) (lf 11274616839)) (node (lf 30238247673875) (lf 1035941177349128326) (lf 1085498367919390896) (lf 100066832859176)) (node (lf 2886000675) (lf 1531274456545656852) (lf 17249050865) (lf 123158187999296)) (node (lf 16040452263) (lf 139103053717709) (lf 3522881) (lf 138553498501216))) (node (node (lf 647185) (lf 69823350956091) (lf 59930162339885) (lf 15033171975)) (node (lf 1261025489527685128) (lf 1925327) (lf 2097336) (lf 102266124582956)) (node (lf 56628540153895) (lf 122610110882003) (lf 3449251) (lf 15436636262)) (node (lf 62125695639569) (lf 8265145767599913156766) (lf 3391829) (lf 62125695639569))) (node (node (lf 2214731785) (lf 1581121) (lf 130307497500845) (lf 105563317338136)) (node (lf 51129237020685) (lf 1695823) (lf 25502392428) (lf 13087719478)) (node (lf 10920940892388331913224) (lf 14564368537) (lf 3277077) (lf 17046683720)) (node (lf 12550824099) (lf 1603340847951945796) (lf 3457381) (lf 12550824099)))) (node (node (node (lf 2483134469) (lf 12953526441) (lf 57731273498665) (lf 3391869)) (node (lf 46731190542357) (lf 55530236715013) (lf 62129856913457) (lf 10469572636)) (node (lf 35736342732825) (lf 14430150867) (lf 1153061709118554334) (lf 123157785346106)) (node (lf 11068532859376786292772) (lf 68725987057693) (lf 3195179) (lf 131955623329876))) (node (node (lf 40133852274697) (lf 2072763) (lf 62129722712165) (lf 12214919222)) (node (lf 47832447000599) (lf 12101424440460528091144) (lf 2056403) (lf 11274879016)) (node (lf 97867944738979) (lf 121510330785989) (lf 17248952545) (lf 138551351017536)) (node (lf 35737416622125) (lf 9298154428528259072156) (lf 3227973) (lf 138553766936676))) (node (node (lf 1187975) (lf 69823350956079) (lf 132507057873069) (lf 15436144742)) (node (lf 119307280507029) (lf 1679437) (lf 17114833147) (lf 13892943916)) (node (lf 100617059377319) (lf 119311441649815) (lf 3547567) (lf 16913031292)) (node (lf 97318390276241) (lf 1585320401457348688) (lf 3539285) (lf 97318390276241))) (node (node (lf 5436219409) (lf 175926223028256) (lf 1957999) (lf 13892780056)) (node (lf 2214846487) (lf 909391) (lf 208915598770268) (lf 116560447045686)) (node (lf 101166412513416) (lf 6376104027) (lf 3424537) (lf 14362992726)) (node (lf 12349489300) (lf 15839568068) (lf 3359083) (lf 12349489300)))) (node (node (node (lf 73735) (lf 1515689) (lf 62129454227529) (lf 3506557)) (node (lf 10537312403) (lf 97926681079912863791333380) (lf 13577312605488510795824) (lf 117658213859356)) (node (lf 35736342700049) (lf 14430134419) (lf 1148555359906676926) (lf 138550948364346)) (node (lf 15906250925) (lf 139103322218715) (lf 3178801) (lf 125358687682646))) (node (node (lf 79791760605864921497911300) (lf 1417373) (lf 59930565189677) (lf 1597575)) (node (lf 118209782145171) (lf 647245) (lf 1040487) (lf 117659019165736)) (node (lf 24741763391493) (lf 121510599237781) (lf 3162371) (lf 14227767363)) (node (lf 62126769446959) (lf 69825498701911) (lf 3424585) (lf 139653412798566))) (node (node (lf 1302663) (lf 106115691405495) (lf 139104396091621) (lf 16912539772)) (node (lf 7969822186296669536392) (lf 6241755205) (lf 17114816747) (lf 125355869110316)) (node (lf 8486285992611741450374) (lf 999917878962077846) (lf 3195149) (lf 1695816)) (node (lf 8855301943827497320592) (lf 1585320401323032608) (lf 3408225) (lf 8855301943827497320592))) (node (node (lf 14027071633) (lf 106115691389105) (lf 69826572574823) (lf 125354526933016)) (node (lf 6375596055) (lf 1958095) (lf 16980484317) (lf 126456051843126)) (node (lf 58827026571307) (lf 16846135515) (lf 3195163) (lf 15302516836)) (node (lf 855785096552530070) (lf 15839568068) (lf 3342703) (lf 855785096552530070))))) (node (node (node (node (lf 1204359) (lf 12416639145) (lf 15973802150) (lf 3506545)) (node (lf 10134659219) (lf 1630403) (lf 140203907735787) (lf 92369446043676)) (node (lf 14966579351) (lf 53331750363153) (lf 69826438225983) (lf 12482797626)) (node (lf 10994736881380318601250) (lf 68725718605909) (lf 3227943) (lf 16913129596))) (node (node (lf 1237127) (lf 1531963) (lf 7449960491) (lf 10201653272)) (node (lf 14295474325) (lf 56630687899719) (lf 141303419347121) (lf 138548935098396)) (node (lf 7084274890716363292816) (lf 186923151433796) (lf 17249067233) (lf 13893107776)) (node (lf 12819243183) (lf 123709890928797) (lf 3440961) (lf 125359358771296))) (node (node (lf 42334217805837) (lf 35738356244535) (lf 68727060930605) (lf 14228185172)) (node (lf 18143619751945) (lf 1679555) (lf 712759) (lf 138549740404776)) (node (lf 30239321546787) (lf 990909030104334484) (lf 3326211) (lf 15033983072)) (node (lf 62126769446957) (lf 140202833862871) (lf 3342667) (lf 62126769446957))) (node (node (lf 927837191354318982) (lf 140200551833759) (lf 132507057627309) (lf 94568200896536)) (node (lf 10404369013426501148690) (lf 14832738501) (lf 9372081034554964132026) (lf 102266795671606)) (node (lf 89464347790445215167578120) (lf 14564384921) (lf 3326223) (lf 15435874376)) (node (lf 12550856883) (lf 9445746396616225063072) (lf 3539297) (lf 12550856883)))) (node (node (node (lf 1597603) (lf 101717107875993) (lf 130857387475110) (lf 3187075)) (node (lf 15944596496403) (lf 55530505183301) (lf 8855513644349823500462) (lf 105563585773596)) (node (lf 35736342749209) (lf 101553901350691461298487312) (lf 141304358985919) (lf 13893058618)) (node (lf 59926672416805) (lf 53332555767837) (lf 3506473) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 1581243) (lf 16846282987) (lf 11275395112)) (node (lf 47830433718291) (lf 44535120437257) (lf 9445818464107209818288) (lf 102265856147496)) (node (lf 1306066984232058915) (lf 121510599237843) (lf 17249050849) (lf 125357211287616)) (node (lf 16040583343) (lf 139103053717661) (lf 3547567) (lf 139653010145376))) (node (node (lf 647199) (lf 35738356211759) (lf 68726792233005) (lf 15033491552)) (node (lf 1261025489527668744) (lf 1794243) (lf 17181638840) (lf 105564659515436)) (node (lf 88859811120685952352403462) (lf 119311441748119) (lf 3482023) (lf 16107044931)) (node (lf 62126769446929) (lf 9371954918371161129118) (lf 3424597) (lf 62126769446929))) (node (node (lf 3288473609) (lf 35738356162593) (lf 139104127393965) (lf 13087473688)) (node (lf 10478164982626875818004) (lf 663631) (lf 25502392412) (lf 12214403126)) (node (lf 101716705222823) (lf 15101272217) (lf 3211543) (lf 14227767375)) (node (lf 1515699) (lf 1603340847951945764) (lf 3506533) (lf 1515699)))) (node (node (node (lf 4630618117) (lf 12953526425) (lf 62129454243913) (lf 3416479)) (node (lf 46730922074117) (lf 55531042086981) (lf 13577312605488510992464) (lf 10469629980)) (node (lf 53328528777241) (lf 14698586323) (lf 1153061709118554302) (lf 125356808634426)) (node (lf 11068532859376786292748) (lf 68725718556749) (lf 3391789) (lf 138552693194836))) (node (node (lf 40134926016521) (lf 1581229) (lf 68727060930667) (lf 12482723847)) (node (lf 84023517546408279781031942) (lf 12101532526851584983048) (lf 2056371) (lf 11274936360)) (node (lf 24741763391523) (lf 121510330785941) (lf 17248952513) (lf 139650862661696)) (node (lf 62125695688749) (lf 1826911) (lf 3227975) (lf 139653278580836))) (node (node (lf 1302673) (lf 69823350956063) (lf 139104127639781) (lf 16107044871)) (node (lf 119307280507017) (lf 5436448837) (lf 16980599019) (lf 116559775957036)) (node (lf 127005875314855) (lf 999917878962176198) (lf 3178761) (lf 17046683715)) (node (lf 132503030833321) (lf 1585320401457348640) (lf 3211615) (lf 132503030833321))) (node (node (lf 82209907429036952849055752) (lf 1441187619047604256) (lf 62129856929895) (lf 116558433779736)) (node (lf 4228128799) (lf 1712335) (lf 17249050875) (lf 117659958689846)) (node (lf 828759099802173576) (lf 6241869851) (lf 3473689) (lf 15033172047)) (node (lf 1499191) (lf 1933541) (lf 3162479) (lf 1499191)))) (node (node (node (lf 188423) (lf 1515673) (lf 62129454227497) (lf 3539325)) (node (lf 14295408787) (lf 125908377247941) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 53328528744465) (lf 14698569875) (lf 17249067261) (lf 139650460008506)) (node (lf 4228259887) (lf 139103053766869) (lf 3359035) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 2072749) (lf 68726792478765) (lf 1105992)) (node (lf 6715326495144419672198) (lf 745551) (lf 1040471) (lf 123156577386536)) (node (lf 55528357437477) (lf 119311307415701) (lf 3187075) (lf 14228676692)) (node (lf 35737416605737) (lf 53332690001951) (lf 3457353) (lf 138554572243056))) (node (node (lf 1433735) (lf 140200551866551) (lf 132507057823949) (lf 17046683655)) (node (lf 32437673631771) (lf 5167947789) (lf 17114816731) (lf 126455380754476)) (node (lf 8486322024707295297670) (lf 999917328870719638) (lf 3162383) (lf 14227767368)) (node (lf 1499315) (lf 9445746397716005191888) (lf 3440993) (lf 1499315))) (node (node (lf 14027202705) (lf 141300197744817) (lf 62129856897071) (lf 126454038577176)) (node (lf 10805829783) (lf 1712209) (lf 1153060609606910172) (lf 131953610063926)) (node (lf 32438613270563) (lf 1810525) (lf 3391773) (lf 15436734566)) (node (lf 828762948696850582) (lf 1892455) (lf 3408241) (lf 828762948696850582))))) (node (node (node (node (lf 1335431) (lf 12416639129) (lf 130857387475110) (lf 3539313)) (node (lf 10403111059) (lf 1728707) (lf 140203907735783) (lf 94568469331996)) (node (lf 14966841503) (lf 62127843385361) (lf 1720444884026638398) (lf 13087752250)) (node (lf 1053937981860438178) (lf 68725718605853) (lf 3408169) (lf 17046683727))) (node (node (lf 1368199) (lf 172627486793770) (lf 1630363545496281130) (lf 10469212167)) (node (lf 954848893111279762) (lf 98531217821735768159698950) (lf 1153054011731837136) (lf 139648446742556)) (node (lf 1335331) (lf 186923151433748) (lf 17249067201) (lf 116561118134336)) (node (lf 11745452199) (lf 139103322218701) (lf 3473729) (lf 126458870415456))) (node (node (lf 9887797112474236461060) (lf 35738356244527) (lf 68726792429645) (lf 14362001415)) (node (lf 1261025489527685140) (lf 1925325) (lf 17248755897) (lf 139649252048936)) (node (lf 30239724216359) (lf 990910679573102740) (lf 3350935) (lf 15301640259)) (node (lf 35737416572945) (lf 140202699612375) (lf 3178833) (lf 35737416572945))) (node (node (lf 1187857) (lf 7084410014100092207262) (lf 139104127590605) (lf 100065759117336)) (node (lf 1286173) (lf 15906480325) (lf 2072701) (lf 105565330604086)) (node (lf 10920940888539839889416) (lf 15101272277) (lf 3490065) (lf 16107044936)) (node (lf 12282388643) (lf 1876069) (lf 3391845) (lf 12282388643)))) (node (node (node (lf 106663500726406) (lf 12416639145) (lf 62129454243941) (lf 3219847)) (node (lf 46730922074131) (lf 55531042054213) (lf 9372026984762365821102) (lf 10469531676)) (node (lf 53328528793625) (lf 132506252353741) (lf 141304358887615) (lf 116560715481146)) (node (lf 59926672416781) (lf 68725987057741) (lf 3522857) (lf 125358553464916))) (node (node (lf 40133852209157) (lf 1532077) (lf 16040943787) (lf 11543830572)) (node (lf 30238650343447) (lf 57729259970569) (lf 1153054011731607728) (lf 105564391079976)) (node (lf 11476983971) (lf 119311307530437) (lf 17249050817) (lf 126456722931776)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3178821) (lf 126459138850916))) (node (node (lf 647215) (lf 35738356211743) (lf 132507057873125) (lf 15301640199)) (node (lf 84122774184073) (lf 1925339) (lf 1769656) (lf 13087637548)) (node (lf 100616656707747) (lf 122610110881991) (lf 3514795) (lf 16107724912)) (node (lf 91882494582086001678942224) (lf 1843297) (lf 3473749) (lf 91882494582086001678942224))) (node (node (lf 5435957257) (lf 1441187619047604256) (lf 9298240007368015970476) (lf 10201137176)) (node (lf 10478164982626875768844) (lf 647239) (lf 208915598770268) (lf 12214460470)) (node (lf 828759099802173576) (lf 1008925627905638552) (lf 3375385) (lf 14228774996)) (node (lf 12416606357) (lf 1603338648727093284) (lf 3539301) (lf 12416606357)))) (node (node (node (lf 2483200005) (lf 1581241) (lf 62129454243881) (lf 3441021)) (node (lf 10182981046450943836164) (lf 55531042021381) (lf 13577312605488510992432) (lf 13892812828)) (node (lf 53328528777233) (lf 14295916691) (lf 1153061709118423230) (lf 126456320278586)) (node (lf 11068532859376786243596) (lf 68725718556701) (lf 3440941) (lf 139652204838996))) (node (node (lf 40134926082057) (lf 1581213) (lf 62129722712109) (lf 12483354682)) (node (lf 100615985504407) (lf 12101532530700077023240) (lf 1728691) (lf 13892911144)) (node (lf 55528088969251) (lf 117112149942421) (lf 17248821441) (lf 1597512)) (node (lf 35737416622121) (lf 53332690034775) (lf 3342663) (lf 131956831289446))) (node (node (lf 1433745) (lf 69823216705567) (lf 130307900350637) (lf 16107233392)) (node (lf 119307280490633) (lf 6241787981) (lf 16980599003) (lf 117659287601196)) (node (lf 127005875298467) (lf 999917878962176150) (lf 3211529) (lf 17047249022)) (node (lf 132504104607889) (lf 12986944728738600452128) (lf 3342687) (lf 132504104607889))) (node (node (lf 10805715081) (lf 1441187619047604256) (lf 69826572574827) (lf 117657945423896)) (node (lf 4228112411) (lf 1695943) (lf 141304224653533) (lf 123157516910646)) (node (lf 101166882300040) (lf 6376087579) (lf 3490073) (lf 15034081376)) (node (lf 34638307581975) (lf 15839568068) (lf 3211631) (lf 34638307581975)))) (node (node (node (lf 319495) (lf 12953526441) (lf 57731139051561) (lf 3359103)) (node (lf 10537345173) (lf 116561924366530) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 53330676293657) (lf 8043744303020015894674) (lf 141304359002353) (lf 13087801408)) (node (lf 7449468971) (lf 121510733455517) (lf 3277119) (lf 131955757547606))) (node (node (lf 83572548509830) (lf 2072733) (lf 68727060930661) (lf 1695751)) (node (lf 7895918115861830975622) (lf 876623) (lf 1040439) (lf 125355600674856)) (node (lf 55528088969221) (lf 990910679573217476) (lf 3195139) (lf 14362001475)) (node (lf 26941055115281) (lf 69825498701855) (lf 3539273) (lf 139654083887216))) (node (node (lf 1433759) (lf 140200551866543) (lf 132507057823917) (lf 17046757502)) (node (lf 32437539397651) (lf 7315628109) (lf 17114816699) (lf 131952938975276)) (node (lf 1384489) (lf 123709622509781) (lf 3211535) (lf 14362001480)) (node (lf 1532083) (lf 9445746397716005191840) (lf 3473761) (lf 1532083))) (node (node (lf 1543675923) (lf 565315) (lf 69826572574767) (lf 131951596797976)) (node (lf 12819112095) (lf 53331750395977) (lf 2089087) (lf 138550679928886)) (node (lf 58826892337187) (lf 53332555817045) (lf 3522845) (lf 16107044943)) (node (lf 855785096552431766) (lf 61029808136231) (lf 3441009) (lf 855785096552431766))))) (node (node (node (node (lf 1335443) (lf 1515703) (lf 15503769766) (lf 3252619)) (node (lf 14161207443) (lf 1613893) (lf 140203907735727) (lf 100066027552796)) (node (lf 1318945) (lf 62128917192721) (lf 141304358985967) (lf 12482838586)) (node (lf 1053944579064430763) (lf 53332555767885) (lf 3424553) (lf 17047347326))) (node (node (lf 1630343) (lf 172627486793754) (lf 16040960235) (lf 10470088732)) (node (lf 1237015) (lf 963883583311200390) (lf 1153054011731837104) (lf 94569274638376)) (node (lf 2617548835) (lf 186922681532436) (lf 141304358904033) (lf 117660629778496)) (node (lf 12819226791) (lf 139103322218653) (lf 3506497) (lf 131956428636256))) (node (node (lf 9887797121270329483268) (lf 35738356244511) (lf 68726792429613) (lf 14362402902)) (node (lf 1261021641035644936) (lf 1794255) (lf 2097368) (lf 100067101294636)) (node (lf 56628003282983) (lf 1761367) (lf 3416479) (lf 15302418532)) (node (lf 62126769446953) (lf 140202699579551) (lf 3244369) (lf 62126769446953))) (node (node (lf 1140957193) (lf 9371810785588751483038) (lf 139104127590573) (lf 102264782405656)) (node (lf 51129237069845) (lf 15906611405) (lf 208915598770268) (lf 12214362166)) (node (lf 10920940892388331929608) (lf 123709622493337) (lf 3358995) (lf 16912449608)) (node (lf 12282388627) (lf 59930162274341) (lf 3424613) (lf 12282388627)))) (node (node (node (lf 872488965) (lf 12416639129) (lf 57731273498697) (lf 3375485)) (node (lf 15944596496389) (lf 46734143692805) (lf 1974385) (lf 13087506460)) (node (lf 53330676293663) (lf 1080978823360118928) (lf 141304358756543) (lf 117660227125306)) (node (lf 11068262641749675245580) (lf 53332555702301) (lf 3162411) (lf 126458065109076))) (node (node (lf 22541666230281) (lf 1532061) (lf 1941613) (lf 12214255623)) (node (lf 47830836387863) (lf 12101532530700077023300) (lf 1153054011597390000) (lf 11274838056)) (node (lf 12013854883) (lf 119311307530389) (lf 141304224686305) (lf 131954281152576)) (node (lf 26941189365801) (lf 9298167940976811278492) (lf 3195205) (lf 131956697071716))) (node (node (lf 9961593105864873607174) (lf 69823350956087) (lf 139104396091627) (lf 15301927012)) (node (lf 101715094462613) (lf 1053962173398220994) (lf 17181638840) (lf 11543314476)) (node (lf 127004935774371) (lf 122610110881943) (lf 3522821) (lf 16912449603)) (node (lf 132504104607919) (lf 53332690051153) (lf 3490133) (lf 132504104607919))) (node (node (lf 5436088337) (lf 175926223028272) (lf 9298226494919463764140) (lf 10201194520)) (node (lf 2214846491) (lf 778319) (lf 208915598770268) (lf 13893025846)) (node (lf 101166882300070) (lf 1794139) (lf 3408153) (lf 14362001487)) (node (lf 1515669) (lf 13134568226422339960868) (lf 3359079) (lf 1515669)))) (node (node (node (lf 78582687194285503361908741) (lf 12416524441) (lf 57731273269289) (lf 3473789)) (node (lf 10268876947) (lf 97926090784102505085681668) (lf 111225344864161882050265136) (lf 116558702215196)) (node (lf 53330676293661) (lf 14698602707) (lf 1153061708313116862) (lf 131953878499386)) (node (lf 11879686315) (lf 123709890978005) (lf 3522861) (lf 123159664394326))) (node (node (lf 79791760533807327459983364) (lf 2072769) (lf 68726792478821) (lf 12886007872)) (node (lf 118209782161559) (lf 12101532530700077006856) (lf 16778936498) (lf 116559507521576)) (node (lf 55528357404707) (lf 121510599237829) (lf 9482770506746634698944) (lf 1695939)) (node (lf 62125695688745) (lf 69825498701915) (lf 3408201) (lf 138553901154406))) (node (node (lf 1695889) (lf 96114251522628260181950494) (lf 139104127639725) (lf 16912449543)) (node (lf 7969822190145161576596) (lf 5436448781) (lf 16980598971) (lf 123156845821996)) (node (lf 6715398561535624495238) (lf 972895731106496662) (lf 3178765) (lf 647240)) (node (lf 7084346957107568115856) (lf 1585320401457250336) (lf 3375457) (lf 7084346957107568115856))) (node (node (lf 11879456905) (lf 175926222913568) (lf 62129856929839) (lf 123155503644696)) (node (lf 4228112407) (lf 1827023) (lf 17249050845) (lf 125356540198966)) (node (lf 32438747504683) (lf 14967087323) (lf 3522841) (lf 15301640271)) (node (lf 855785096552530086) (lf 1876164) (lf 3285391) (lf 855785096552530086)))) (node (node (node (lf 581639) (lf 12953526425) (lf 62129453998121) (lf 3383707)) (node (lf 117108525703317) (lf 125358017388738) (lf 141303419363565) (lf 126454307012636)) (node (lf 53330676293649) (lf 1744981) (lf 141304359002337) (lf 12885491776)) (node (lf 4228243495) (lf 123709890928845) (lf 3375425) (lf 138552827412566))) (node (node (lf 24740957921293) (lf 1135012671697289372) (lf 62129722662957) (lf 1695879)) (node (lf 1253401) (lf 12175328519692063703106) (lf 843863) (lf 126455112319016)) (node (lf 55528357404677) (lf 990910679573217428) (lf 3227907) (lf 14362894422)) (node (lf 62125695672361) (lf 105785658223678075989245982) (lf 3195211) (lf 139654889193596))) (node (node (lf 1695903) (lf 140200551866527) (lf 139104396091597) (lf 85772107743256)) (node (lf 50031738724379) (lf 14027432133) (lf 16846250171) (lf 138550008840236)) (node (lf 57727649128487) (lf 14564384981) (lf 3244303) (lf 15033172040)) (node (lf 1466531) (lf 9445746397716005126304) (lf 3490145) (lf 1466531))) (node (node (lf 1812127763) (lf 581699) (lf 110621361578709332299202606) (lf 138548666662936)) (node (lf 10671579287) (lf 62128917192781) (lf 8523735103) (lf 139650191573046)) (node (lf 58827831877675) (lf 68725987057755) (lf 3178785) (lf 16107823216)) (node (lf 855784546461073558) (lf 13208364209916567142438) (lf 3457393) (lf 855784546461073558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0617f838f07b1 0x1c343e1c28d0645 0x13323e2c7070e26 0x1f2636087c78432) (w 0x7342ad860b0b31 0x15142a141cd809e 0x10bc1f945438002 0x14fc30385c08b33)) (q (w 0x99229fc001057e 0xfca029c05300aa 0x184c2e4405588b2 0xe6c1d482ce8f97) (w 0x16a62a885a88f9b 0x15723e7c6010bd1 0x4027853d0c1a 0x10406e80db0fa3))) (q (q (w 0x13223e9c0ed01d6 0x18242d147d5840e 0x1f6610281f08faf 0x17ba3edc4c10dd5) (w 0x86426445ef8c3e 0x1f7e0ed84b68fbb 0x8143f0c0a103e1 0x2740f847e383b6)) (q (w 0x1f9e1b484ca8fcb 0x16843f4c6130c21 0x9c43f6c4eb0fd7 0x1fc630985a08fdf) (w 0x1fba3f9c7eb04e1 0x6b425747f5823a 0x15362a685ce8fef 0x1d722e7c11d04e1)))) (q (q (q (w 0xec0b947f986c6 0x5ce22e83f28077 0x13223fdc21b0991 0xe441e947fd842a) (w 0x13c2a285628fff 0x154a2b1c5b50a8b 0x13c01c855b0c16 0x20061ca83248b6b)) (q (w 0x183a401c39509d5 0x184c2b748058c3e 0x20261888352900f 0xfc2405c313096d) (w 0x54c203480d8536 0x20460888276901f 0x7e2409c3b907a5 0x187c30e481583b6))) (q (q (w 0xe2c08b83d28c3b 0x20661b184cc902f 0x206e19f84b503e1 0x100240ec7e90bf5) (w 0xc441ab481f884e 0x208e30985d89043 0x209e1e988258c22 0x86c414c3690999)) (q (w 0x177e2f085de9057 0x20be1e9882d8b4e 0xcfa418c7eb04ed 0xe8c19f48338742) (w 0x20de22a83f2906b 0xd0241cc32d07ed 0x40405e483b850e 0x7c241ec1f703f6))))) (q (q (q (q (w 0x16fa41fc1db040e 0x13c15f855d0c1a 0x210e1af84ca9083 0x1e52422c2070995) (w 0x32423c78b0a46 0x179a382c7050c6a 0x16562ca85e78c12 0x2126321876d00c5)) (q (w 0x32425c52b099d 0x1fc42bd473b8e76 0x164630685908fe3 0xf64411c8230b91) (w 0x164e3098592909b 0x21322bcc60d0af1 0xc4c19f484f8716 0x6542ca83ee90a3))) (q (q (w 0x184c2f24595888e 0xfbc42ac5fb10a7 0x15442be4857893a 0x216607e80628afb) (w 0x216e2f486010b99 0x185a42ec5d907b1 0x111c274485f8c02 0x218e26e822890c3)) (q (w 0x1f82432c24304d9 0x12142894867842e 0x21ae26884fa90d3 0x5d2436c15302e1) (w 0x184c2bd486f83a6 0x119e23383f28af7 0x18a438c51b098d 0xe241ec487382a2)))) (q (q (q (w 0xdd41b983d490eb 0x134c26a82ce87ab 0x21762a3885c90ef 0x1efa43cc25b03f1) (w 0xcfa43dc4d709ba 0x14521d5c3ab0622 0x21fe28f887d8786 0x97612e825f00c5)) (q (w 0x97e2a385c9064d 0x12722dfc5bf057d 0x11e4249488190aa 0x172e30485ca9107) (w 0x1fac13948858c2a 0x1272443c24309d6 0x14f2444c1cb060e 0x73c031488b8c1a))) (q (q (w 0x134443441cf83aa 0x21a60a9840283ab 0x12da446c44d07e1 0x20142cd488f8856) (w 0x2246127826e900b 0x1672449c3130685 0x13c12b85610bee 0x48401a830884af)) (q (w 0x156c29d857f0b8a 0x5840b4819f009e 0xe6c449406f80de 0x158641884e88a77) (w 0x14cc264459d823a 0x10440a481609127 0x225e2f283ea912b 0x13a444cc7eb04dd)))))) (q (q (q (q (q (w 0x70c221889b8486 0x227e05b81fa913b 0x228620f83010569 0x9b4451c7d70ae1) (w 0x15d62f08574914b 0x7da453c13902d1 0x11941f948a9829a 0x22b61b584ca9157)) (q (w 0x44c457c0350195 0x22ce1b184ca9163 0xc9a45ac28d0651 0x10fc1f548b7851a) (w 0x22ee1c588b49173 0xfba45ec11d0189 0xd5a45fc28d0832 0x214c2c248c1816e))) (q (q (w 0x172640385c89187 0x201e2c486010ae5 0x9c22f2c5e507d9 0x170415f48c58222) (w 0x231e18083d88b83 0x6ec340803502d1 0x1f74370821b0d8a 0x13cc11d87330992)) (q (w 0x17942a38585046e 0x16e22a3c4d1051a 0xadc13a85e58fae 0x1b82464c301023a) (w 0x151c268813b0476 0x1b1427987dc8a8f 0x161a2a3c4d10a8e 0x232e13a87d78fae)))) (q (q (q (w 0x8f435248cd82d2 0x234629587aa919f 0x1b14469c5290fb9 0x151c20c841d0f7a) (w 0x20b41ec454789a2 0x1e1c455887691ab 0x13442a387b30eaa 0x235e04888b08a8f)) (q (w 0x5a246cc6090b0d 0x14b426448db8fae 0x13442a3876891bb 0x237e0a981f68a8f) (w 0x156a470c4c10dfd 0x238e02785c50c16 0xcf2472c54b0b11 0x1cca1f1c3e305be))) (q (q (w 0x1a9408888e7846e 0xf8a474c4d1047a 0x239a1b3c4b106ce 0x1eac11e86a5022e) (w 0x21dc474868106ce 0x1d542a387950f9a 0x41c268878709a6 0x2841b4833e820f)) (q (w 0x151c3ca87cd0962 0x13443c384d30eaa 0x1ecc232880c86cf 0x1da43ee86c5083a) (w 0x1e543aa878710ee 0x13221f1c4d10a8e 0x12c41a1880d83de 0x151c3ca84d30f9a))))) (q (q (q (q (w 0x1f3626887550f0e 0x29c37f820703f1 0x9b406482410486 0x15242a585a30ae6) (w 0x4ec0b485870b12 0x8ec39986e10376 0x1da43d98035046e 0x1c6c25987cd0536)) (q (w 0x1d543c3887709ae 0x1a0408385470f2a 0x41e1f184d106ce 0x1b121b3c55d009d) (w 0x41e26881070fba 0x15c21f1c5510aed 0x13cc08344d78c12 0x152621e84e889e7))) (q (q (w 0xfda2a5c85f0bd1 0x44c1ec45518676 0x15c60a6883c8abb 0x13a42bbc81d0939) (w 0x16261b084ca8b0f 0x221419245e98a6a 0xfe242fc4ef0f9b 0x23a61438877885e)) (q (w 0x1f42475c28d07d1 0xc92476c0ad0152 0x12d41a048ef8712 0x221427548f183e2) (w 0x216247ac8ef11e7 0x21660fd81f9034e 0x225a47bc3030569 0x230c1f546138c26)))) (q (q (q (w 0x9da44ac411112a 0x205244bc0c91146 0x170c15f4815840e 0x170e1c884ea857f) (w 0x1846180885d0c21 0x21763d084c30dfd 0x1cb247cc4850801 0x181c2d848fb8802)) (q (w 0x182c29c80008b63 0x29c1d983548a73 0x23fe31a806291fb 0x1272480c4850805) (w 0x110c3d749038602 0xbcc2564905888e 0x98c031490785f2 0x2d4439426384c2))) (q (q (w 0xfd205ac1f903ee 0xee43874873850e 0xec2484c7110e36 0x126a1d8c2c1058e) (w 0x182c2bf490b88e2 0x22822bfc04f0ab6 0x1c2c47f490d8542 0x243e3e684ea91ff)) (q (w 0x2446011802503fd 0x5922cdc61f0b35 0xa3415949138292 0x14f629e8000922b) (w 0x15aa48bc4dd0a31 0xf722b5c0011116 0xa0c15443dd8786 0xa9e14182a68553))))))) (q (q (q (q (q (q (w 0x12321e4c2f70791 0xa0414f448d85f2 0xc76142831c853f 0x56a1e5c2f70795) (w 0x940ab415b804a 0x122e17c848a82af 0x2ea0acc02502b1 0x8c05e40bb8046)) (q (w 0xc3e179830e817b 0xa72010c0210079 0x874449403d8502 0x222e12d8916853b) (w 0xc2a059c01b0165 0xbac184430b85d6 0xa9600f82a48613 0xe201bc019006d))) (q (q (w 0x9f414b40398032 0xefe17783be852f 0xa62240c2f10901 0x740a5429984fa) (w 0x11fe178847e8297 0x23b22dac0190b69 0x82c05a48ed8036 0x1be175806e816b)) (q (w 0x5a000c5410001 0x157c02740178a9e 0x13e2ad804e8a83 0x202039c56500e5) (w 0x160409540818ace 0x10962f884248257 0x4aa040c61f0101 0x187c212412b8c3e)))) (q (q (q (w 0x153e30085ba884b 0x1ca2adc6010bfd 0x18242dc40738bc2 0x15962d585968abf) (w 0x5a2b3c5ab0b19 0x182c2c740178b56 0x163630585f28b03 0x1562027c60b009d)) (q (w 0x18342d745598c1a 0x14f6306853c8b1f 0x16ca2cbc60d0b7d 0x181c2c145ab8c0e) (w 0x62fb80008b07 0x32140c2810019 0xa1400642c38586 0xa0e141800c850b))) (q (q (w 0x32165c2cb0019 0x1cd400645af8e6e 0x16e6366800c8b67 0x322ddc7550019) (w 0x1a3c00645bf8e8e 0x17c63a4800c8bc3 0x322f9c73f0019 0x1ba400645f78e3a)) (q (w 0x1806335800c8bff 0x32303c7510019 0x1d3400646098e86 0x2600482ce801b) (w 0xb3a005c00b059d 0x9fc15242cf8c72 0x18fc2d742a585da 0xaa617a82a88b5f))))) (q (q (q (q (w 0xa0a153c2f5054d 0x18fc1674283804e 0x16ce31d85b2859f 0x16ea2dcc62d0b71) (w 0x193c2df45bb8cba 0x178631385e08b7f 0x17ca2f8c6510be1 0x190c39d45f38c8e)) (q (w 0x17de31b85f68c17 0x18022ffc6310bfd 0x196430346018c46 0x182632586088c0f) (w 0x1ba006c6550019 0x242fb406f81e6 0x187e14083428c1b 0x1b02311c0090c15))) (q (q (w 0x218a313c6bd087a 0x1752316c1e304b6 0x10cc42045d58a8a 0x122420046398372) (w 0x18ee09d81688913 0x1ca31fc52b098d 0x2372321c03f0606 0x14a42634647842a)) (q (w 0xfcc172803c8c97 0x70c24e42e587ee 0x195609d88b88c9f 0xa92335c0350dd5) (w 0x5922b1c2ed0ac6 0x1cba347c1430266 0x23642fe46cd842a 0x6fc24e46e9893a)))) (q (q (q (w 0x1cd610a84ca8e3b 0xfaa39bc4bd020d 0x50c476473b8276 0x9041d985148e7f) (w 0x1cfe0a2873e8e87 0x188a3a3c4c30ce9 0xd445046238016 0x1e4a3a6c2a10e93)) (q (w 0xe2c19247518476 0x2c00485e08eab 0x1d363a6869090c7 0x22e600580090e09) (w 0x12da48bc1bb04dd 0xc841ec491983be 0x22bc48ec2b71237 0x247e01a841f0602))) (q (q (w 0x9c26084070ca1 0x47448f4651804a 0x248e29484c89243 0x1e1a48ac41d1229) (w 0x247c3b34925897a 0x169c26b855f0bbe 0x4740e382750b46 0x77c30349278f76)) (q (w 0x24ae261879e9253 0xd40e3841f1191 0x24be21f88be925b 0x1cca498c4c30e1d) (w 0x2c3064933897a 0x107c38f460d8e46 0x24de1b084c6926b 0x24e6296851b0e65)))))) (q (q (q (q (q (w 0x65249dc0090b7d 0x20249ec1bd007e 0xc5c25b40818152 0xd420f81688153) (w 0xedc1de8840862f 0x25062af85fc927f 0x100414382a1055d 0x126c217847107e2)) (q (w 0x250e2a7855b093a 0xf624a2c4bb0ce9 0x3a40ca49478bbe 0x11c424a49498cbe) (w 0xc0442b494b885e 0x123242bc1bf087e 0x253620084070352 0x24824a7c4bb0de5))) (q (q (w 0x177c2d1855f09ae 0x8ec36b49218b4e 0x254e10384cc92a3 0x25563ae84bb0ed1) (w 0x180a3aac0910ea9 0x248413b49578bbe 0x16843e5875492b3 0x474490827492b7)) (q (w 0x242ff495d838e 0x1a6a4afc6ef0016 0x2f24b0c11d0222 0x7ec08089638106) (w 0x29c063496583ee 0x5040f881fb0112 0xf8c4b3c1db02ce 0x1f2c45a49698ace)))) (q (q (q (w 0x17b41f6496b8ade 0xe2c4b588d692db 0x94c2a0496b8122 0x64063496f84a2) (w 0x2c00649718036 0x82426449738012 0x25de12488c492eb 0x240a4bcc5830295)) (q (w 0x90440a497b883e 0x24843b3497d814e 0x24860e3811d04ee 0x25660e3811d12b1) (w 0x7c24bfc53312e9 0x135c45789818112 0x92408e82710b46 0x148429887bf0f52))) (q (q (w 0x260e103876703b6 0x1aa24c2c3bd0ac5 0x15ac0594987897a 0x42c07c80c48167) (w 0x6d4122826e8ad7 0x262e13e83269313 0xb6619282d9064d 0x263617f838707a1)) (q (w 0x9c24c7c285096d 0x1a124c8c5750b4e 0xca24c9c23b047a 0x126a16ac2d505a6) (w 0x1a2a4cac2eb05e2 0x3224cbc237047a 0x197a4ccc01b0032 0x45c138499b847a))))) (q (q (q (q (w 0x52e093814a933b 0x267e01781190195 0x1b2a09ac13507d5 0x24ea4d0c1bf038e) (w 0x1ebc3bc845f0016 0x25ce3bf89729277 0x25ca4d1c45908ca 0x24ea235c46108d6)) (q (w 0x116427d493b9346 0x188e3b6862292e7 0x1e0c00580090c0d 0x238e4718308934b) (w 0x59a4d3c0350ecd 0x5a2093c169024e 0x15024d4c02b027a 0xac45345418232))) (q (q (w 0x26ae0e186a6914f 0x21024d6c95b04e1 0x19363bb87450c9a 0x1d164b8898b1081) (w 0xf423bbc2390da5 0xad24b8c2eb05de 0x264304498b806a 0x8cc34249af8d36)) (q (w 0x8e436b49b1846a 0x8e436e49b38d36 0x46413b49b58d42 0x1d0442049b7838a) (w 0x1d2c42049b98c92 0x1d4c42049bb8ca6 0x1f2c19249bd8cb6 0x27060ef85ba937f)))) (q (q (q (w 0xfb24e1c2390cc5 0x1c1214ac295027a 0x13a24e2c1e103be 0x1f2c3e249c78fd2) (w 0x6d4128826e9393 0x273608e82769397 0x7d40b349cf8376 0x110c11986c893a3)) (q (w 0x1894346884093a7 0x1a3611c86ca8c4b 0x275624184d90a21 0x63a4ebc0990c15) (w 0x3e41e9418f8266 0xa3438340f181e2 0x24c437140f987d2 0x276e14383f693b3))) (q (q (w 0x277634f80990be1 0x26e24efc1bb0b39 0x172c19149b98ee6 0x166427449e18c2a) (w 0x18542e5832893c7 0xe543e6880293cb 0x13aa4f3c0910f9b 0x78425b49e98fd2)) (q (w 0x71c2ce431b8636 0x71c41884ea8b3b 0xe243fa49eb823a 0xadc2af86148feb) (w 0x27b61c4830109ce 0x26124f7c5250991 0xf440db81c908f2 0x177c450849d0926)))))))) (q (q (q (q (q (q (q (w 0x185c30c855f0ab6 0xc0420f84e70c2a 0xd414689ec8393 0x27aa4c2c43d0836) (w 0x44c43a49ed8712 0x42407549f18602 0x46c43a410981b6 0x20944f849f3860e)) (q (w 0x71c40849f59006 0x27de0ed81f09023 0x27e63d285e90f35 0x27ee22181bf0b0d) (w 0x27f60488111115d 0x101c20081a902ad 0x27fe223873a82af 0x2441ca89e51005))) (q (q (w 0x18542e587c293cb 0x20fa500c38909d6 0x28160658a038112 0x124a2cec43d0b39) (w 0x1002503c4e9103a 0x1854238855f121a 0xc0420f84e9140e 0x1f3c30b84e8921b)) (q (w 0x282e4ff84471413 0x2836274881d0929 0x13c2507c2350d11 0xf0c4044a119062) (w 0x2bc05587d09427 0x76c10281fa8157 0x1f4621c873a815f 0x170204fc09f067d)))) (q (q (q (w 0x15641b34a158b56 0x3ac07680f5008e 0x285e10484ca81eb 0x61250cc531098d) (w 0x20220c2c1a5025a 0x1fac27441a586be 0x70c22182731437 0x287e2ad85a4943b)) (q (w 0x9c2510c273093a 0xada511c24d021e 0xea445c4a25806a 0x28a60838972944f) (w 0x7c246dc8db04ed 0x77c14049c5938a 0x7c44788a2b83c2 0x28be3eb8166945b))) (q (q (w 0x22e240fc81f07e5 0x28c6385845308ca 0xa7e19f82e3053d 0xc5a519ca1f04ed) (w 0x153c2ee4a35838e 0x28e628d84ca946f 0x255e1ec89570939 0xd40b488070191)) (q (w 0x86c4564a3b883a 0x28f628d8512915b 0x31251fc2e50e25 0x134425b4a418226) (w 0x1c2c1cd8a269487 0x291618884b6944f 0x1f52523c52b126d 0x140c1eb4a498a36))))) (q (q (q (q (w 0x168c2ed849b04ea 0x32c2b984d70ab6 0x71c01a8301083e 0x45c4ab4a4b823a) (w 0x132a4abc38b0602 0x26c3824a4d86ca 0x1f1618f87c48e0b 0x1aac058820d0dc5)) (q (w 0x17441f189fd018a 0x1a240488111064e 0x312527c28d047a 0x172608883250b92) (w 0x1c34528c365098d 0x29562b3831694a7 0x8643554a578bda 0x296e3ee86aa94b3))) (q (q (w 0x1c4a52ec31f05c9 0x1c3c3808a5d149e 0xdac33384c9126e 0x294c29584c70e0e) (w 0x14ac26482150a56 0x1c341b48666949f 0x297e08e827494a7 0x59c45083fd0e29)) (q (w 0xc0401a849b1286 0x298610d87e69143 0x18142b38a350cce 0x4ec3838301093a) (w 0x298e36481c70836 0x199c3448369013d 0x1c1a04fc11d022e 0x9dc2d2855b12f6)))) (q (q (q (w 0x13e45188313013e 0x71c5278711085e 0x27e1f986470e02 0x8ec364843f14c5) (w 0x293c388809f0e26 0x125204fc6470e02 0x231c38344f9887e 0x45c13b85a70bbe)) (q (w 0x1c4411e86890716 0x191c38081c7149e 0x126a04fc09f0e1a 0x9d2531c301083e) (w 0x9041eb8a65905a 0x299e28885130766 0x1c5a04fc09f14b5 0xdb252dc09f00aa))) (q (q (w 0x7ac5138a430692 0x144c28a84fb0906 0x904127871b020e 0x1c5c3238701149e) (w 0x120e26387fb013e 0xcac136895b0e19 0x1b2434484b70376 0x13ec11d823d03d6)) (q (w 0x1c443fd8667023a 0x1cdc3238701149e 0x24c2195c4c70906 0x1c6c2428511078a) (w 0x4ec44a8715097a 0x22e436484d50376 0x10bc227845f08c2 0x27c38b870b0656)))))) (q (q (q (q (q (w 0x1c4c37186470e02 0x86410386ab14b6 0x21541f4409f8992 0x1186188833c8657) (w 0x157c2ef891d0195 0x18142fe860307c6 0xa344a187128907 0x1c5413a88c90b4a)) (q (w 0x120c24d84790a06 0xc0408e81cb0062 0xf6451b82ae8907 0x158c49f83870512) (w 0xee423c847d08ea 0x158a281c301077a 0x156c157849b0372 0x6e413a47378a9e))) (q (q (w 0xfcc389485584a2 0x124c2178431112b 0x24fc157855f0bfa 0xf641c388550ac6) (w 0xee439b85a50bba 0x18cc2818301077a 0x120c25c87090e06 0x1c041b18667023a)) (q (w 0x1c1c1af870d0c8e 0x146c38d84cd1212 0x1c4404f85290e2e 0x21dc2494483949e) (w 0xa341fb87128a07 0x1c1c3868483050e 0x293c28d890906be 0x1c4a241c09f099a)))) (q (q (q (w 0x140e143828d0a06 0xd7c39bc4bb0e1d 0x1c1c15b85030e1a 0x71c35581750052) (w 0x176c2af849b035a 0x17761eb85dd0ab6 0x21de0a984bd0dc5 0x21dc35581c704ed)) (q (w 0x11c423c87150806 0xf5c2f185a90bba 0x232618087068bbb 0x208c19145dd8bba) (w 0xe1c144898d123b 0x199c1b187369287 0x1c4424185dd023a 0x14a428d871b0e2e))) (q (q (w 0x133452786470e02 0x166424c4483813e 0x141431085dd8ab6 0x1c4c128847d0372) (w 0x1b8c1a881fc8c43 0x101c120824f054e 0x178c2d4887704ea 0xd9c08f81cb07ae)) (q (w 0x18d431987090c42 0x256e1a884068c43 0x93c371815303fa 0x246c15841fd8482) (w 0x135c2af85df0196 0xc413a85a30b4e 0x246e08e83010396 0x6e442a85dd0b49))))) (q (q (q (q (w 0x7f448d893f08fa 0xa94333870d023a 0x24241dc836306be 0x17042cb85ab0c42) (w 0x1c6c31987030e12 0x1c5438987110602 0x9d450f84988bbb 0xd8c0fe8667023a)) (q (w 0x1b240e184bb0e1e 0x177423a859908ce 0x107c38987150d56 0x1c4418084190826) (w 0x14a428d871b0e2e 0x133452786470e02 0x17763838483013e 0xf4408e837d14a5))) (q (q (w 0x28c4439462187ae 0x10641be87130646 0x1c3c1af87070e1a 0x18842ec84bb0f96) (w 0x1c441b783b71192 0x14a428d871b0e2e 0x133452786470e02 0x1c1a1b7c483013e)) (q (w 0x14a438b87111286 0x101a310c09f149e 0x107c38a86ab10ee 0xd7c38382a70826) (w 0x1c5c31a86210e1a 0x1334294851b0e36 0x9d2310c483013e 0x7f436485a90386)))) (q (q (q (w 0x1aac1ec84670bc6 0x107c1c387130e2a 0x1c3408e84190826 0xd8c1af86670e0e) (w 0x1c4417f86211212 0x14a428d871b0e2e 0x133452786470e02 0x9d20fec483013e)) (q (w 0x18742d485050922 0xf5a233c5d70bc6 0x43c23385d79192 0x7f42ee8253077a) (w 0x293c388848306de 0x14a438b86470e02 0x7f604f851b0e36 0xdbe02785570089))) (q (q (w 0x119e4a6845307e5 0x1c6a241c82d07ad 0x81c0fe45578e6e 0x40c04180ba8bbb) (w 0xd02310c35706a6 0xa1c52583110112 0x199c4ae892d0e1a 0x93c10c821b0d56)) (q (w 0x1c1c2ab85dd0dc6 0x1c5c38d81fd098a 0x1c0404f85290a36 0x27e52787110c8e) (w 0xf20fec30107ad 0x17761fb83f308ca 0x1cde0f2815503fd 0x23c242ac28707d1))))))) (q (q (q (q (q (q (w 0x1c1441f48778142 0x10bc21e88948e0b 0xee41dd8256912b 0x232629284c684af) (w 0x1494478c4bb0e35 0x20941e8491b8e02 0x143c0fc494389ce 0x2dc4608359096a)) (q (w 0x263610784cc9183 0x289e20982a30569 0x54c217890d0d55 0x289c38a840707e2) (w 0x100438a490d8602 0xab42818471097e 0x1f141918287121a 0x185c2af85cb0ab6))) (q (q (w 0xc041c484eb0c2a 0x155c29087170e0e 0xd8c3878635054e 0x1c444c683690e1a) (w 0x1332156c09f0e32 0x83c156850386d6 0x155e1b08952855b 0x17623e2c82509e1)) (q (w 0xe2443a882593d2 0xd7c383870d0602 0x21d608e809f0e32 0x22862ad841f1141) (w 0xab4333887512a5 0x21d42ab871090eb 0x22840db893e8aaf 0x72438982890866)))) (q (q (q (w 0xd44c283d1056e 0x1c243838301083e 0x149438d86330e06 0x186c2b386170712) (w 0x177c4f986150abe 0x1c4404f87190c32 0x6cc4d841b78a6a 0x21d60a9816e8367)) (q (w 0x124e24984130e2a 0x158c4208289055d 0x124c25c84750922 0x4341db85990366) (w 0xc044f883d907a2 0x18cc38187090e0e 0x185c2ad86150abe 0x1aac30c85df13e6))) (q (q (w 0x149438d84eb036e 0x1c6429a87110712 0x155c3808209013e 0x6b415686670e1e) (w 0x1c5420680f8821b 0x434389843d10ea 0x1aac30a85e7035a 0x1c441c484eb036e)) (q (w 0x82404f87190a6a 0x199c38785570e02 0x10642c340f9855a 0x21a438a410d887a) (w 0x161c24c841308e2 0xc0408687130b32 0x6dc35580f90e0e 0x199c27586170ab6))))) (q (q (q (q (w 0x14d43888389055a 0x1c6438785570e02 0x26fc2ec40f9813e 0x6de1af84cc8367) (w 0x1c3c2ab87010412 0x82407c870c8413 0x177c28083d281f3 0xe243fa84eb0c32)) (q (w 0x254c1af870d0413 0x14c4388811d0e1e 0x14cc38082ad0cce 0x3e438b85210e36) (w 0x1b2207cc09f0e32 0x6ac13342898472 0x20c41f44918a1a 0x76c31a883d0927))) (q (q (w 0x155e15680f9068e 0x149438d84bb01f1 0x27c4e9871890eb 0x1ffe08987fe9143) (w 0x220e18084131105 0x8340ed855703f5 0x9c445180c88aaf 0x29c48d811d121b)) (q (w 0x3e40fb81fb0482 0x1aac1568667006a 0x155e38381db0aae 0x474413c82709d5) (w 0x14cc29087011212 0xab4333809f0e32 0x246e1e680f9068e 0x23d22abc2070aad)))) (q (q (q (w 0x11d442048f58712 0x554382447588fa 0x6e412b447d8e2a 0x474138827707a6) (w 0x199c0f986330e12 0x246c38b80f9055a 0x95e31c84e88373 0x2052382c43309d1)) (q (w 0x12fc38a493f814e 0x26362928700930b 0x26fe04f84e70e31 0xf64484811d1319) (w 0x26fc30c85df07a2 0x246c38b844105fe 0x199c04f8719071a 0xf3407c8347055a))) (q (q (w 0x9dc0e581b89213 0x186c30c85a90bbe 0x1c5c1568667023a 0x27c38c84eb1236) (w 0x9dc0e182888373 0x1a241568667023a 0x27c38c81b90722 0x95c1dd85d68513)) (q (w 0x18cc38187090396 0x199c08e890901f2 0x1c640dc837f055a 0x177c2d087e9013e) (w 0x175a12bc2890b4e 0x177c1568667023a 0x126a2ebc2890b4e 0x11f420a868988f6)))))) (q (q (q (q (q (w 0x27c38c83890e1a 0x1c1c209868888fb 0x11f435581530e2a 0x1c1c0188a2688fb) (w 0x2812344c1530e2a 0x210434486ab005e 0x175c1dd83cf08fa 0x157c2ad870504ae)) (q (w 0x168c2d287e909ae 0x1c0c38482890b42 0x4742ab80f90c66 0x24241bf82ad0cce) (w 0x6e604f87190372 0x95e12882531081 0x6e438b852111e1 0x21d438041b981f2))) (q (q (w 0xd944a941b98372 0x1c4429188f08513 0x132207cc0f90372 0x15dc27841b9841a) (w 0x3e607c87d4855b 0x1b8a1e7c5250fcd 0x210223ec0f90986 0x9dc511824b023e)) (q (w 0x2064387455784de 0x199c10d866708fa 0xb741bf85c08aef 0x132216ec4eb09d2) (w 0x12f438d437f8442 0x1a2629188ac8baf 0x13223f3c5210fb9 0x88440c48758a42)))) (q (q (q (w 0x3e426086e291e3 0x159c4e880c89213 0x1274302891b87c6 0x71c01a811d0602) (w 0x12744a082b6931b 0x234049853c937f 0xd9c4e9c0c713a3 0x59c093811903ea)) (q (w 0x92c1f185671236 0xe5407049e9849a 0x206040832506e6 0x20429e813d147d) (w 0x15b42b988e5146a 0x50c0fa89d1018e 0x93418f809f0e32 0x15dc01a89e90ba2))) (q (q (w 0x1c0c31980f90dc6 0xc9a040c5790e12 0x3862bb8093051e 0xd840a1c523098d) (w 0x1c3c147c71103eb 0x22bc058811d06e7 0xd407c86e3018e 0x247c147456d8aee)) (q (w 0x1b8c05880c10e1e 0xdca060c57701f2 0x304064811d0986 0x59c2c585750ada) (w 0x16f4127871b0102 0x15dc01a89e90bc6 0x1c0c31980f90dc6 0xf0c38740818e12))))) (q (q (q (q (w 0x120415185230a2e 0xad4388843308e2 0xc144f9849d0936 0x181404085f506ce) (w 0x1c6c4f485bd0bc6 0x904125824f049a 0x1c6431987030e12 0xd407c86e3013e)) (q (w 0xd8449840818aee 0x3e43718523098e 0x257438885d70183 0x15dc07c86e30102) (w 0x135c04480ca8103 0x297c14385a30682 0x148c388811d125a 0x1c6c188835f098e))) (q (q (w 0x1b8c26184bd0e1e 0x1c342bb803501f2 0x22544c6428f8102 0x131c29183738e22) (w 0x1c6c2bb809f0e32 0x3e4371828f049e 0x15b41b283728adb 0x1c64040870d051e)) (q (w 0x15dc07c86e3013e 0xa3e05188348103 0xd7c26385210bad 0x15b607c86e306e7) (w 0x1cfa2ebc531126d 0x3240b383d90606 0x135c46c85df01c2 0x16842d185a70f96)))) (q (q (q (w 0x1c4408e838914be 0x1c242b6870d0bae 0x1b8c04f87190e06 0x1c5c2bb803501f2) (w 0x3e437189310102 0xacc15088f881c3 0xd4484828d0e2a 0x1b8c127871b0aee)) (q (w 0x27a42de8a3f01f2 0x18cc38187090e1a 0x15dc0408717006a 0xc0e07c86e301c2) (w 0x1c3c15388f91309 0x1484263830306be 0x1c5c070824f0e36 0x3e437186350102))) (q (q (w 0x38607c89d88103 0x20420f87170ada 0x20420e871305ca 0x1c341c489c88103) (w 0x158a181c09f0e32 0x16dc06482b3015a 0x1c4408e83030ade 0x1c4c20e828d0bae)) (q (w 0x1b8c31983fb02e6 0x1c341a3803501f2 0x130438a40ad8aee 0x6d407c86e3015a) (w 0x1b240e38717038a 0xf2a056c0810376 0x1884081833f06ee 0xc441af81a51042))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c1b980ac8607 0x2040e3871701f2 0x1c1c07c86e31262 0x2ec08085148103) (w 0xd4c1ac84b10632 0x85444940ad8786 0xdde10a89ee86e7 0x22840e443cb8e02)) (q (w 0x27bc299871b0e2e 0xd7c38683890992 0x1c443838035099a 0x27c38c86330bd2) (w 0x1c3c04087010aee 0x2060408701042a 0x202081c1030175 0x20607c86e30986))) (q (q (w 0x110431c41c994b2 0x7240db80e08adb 0x72610e84c881c3 0x1f722dbc0e10e19) (w 0x44c50745f58a46 0x1f2c47746338aee 0x18cc065856f0c6b 0x27c38c85e90e22)) (q (w 0x1c3c04086ab0432 0x17a62bb85b708fa 0x1c44319c3610999 0x27c38c86350c73) (w 0x1c0e04086ab0432 0x15bc065811d0c71 0x8642f487010e06 0x11f438780810d56)))) (q (q (q (w 0x18ca23ec5770b6e 0x2244e245b78432 0x204355821908fa 0x17a610e89ee88fb) (w 0x1fa431cc38909d5 0x1c0e1af87c68e03 0x1c42383c52314a1 0x15de2bb89cd0182)) (q (w 0x1c4407086390e19 0x15dc2d087e90182 0x13a204fc09f0e32 0xd7c19f40c18876) (w 0x8640ba40e18622 0x11f40d680290d56 0x1c6c1e58081013e 0xa607c86e3097a))) (q (q (w 0x121428881050a25 0x27e28e81d48103 0xa5a07cc20b10d9 0x13aa0bac5390b5a) (w 0x10dc27441d5870a 0x2a626d80a8870b 0xf421e5c81f1299 0x1a5443143d1923a)) (q (w 0x76c24981fa8877 0x34c07c447d82a6 0x7ec01184cd107a 0x11f44ad815303b6) (w 0x13340a981db03f6 0x21c447848c81a7 0x7dc0d5850d03f6 0xe44413408783ce))))) (q (q (q (q (w 0x5bc03b817081f3 0x11f60f2828280ef 0x124e0f2815503f5 0x14361e084db0a29) (w 0x2f229cc35d1065 0x47445740bd81fe 0x13b406f856c81ff 0x200a276c1cb01d6)) (q (w 0x14cc3d3456d8fd2 0x22447a45778e52 0x149429987bc8d2b 0x6ce0d983d28dc7) (w 0x103621e840d07d5 0x1092384c51b0991 0xa020bec53d02fa 0xcf619f833d0136))) (q (q (w 0x1c4e2fb85330019 0x207e392852d0f25 0x20ce29885350e5d 0x1b8c39985210e5d) (w 0x1cbc2948730906b 0x14cc29687ba90c7 0x2824206486390c6 0x70c36d440d887a)) (q (w 0x70c369486d8e5a 0x146c370488f8e4a 0x24e439848958dbe 0x1ef2450c8950386) (w 0x20fa477c7bb0a36 0xe4432f49098d2a 0x247e11e8686923b 0x77c2ff49318716)))) (q (q (q (w 0x2441ca885e930b 0x27162388498931b 0x6ca4e4c43d1419 0x139a0d9c1170716) (w 0x404248481d903a 0x100c0fb81fb0923 0x21405e49d982a6 0x2f622184e8810b)) (q (w 0x22a24f4c15303f5 0x7942b848a983ca 0x54413081f68ae3 0x5bc03b81d882a3) (w 0x18b6042862c83b3 0xe443e2c7c507b1 0x2640f849f18226 0x7844c249f383c2))) (q (q (w 0x7840ef85f6930b 0x8c01281fa9413 0xa7e14f8340941f 0x1f12518c54b09e1) (w 0x23aa3e2c391022e 0x27c2518c3891462 0xc045104a378602 0x8f41d64a21823a)) (q (w 0xb14166842709f6 0x145428881ab0916 0x96c28942c589a2 0x840b842cd89ba) (w 0xc6405c835a82e3 0x20fc4f389dc86b7 0x1de03b8170875b 0x1fa42784171829a)))))) (q (q (q (q (q (w 0x15c600385708917 0xfdc1f9845b0079 0x213404888ba807b 0xa9a426c1130716) (w 0x283c41e42a7804e 0x277620783ea907b 0x16ea51fc4bb0f31 0x292e3c3800b0012)) (q (w 0x293e1cb839f0015 0x1da4529c443146d 0x29060588a4094b3 0x7c252dc44d07e5) (w 0x22441d4a698432 0x29ae10d81f09077 0xaa22e4c3950b91 0x1c2c45c42a9804e))) (q (q (w 0x268e22989a29173 0x275a22bc45708d5 0x87c1e7446b8146 0x15de4198576879f) (w 0x34a00fc01f0ac5 0x103c47540d3841a 0x15c600285708ac7 0x190a419ca0f10b1)) (q (w 0x1a4c3124115822a 0x190e3be89ba8c4b 0x5d242cc7851379 0x6c055417584fa) (w 0x11d617884748157 0x215a4ddc40f1461 0xbe42024857883e 0x136c45c49bd85ea)))) (q (q (q (w 0x14e24ebc4dd09b2 0x4ec42b45398622 0x172604885c890af 0x13ea4c2c1db1309) (w 0x2692518c1070736 0xa7a536c46308a2 0x18ea537c3110c42 0x130c37e463b883a)) (q (w 0x22fa539c79f14e3 0x148c3ea4a759186 0x29e617287b094ef 0x2692090c57f0241) (w 0x285a2bfc45b089a 0x1bda50bc53506ca 0xca253dc7b3049e 0xb842534a7d8712))) (q (q (w 0xa3442b4a7f895a 0x23de01988f690af 0x2a0637f85230de9 0x2a0e39985230e51) (w 0x1d92542c363054d 0x1d82543c7af083a 0x2a1e543841b083e 0x2a2622a84690015)) (q (w 0x123c54384190d79 0x1aec0e387a69517 0x2a3e180810c951b 0x25ba4e4c4791391) (w 0x83c44f496f92f2 0x1cdc06781f6913f 0x201c06340cf82aa 0x297a39bc03502ce))))) (q (q (q (q (w 0x130c35c48078b52 0x2a461c48a1092f3 0xa9a549c361054d 0x146c2884a95836e) (w 0x2a5e17c82f70f0e 0x220620c83011101 0x100254cc4c10ddd 0x1dec54dc2f905ea)) (q (w 0x2a7e25c8786953b 0x5ba448ca1b1121 0x128c3ee4aa1841a 0x28420b7c21902de) (w 0xd9a251c1170722 0x2a8e2cb81b10382 0x90412189d70a31 0x5be0b7877e8a33))) (q (q (w 0xbdc1ad84bb0ee1 0x16bc43a878705ea 0xcec01e435b829a 0x77c1fb81f1099a) (w 0x2a6c030835b02b6 0xb2416084e508de 0x5ac264403d8432 0xf43c18529120e)) (q (w 0x210201ec16f0efe 0xf435a415b8382 0x5ae09885ae807b 0x1c2c21d82491339) (w 0xb24160822d0472 0x14c43ba816f858e 0x14cc39185210f0e 0x186c2d481d3120e)))) (q (q (q (w 0xf422b8a6d09d2 0x10bc3bf82c70d6a 0x14cc0b78722807b 0x13a430d85a9120e) (w 0x1dd429884ac82df 0x5be17982f902de 0xf7c1f083390761 0x22b41328123107e)) (q (w 0xbcc17b82390466 0xd6e030805f00ae 0x5bc3c385210959 0x10bc17982f90332) (w 0x1dea0b7c2c714da 0x115c0b741998802 0x75a0b7c77f058e 0xbcc17c84ad0ffa))) (q (q (w 0x14a40ae806100ae 0xf9416482c108de 0x5be01e877f02de 0x7c419d834b0639) (w 0x56400383f7096e 0x254c0ed881503ee 0x2a6c1638061040e 0xb242718267063b)) (q (w 0xd2e163806100be 0x8bc13b81170875 0xb04274861b0b52 0x1dd41a582c70592) (w 0x6ec48385310a42 0x15c4bf872303ae 0xd2e368815d00c2 0x1c8a1d8c1bb1121))))))) (q (q (q (q (q (q (w 0x75a1d8c3b106e6 0x145c43a84ad04f2 0xbcc17b82f90a42 0x1e1a13cc06100ae) (w 0xd2c37782790762 0x24ec22e857f0da2 0xb1c164816f0ef2 0xf40ae842f0efe)) (q (w 0x5be121899c807b 0xbdc16082f90a31 0xd2e0ed87d884f3 0x26f21d8c1db0fc9) (w 0xf41f943e182a6 0x11be25c877a88af 0x12b61c881170fdd 0x8e41ad843b0eea))) (q (q (w 0xbe428b888b0482 0xb1c16482f70582 0x18413481d709ca 0x11bc3c3435b80ae) (w 0x1dfc255835b0a33 0xd6e179803d05f2 0x1dfc1ad8521153d 0x28bc4e6435b8ef6)) (q (w 0x1db44158671006a 0x6b429887751402 0x26f425484a50282 0xbe43ac841d06b6) (w 0x1de401e877f05e6 0x12921adc6b508ae 0xf43bf82f305f2 0x12ac29089248957)))) (q (q (q (w 0xd6e3bf835b0dde 0xd6c3c185290949 0xf43bf82f305f2 0x1bbc1f0846e86b7) (w 0x1e0c3c384471122 0x74c29485210da2 0xd6c25484a5035a 0xf43bf82f305f2)) (q (w 0x12920e9c4570ef2 0xf40e987230a66 0xf63bf82f905e6 0x139a0e9ca1f0935) (w 0x10f4179c323110a 0x8ac014435b851a 0x1bbc2608a9c8457 0x110c50643e18faa))) (q (q (w 0xbe425c819888af 0x14943c3846f85ea 0x280c37744a987c2 0x11ec260827301ea) (w 0x10ec24a8391022e 0x8e42d4857d0ab6 0x186c30b830705fe 0x13a42c386d1027a)) (q (w 0x148c3ba8a0b081a 0xb0421e89c90f0e 0x18f417482c70592 0x12a439181c707c2) (w 0xf454d877b082a 0x284484876c827b 0x16a441f88110ce2 0x170c260861b0dde))))) (q (q (q (q (w 0xb2416082390876 0xf42548723058e 0x1d62174ca9b0ef6 0xba436889fb0602) (w 0xf454d877b082a 0x130418e86ee85d3 0x1dd429184e304ce 0x18402f82c905d2)) (q (w 0x12a41f0815d058e 0x1de42728a9b0ef6 0x148c3c3405f827a 0x12541c884790eea) (w 0x16943f4855b09e2 0x9b209ec03d0b42 0x1dd4377811704f2 0x11e43c385231116))) (q (q (w 0x13c430b855b092a 0x19c4415876d072a 0x1b44221813d1022 0x17c117822d0876) (w 0xb2417b82c105f2 0x1c8c0e383e1058e 0x2a6c3bd84150952 0x146c54f403d807a)) (q (w 0x2a6c3bd803d0f06 0x15a404a403d87c2 0x71c13740018002 0x25622084f080bf) (w 0x7ec0cb80cd02d9 0x8fc2d7814d0262 0x80c0f8809d012e 0x3360ed803d0d6a)))) (q (q (q (w 0x4c40cb802102d9 0x1ad410180570b5e 0x9a411f81db007a 0x8e40c3816a8043) (w 0xb240fd80830042 0x1ad410181f100c2 0x9a406681db007a 0x15e4f985ae8043)) (q (w 0x22404d87cd0ed9 0x53402b843b0b5e 0xb1c16482c10042 0xf435a820303e2) (w 0x86272822303b6 0x2a7a02bc1c308ad 0x22e417c82f71116 0xb2416382c10042))) (q (q (w 0x1dec0a9840a8043 0x1ad417a82f90042 0xf435a4021807a 0x6640108a98807b) (w 0x1462010c2f505f2 0x1c8c10e8a9b13de 0x9da010c03d0042 0x2a5a01ec11f0396)) (q (w 0x843c1878709a2 0x1860e982748043 0x20a2041c20d0999 0x11bc01040cd8442) (w 0x1e7c07087928043 0x4f62c685c48263 0x209c27585010fe5 0x5b64618a3482d7)))))) (q (q (q (q (q (w 0x61e21f841b0e75 0x7ea0cbc41b07d5 0x23940b2419992b6 0x9e6150882083a7) (w 0x54c10681e30331 0x106421e8a068583 0x31447e81fc858f 0xba626187268593)) (q (w 0xe241ad42f58dca 0xbe626186d485ef 0x73a031c02100c5 0x8441941cf8042) (w 0x2d601080b4863b 0x98a12ec02104b9 0x8400542638042 0x2601080088017))) (q (q (w 0x2a221f0c021149d 0x40c1a940218042 0xac606182b08207 0x1bd2205c33107f1) (w 0x10ee3cb840d8986 0x1bca220c35f06ca 0x130c3cd4457897e 0x115a23dc6f908df)) (q (w 0x120c13844578982 0x12fc3cb4483823a 0x1e72255c7a50953 0xcdc1fa44e3897e) (w 0x107420887628a33 0x1ac420786be8ad3 0x130c3ae45698ad2 0x1cb22d7c6eb0b1b)))) (q (q (q (w 0x11ea31ec727097e 0x130437e447b88ae 0x70c4e646718f6e 0x1b460d6826c8d6b) (w 0x1e4a377c4c10de9 0x1ea2385c7950a36 0x1efa391c51b0a46 0x1e82391c72311a2)) (q (w 0x14943d5473b897e 0x1cec3dc47598a6a 0x1db63ac8a828e77 0x1a5a3b8c2410a29) (w 0xd5a1d3c78b074e 0x25ca3bac023004e 0x29c064451d8a3a 0x55441e477987c6))) (q (q (w 0x1dfe0f188788ef7 0xfd614d846907e9 0xea43c1c46510d5 0x2400585f08f0f) (w 0x2400582808be3 0x18223ecc29b059e 0x1e0a3f2c0090016 0xa0c4044783874a)) (q (w 0xe7c1ae83e10012 0xf860f3847c873f 0xfda23ec319096d 0x20ce26d88218fb2) (w 0xf860a983e1080d 0x21e612d81e303fd 0x1f64442c4d9096d 0x22e622983f89117))))) (q (q (q (q (w 0x14421cfc397073d 0x2102461c4d10a3e 0x12e433d44218842 0x12ec3cd48d18d02) (w 0x1cee39d84b9120f 0x1ccc492c4bb0e4d 0x25ce4a2868092b7 0x19924dec7d907e1)) (q (w 0x275e34089c9897a 0x2174503c4bd129d 0x293e25e86e490bb 0x12f437c4a6d8e66) (w 0x71c5314a838972 0x2a26416827694c7 0x19d633a84bf0cf5 0x2d650782630169))) (q (q (w 0x129a54bc2a711f1 0x28f203dc4a500f6 0x25e43544a3d89a2 0x2a6e1ce87d89533) (w 0x2a7629085230f4d 0x18023a3c7470cc9 0x4c07a4a9f8012 0x136c1e28510954b)) (q (w 0x14441a68400954f 0x2aae25d879e9553 0x12ec3cb4aad8f7e 0x1eda558c7ab155f) (w 0x2ad63df8ab38972 0x1ef455bc4bb0f39 0x2aee25e86fc9573 0xdec1e94abd8f7e)))) (q (q (q (w 0x136426d800a957f 0x2a7e0058a9e9583 0x1f52561c09b131d 0x12ec34c4ac58a52) (w 0x1d72564c6a5158f 0x1c3bd4acb8976 0x1e5425d87888ef7 0xeae05183aa959b)) (q (w 0x9ba104c11d0411 0x12ec35c4acf8b52 0x54c542840695a3 0x2b562a583ee95a7) (w 0x3e256bc49f07e5 0x2b661dc80f9822e 0x1cf21d8c2050761 0x1a40904adb8976))) (q (q (w 0x2b761b4878880d3 0x187a56fc7e10f15 0x82c0f8461f850a 0xc72570c0a103b6) (w 0x2dc06c80d700ea 0x35e20889fe80eb 0x1b5206cc22d0dbd 0xc043ad431d8976)) (q (w 0x2b8e17287988823 0x7f2572c2e50e55 0xf62573c1c714ca 0x77c2f9406d80da) (w 0x2bae10d84cc95d3 0x16fa576c21b0995 0x28b2577c1e103be 0x10f444846378c6e)))))))) (q (q (q (q (q (q (q (w 0x53c2034a2d838e 0x70c440892e829f 0xbbc2824881887e 0x2994463450585e2) (w 0x193a578c1c314cb 0x193e20c843f0602 0x1e32579c2e50ded 0x25c0f84af585ca)) (q (w 0x2be63048af783c2 0x2bee0f081df0c11 0x155a57ec82b0f29 0xf622abca231546) (w 0xca21c3c38705fe 0xac06542938526 0x1fbe1ca87ee8057 0x56a551c69b12c2))) (q (q (w 0x15e41b3415b8182 0x27661f089d88af3 0x92457fc2310051 0xb6c0dd80f49603) (w 0x9c44e589b70026 0x168c076832904ee 0x15bc26b857b0f96 0x6ec31d40138122)) (q (w 0x9dc3f880ea9397 0x2c0e007836e8fe3 0x72c18388d504e9 0x177c03680ca860f) (w 0x1b62d185a709ae 0x1a42426c3011099 0x20fa46aca05006a 0x8b40144b05814a)))) (q (q (q (w 0x2c2604c8606960f 0x2e645480b90c0d 0x1f52015c0930055 0x14dc3ee4b0b8a6e) (w 0x135c4d38a04961b 0x2c3e11c8686934f 0xe2c3f84b118d8e 0x231a3f8c11d0122)) (q (w 0x16644484b138bbe 0x8e455187a8962b 0x4641b34aa38476 0x2c6614687a2962f) (w 0x199e333822d0cc5 0x1a0a06cc23101b1 0x1f52355c6ab045e 0xe0c2754b1b8a62))) (q (q (w 0x20c549880e963b 0x21c1f0883c963f 0x20c1b08a930812 0x278440143e182a6) (w 0x1a841468409872a 0x4ec56a4b218f5e 0x13e256ac861088e 0x2241934b238386)) (q (w 0x13a430a883f0b96 0x1ac435e8627051a 0xf2c54984cc8c4f 0xb400b896c964b) (w 0x200a00bc041027e 0x4fe408802d8fd6 0x25b6116822f0d09 0x2c9e4fe88a31021))))) (q (q (q (q (w 0x2ca648b87eb0179 0x8e401486db0492 0x2cae09f869f045e 0x238a448c4431121) (w 0x59a471c02f006a 0xb544714b2d806a 0xf2a16ac0190186 0x107c37548e39526)) (q (w 0x2cc611c869c965f 0x1b6253aca751469 0xb5424e4b319662 0x159c2e5855b02ce) (w 0xb5630d86150c2e 0xe54009c01313f9 0x1b7411c86a10222 0x1d94543828d15aa))) (q (q (w 0x13f41038b250f5e 0x100a599c77d0ca6 0x259a4a5c3f31296 0x9ba4b3c4d711b2) (w 0xd459ac9670b46 0x81c5928767150e 0x1a8a59bc7bb038e 0x42c2a04b099612)) (q (w 0x2ce64b385a28a83 0x49c1b380ab13a5 0x16a41f18567136e 0x2cee0d684a693a7) (w 0x2cd2471c8e3098d 0x228c4bb4b35838e 0x1a7a59ec9fd12ef 0x8c40148b3d0972)))) (q (q (q (w 0x13f429588e3047a 0x13043ea86ea967f 0x1544718b3f0ec6 0x212a59fc52b09fa) (w 0x2b143544b41840e 0x2c5e0858b169687 0xf8610683e10371 0x2d16146841907d1)) (q (w 0x1f725a3c5310371 0x86403b4b498a62 0x1edc2b883ac80ef 0x2fc10683e10c66) (w 0x1a600c8068875b 0x22660e188990179 0x3125a5c22d0d09 0x28625a6c1110122))) (q (q (w 0x11642bf4a939526 0x1e0e28f87828aff 0x1dea067c1e5019d 0x82c05a477b83ca) (w 0x19e0338b02816b 0x1b21f0cb4707c1 0xa4400b406d8236 0x46e2948982802f)) (q (w 0xc1a033c01900cd 0x23c00b411f823e 0x56e0d8815a802f 0x199a183c1c7159d) (w 0x23aa4c1c67f00ae 0x19dc5928679087a 0x16a42f38273022e 0x123c401861b0c2a)))))) (q (q (q (q (q (w 0x34c330841f038e 0x2c7c5864acf8cbe 0x2c7e40c8ac89607 0x254a5a3c81910b9) (w 0x2d4639d8b4f86c6 0x9a426485030a6d 0x2b4e569808296a7 0x2992416c82d118d)) (q (w 0x212a532c38b022e 0x29944cd4b5586c2 0x34c330499b838e 0x2d661b5884a96af) (w 0x2d3c3cb8a650eb9 0x2c7e5ac823d163e 0x8ec36d8ad30d4d 0x260a569cb1f0386))) (q (q (w 0x88c1178acf09fe 0x19fc27e866d11a2 0x260e25e8665040e 0x92456788991385) (w 0x13f433688d10052 0x12f433282070cfe 0x34c20f86609387 0x19b446889c31306)) (q (w 0x260e27e84bd0cca 0x19dc580899b0cd9 0x13f44b9898316aa 0x2d5c25e8665040e) (w 0x12f427e866511a2 0x123c27e8b5292e7 0x2c7a4c1c9730436 0xa41248ad3038e)))) (q (q (q (w 0x260c25d84b90462 0x260e4b9820509fa 0x260c42e836315d5 0x2ad24b9c97309fa) (w 0x25cc25c84fd1656 0x1d9c20f87369307 0x1cde0e3813f0122 0x1a4420f80571695)) (q (w 0x50439b84ff0d46 0x9040fc80a703ee 0x8bc4b9820703b6 0x4fc59b8b0a80af) (w 0x2d2a27fc48f04d2 0x15c27f86a31132 0x8bc27e89731306 0x107c01a8b3480af))) (q (q (w 0x1b3a39bc973040e 0x1a443b382391132 0xa412484ff0e6e 0x13f44b9898300ae) (w 0x6e41d6853680af 0x25cc27e82690d7e 0xeb602b848f0972 0x189c2648b250a6d)) (q (w 0x15c1d68b030d86 0x123c27e8269040e 0x106c5058b1080af 0xeb64b984bd027e) (w 0xc7c1d682e514f5 0x226458843ad89fa 0x15c37e813f075a 0x14da1d6c973097a))))) (q (q (q (q (w 0x1aa43ee82190c66 0x9a402b885d075a 0x15e24784bd09fa 0x1d721d6c43d1689) (w 0xa411e8ac9167a 0x25cc02b84bb0462 0x92439b44ff89fa 0x189e02b82310052)) (q (w 0x1f2c3aa823d0d21 0x189c3af8a5f0b42 0xa412484ff16aa 0x71c02b82070462) (w 0x2c4c744ff92e6 0x27f412f856e8c4f 0x29d212fc091051a 0x291c42e46338276))) (q (q (w 0x1cde27f805709fa 0x6cc2e88501100d 0x25cc0e380910eaa 0x1cdc25e86f5123e) (w 0x132227fc05709fe 0x2bc43b145018a56 0x1a7c11d838b0db6 0x1d5239bc9610f4a)) (q (w 0x1a0c403c301109e 0x1cdc06986b10d76 0x2c04280823d12c2 0x15c4b982070972) (w 0x201c37a44ff89fe 0x247c52381110dd6 0x25cc27e84bd10ba 0x27a202bc4ff00ae)))) (q (q (q (w 0x80c46f44ff8406 0x20444d582768a03 0x2dc33f47378222 0x2d1c4eb40b78f3e) (w 0x158c0c583ec900f 0x19f45a7879c8317 0x158e5a888d087db 0x213e33f89090ced)) (q (w 0x1004191849f10e5 0x18e43cc86150b96 0x1e5c3cf8a010712 0x213c542836312aa) (w 0x158c58d89530faa 0x15c27e880707da 0x81c332449f8976 0x12f424f85638436))) (q (q (w 0x201c49183ec893f 0x15c27e849f0ac6 0x29321f6c4bd0976 0x6dc4a2449f8a62) (w 0x2b722b1c3ed0ce6 0x158c25d895306c6 0xd945a0480787da 0x21ce04d8600909f)) (q (w 0x12e43c748d183e2 0x2516260866491bf 0x201c4aac4bd0de1 0x12d414f43ed87da) (w 0xfb2403c36903e2 0x12721f6c5631052 0x156c1f781690556 0x168c2d2885311b2))))))) (q (q (q (q (q (q (w 0x158e21f813b0b42 0x1fa44b9c59909e1 0x86c4e449838b42 0x13d41f9499b840e) (w 0xfb64cd83ec89eb 0x2ae2128c25112dd 0x25be27e8acd00ae 0x1adc21e816d032d)) (q (w 0x15c3ad87930f1a 0x1bec59987ba82db 0x5b43c886c10f6a 0x20420b6c4b9097a) (w 0x8e434b81979436 0x1e4409d843d0da6 0x266e3c9878d0d6e 0x26ae36e82391641))) (q (q (w 0x1b043dd87650276 0x5b44cd80570f5e 0xa44bb80ca82db 0x44441f822d0112) (w 0x8e434b897787da 0x2c6c49b885c9387 0x13f40b689c98a62 0x16dc4b7416d87da)) (q (w 0x5b60b68b4902da 0x10f40e386e91469 0x266c3c583011516 0x1e4c3c686b70f22) (w 0x282c4d5499b8eb6 0x1b043dd8765150e 0x266e4cd80570f5e 0x1d6c35b80351385)))) (q (q (q (w 0x111c4ef49ab87da 0x2b5450086d69387 0x1d7a4ebc28d083a 0x275e4eb86cf1386) (w 0x277e19183891365 0x16ac12982dd1545 0xbb4152801f086e 0x71415983e904fe)) (q (w 0x153c3e78615036a 0x17442e685cb12d2 0xa3420e840913be 0x81c25d84b9006a) (w 0x8243af401f8312 0x1e8a00fc9d7003e 0x1aea00fc01f0412 0x7c35e86b11402))) (q (q (w 0x94e10486f4803f 0x7e25e83ed003e 0x46c13fc22f0051 0x1ea44b587d50d46) (w 0x1ec436186fd0ece 0x7e25e83ed003e 0x1bc44e189ab0da5 0x1e4c3c686b70f16)) (q (w 0x266c25e83ed003e 0x66200fc16d07da 0x76c10487a502a6 0x12f412984b90432) (w 0x54c0ed81988237 0x46c3db86fd0333 0x46e25e84b90432 0x46c3c781990de1))))) (q (q (q (q (w 0x12e425e87c706da 0x5b41f680bf0432 0x111412b401f803e 0x1fa4274838503aa) (w 0x225c06481c50ade 0x1bb208dc111121a 0xd7c537416d8982 0x65e21e81968333)) (q (w 0x50413887d702c9 0x81c40a81fb0482 0xd9450c416583b6 0x740e9857283ab) (w 0x594053811b0192 0x76088841d006a 0x1b6c04d877b0b71 0x2fc09d8977107e))) (q (q (w 0x26e20b2c20707da 0xaf43be80f9093e 0xbbc02582b90576 0x236c00e81b5038a) (w 0x107401a820702ca 0x761f681970222 0x81c24f8ad90e81 0x65c00e874b0e7a)) (q (w 0x28c41f401d87da 0x17840aa869e82cb 0x20fc04d80a312ca 0xfb405f81db040e) (w 0x7625c801f003a 0x46a0e2c35f12a5 0x71400f411b91fa 0x12f437d401d803a)))) (q (q (q (w 0x1a82104c19703a7 0xa3c3434253851e 0x2a4c1048253145a 0x3e2104c35f0622) (w 0x1b9c31786f50236 0x46e25e80350dda 0x12f434380a3053d 0xc440cc82090236)) (q (w 0x2fc00e8a0706be 0x2b2a00ec3ed003e 0x1baa08dc01f038a 0x7408d8199897a) (w 0x46e04d800c803b 0x12e448380d315a1 0x82600f81c5003a 0x281a129c4bd0de9))) (q (q (w 0x8644c342578412 0x82412b835f099a 0x297a00ec01f003a 0x8260e387490bca) (w 0x28fc0e284bd0ded 0x236a00ec01d003e 0x229406442578376 0xe1600e8aaa85bb)) (q (w 0x157c07f883b0565 0x2aea204c03509ae 0x7c1c2801d038a 0x7e3e386c2803b) (w 0x4360e583050219 0x11820e5c463095d 0x15c0e94385850e 0x1116172801c886f)))))) (q (q (q (q (q (w 0xc1412842898512 0x23642ad8167093a 0x236c2d185a50266 0x8bc34381111022) (w 0x1bb43178035083e 0x22640e3824f0dd6 0x1b1a127c3fb0886 0x8b40e3824f162a)) (q (w 0x70c448424f83a6 0x93c35386c10d52 0x13f44e48a83045a 0x93e00e83ed0512) (w 0x107c0b381411295 0x1baa128c1c7006a 0x23642ad8251162a 0x71c13785a30b4a))) (q (q (w 0x92454181d503a6 0x93c0148289130e 0x756222801d07da 0x11140ea83650f8d) (w 0x104c20a86b083ab 0x1afc20f8762849f 0x170c3484289849e 0x168401a87e90ebe)) (q (w 0x127e4b08277112e 0x8b405386d70376 0x2052257c6bb102a 0x1d7430d80350ef2) (w 0x153e56c85c30d72 0x12ba24fc93f093d 0x12be4b082410a9e 0x1a0c4b681bb093d)))) (q (q (q (w 0x8bc120835f095e 0x12be01a8a04893f 0x16843f485c31561 0x153e27e811104e2) (w 0x127c2a7822f158d 0x13843ec449f86be 0x1e922a7c427096e 0x7a42a745b98982)) (q (w 0x55c1f983f71072 0xa9c24f8a830802 0x280c07f41e986be 0x12ec257875c893f) (w 0x4742e785a309ae 0x21745688249155e 0x13f41af81e90052 0x754222801d07da))) (q (q (w 0x100456b853683d3 0x9a41538a83098e 0x20822a7c95309fa 0x77425b84df09c2) (w 0x5aa2a7c54f0622 0x3fc044833f06f6 0x12f426b86a90dd6 0x94c08e85cf0b46)) (q (w 0x9244a98a070622 0xfb40f4854f0052 0x5ae0ea8445003a 0x20fa0eac09b0c11) (w 0x153e04181e98aa2 0x281a2f2c55103e1 0x11140b5854f0e06 0x175c556416b803a))))) (q (q (q (q (w 0x111627e80570f76 0x259c35185a31021 0xd40e38207045e 0xd9450c87bb083e) (w 0x9423bcc4450f26 0x168c2d288d90ab6 0x92425c826f0f6e 0x1de43b34821838e)) (q (w 0x28643dd88210052 0xd943b3801d07da 0x2af40b584450f26 0x1de60b584fd0d86) (w 0x1e4c1b280831575 0x11160b58779088a 0x4a3bcc16b1555 0x1e0411786a30716))) (q (q (w 0x26f2009c11d0cae 0x14dc26f84e10afe 0xd7c18884c7096e 0x9a40f180130f26) (w 0x2af43d4876709fa 0x127a009c6c309fa 0x47413885a309ae 0x2af412487670f52)) (q (w 0x1b0c3bc80130052 0x111400e83ed09fa 0xb04559401382d6 0x13f45558abd0106) (w 0x8344ec8ab4803b 0x2af427e82690372 0x13f40b58013003a 0x13c2e2830a8027)))) (q (q (q (w 0x20e09d8256803b 0x150a0b5c383121d 0xae457802b011a 0x4a124c1b90de1) (w 0x27244b742579602 0x232c31d42c189fa 0x192c4b7430b8376 0xb0605f82c106da)) (q (w 0xe0e34384c10d3d 0x111627e884f10b9 0xc2c36a42c18582 0x71c55b449f8f32) (w 0x1a6407483d889bf 0x2c418280730f2e 0x2b6c0e9894f0e7e 0x32c5028167002a))) (q (q (w 0x135c46c85df0a0a 0x167c2d185a70c3a 0x137c466827505ba 0x5611e803512c2) (w 0x258425d823b093d 0xb04568823d006a 0x95c00983ed1596 0x154222896e80e7)) (q (w 0xb0420f80148583 0x281a00acab71596 0x2b4400a85290faa 0x95c00983ed00e6) (w 0x1d6c02b8764802b 0x54523801280e7 0xedc44484748583 0xa2c1f3855b077a)))))))))) (q (q (w 0x16944668ae700c2 0x297c08e8301125a 0x1e3432087390f16 0xa2e01a8057038e) (w 0xb7659e823d0d41 0x2a1c039828b0f22 0x1e8c2b189508517 0xc160e3896104ea)) (w 0x82450282a10605 0x9d42d184d7060a 0x258405f84fd038e 0x9d601a835f0756)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875130472236912331505668),(4,128657491853459),(5,128657491853475),(6,131952268165232),(9,16912474177),(10,117659019501633),(11,31435797881070761627820037),(14,2271867584580155762065474714730502),(15,138552961630248),(16,1067479020399337635),(20,1523770),(21,67962460569664718479803338910710571014),(22,176480005562397),(27,9740205143287027277828),(28,9740205152083120300036),(29,6789194545579406074001),(30,1441214009675620369),(39,14351918195407746891782),(41,864796144299327633),(42,16980517093),(43,69826572361793),(47,1441214007528112169),(48,279807698175818435469571915808),(49,95668115996806),(51,23576857594766550171230217),(52,237708063293524588113074257929),(54,11843246595064599838737),(55,3300651862799550348130901652447504217611141126),(57,1080980467324878913),(58,65289927187904619238072468),(59,11342758040),(61,1153054011731837073),(64,9445881521099398504607),(65,31435797845041965414219784),(66,117658147291287),(67,77682339423856783353233555),(74,1711436585461579853),(79,1148557009375518910),(84,140202431144114),(85,1764762774112797123438590556241924),(86,633902377437122862257838407832),(87,100616455266454),(89,1744450650320982405170890815881220),(90,9408663734191557648528),(91,9297983254902872915992),(92,623986766573227455825021427836),(93,819742003801809042),(94,208915598811181),(96,208915598762029),(102,14295572633),(103,8523251546599267180693),(105,15503646889),(107,13134644787066249257001),(108,12550373420),(112,120960709206164),(120,1585320401322631191),(122,25942680003083386629978382538154258800297690316804),(124,563003286044024861),(127,84628386370172851560062996),(129,534855084482612888824553070738),(131,140754468954238),(132,85837127659277656353087508),(134,4612194980715517452305),(138,1062181872851422762905601449992),(141,1080981019430133872),(143,4169401060404111065105),(144,1947304454500553425822304321011718),(147,10920940892388331905032),(149,1860009738398629923),(152,9298149886439818182740),(154,13134568226422339739683),(158,3006801),(159,37783101209959525274329113),(161,17114603736),(165,10847144912193109418021),(167,127006881947811),(168,9408668240540568248489),(171,1040440377788924066),(172,1035923583082487970),(173,517249968732870609721648218416342255255558),(178,14295687325),(181,68725584338964),(182,12214657103),(183,11806353092076055748637),(184,828762948092846232),(185,16175112365),(186,207996898847158477818741964804),(190,68629366541749970632949400311722721284),(194,128654404575399),(195,1603343596529229865),(197,7220795341561732510248096118480941),(199,90671207561213339947524108),(203,37783101282017119312257049),(204,12214853704),(210,122060220833990),(217,3579091735398232334356),(219,14430150840),(220,17181368489),(226,14430150839),(228,17181450409),(229,9445818447612454764717),(230,2271823009066154195719340926566406),(231,1085473624947933318),(233,131953610186864),(234,1008923425392205920),(236,72542633555360055442088102),(244,125908645748919),(250,17114603735),(254,12987016787982039982112),(260,279803768023161519358488158233),(277,1581114),(292,1153038064181477430),(295,92366560895079),(296,7464659664470986861612816998408217),(297,123157517164640),(299,8523358271),(302,1148522920890466438),(303,30528513220560426962755609),(305,1148522920622030982),(314,23112537230176262969149200870253187804836227522585),(316,972895731307429959),(319,1286202),(320,108312768168070),(321,13355991186),(322,116009349562502),(324,126455112409193),(325,344405636788807323349057129294019026034713),(327,1013428677710069917),(329,12544240884268099280916),(330,13134550210373489074181),(331,11953868503918762827780),(332,11953940561512800755716),(334,16174817449),(335,1026939476592181396),(338,179227241136199),(339,1753287),(340,1884359),(342,37783101313563760603562032),(344,812112846981141677038440226837),(351,15053020595190753755202),(352,123706333454401),(353,112710814679174),(354,633902378470248625024712556756),(355,4612194985665198948425),(356,479164099986066680690411536419840562765844),(357,120407396073606),(358,1153061708312830135),(359,128657491853447),(362,285108370457109357699441928623947172990393462965911577),(364,186922681606164),(366,42041703459473463919195736104453349401),(370,1876180),(372,117660629598263),(377,563009333223923780),(378,117660630564928),(379,4612194980717128228937),(380,117659287347244),(385,76775054655265005635027096),(387,1950120765420978217),(388,12396644407632368042000),(389,250085953230210760012963512328),(391,131955422757008),(395,89464679944432381115793433),(397,16779010195),(398,117659287937068),(405,1661887643107762244),(414,8117540287063797284998),(421,12282175636),(429,4612194980716792684617),(435,14462598659850004201478),(439,1582216129874555527191914881269764),(441,1974465),(443,2089153),(447,17181253785),(449,126456052285468),(450,990910679707459653),(451,12987016787981436035104),(463,8634089658472852021461),(467,9335047913369357680668),(469,1139529467410686109),(470,13134644792563807723593),(472,12282208409),(479,12913288357382577635358),(484,1008928926708973726),(485,1144046262251462854),(487,140202028310681),(488,3579091739247865626692),(490,12986944727088527310875),(494,77380661308244735987212448),(496,1040455221263016088),(497,3547417),(502,8523358232),(506,125908377247917),(516,573071399371419777030847208853865656295449),(517,1062975420973621459),(518,123157516910679),(520,954825249919762513),(528,4766589109642071602924424840478726),(530,1860047126492176426),(539,1080963974650568769),(541,123159665098848),(544,119311307292768),(555,14362787943),(560,990910679707459780),(563,9372085532107076313286),(565,89070979162196),(567,126458199326775),(573,15436791990),(574,137453383336083),(575,13503584177088541540398),(576,13503584176538450182190),(577,3579091732649453535257),(580,140203505017030),(581,229256563884124),(582,1144046262788374702),(584,9482702919763586662551),(585,1040432681274597526),(593,4612172460517820334109),(596,123159664451680),(597,126458871332960),(598,563003284097843229),(599,10331000880144083845145),(619,3449113),(625,131955757547623),(630,2329605747565473735624486010010651455923950755715811016710),(633,16980598910),(634,141304224587997),(636,111225344864159682825420845),(639,1040432131183288470),(640,1040435979809603753),(641,15101001881),(646,1153061707440677054),(652,1062975420973654229),(654,9408979025752724644060),(668,1139534415213011092),(669,1139531116543770772),(670,14499438098204019703812),(671,2150158270771006118228631549427716),(672,119686534126683053747281926),(674,15089787958356128956422),(675,139105066270805),(676,208915598811237),(677,3121509),(678,3514709),(679,125908377067689),(680,125908645748885),(683,435579043897361967706576557386363226660870),(684,3219725),(685,3481969),(686,12986944727638283100185),(687,3449161),(688,563009331411681312),(689,794791661212995920788770365481),(690,3547437),(691,3547433),(692,126455112343653),(693,10330604558978157584404),(694,229256563695645),(696,7896035226495780937880),(698,3514649),(699,141294761148480),(700,10441208451781321949190),(701,3416349),(702,3547421),(703,1085497817693896828),(704,3186987),(705,3252519),(707,4612194984565888647216),(708,140752589611192),(710,14361886775),(711,3219781),(712,3219755),(713,3416365),(714,309516445619203623138613297164),(715,14499618272979467206722),(716,1876077),(717,3383611),(718,37783101282034713109012505),(724,3547457),(725,3252551),(727,14362787912),(728,3252549),(729,10872832072),(730,193140408490553001469529890820),(731,15101255849),(732,126458870366263),(733,139648849559678),(735,125355198398564),(736,14610298737421724516418),(737,208915598680093),(740,4612068860131788660758),(741,3449173),(743,1441205211435089945),(746,12949965645805820968966),(747,16175079639),(750,16980418772),(751,3514721),(752,89070912028700),(754,1031443625975152818),(755,3449189),(756,17114341545),(759,3383655),(760,1053968771273293926),(761,117658617004118),(762,17114603689),(763,105563989098560),(767,100066430959670),(768,89070643593240),(771,138549337931900),(772,123156175143008),(773,116559105376340),(774,1053962173263904832),(776,14056927944257059758112),(777,1878060425221546020),(783,8117526748223207784582),(784,65289927305006456155340949),(785,1053962173800874068),(786,386269332112014665571836854288),(787,75566497784037700388667526),(790,77076917049169904617586839),(793,2292179710789637620605844837441561),(794,1878069770600488980),(795,7969952812128621723712),(796,208915598680149),(797,89464237222574612355031048),(798,126458200064064),(799,16980386008),(801,594245072691046850945888796688),(803,2072769),(805,16980517080),(806,564532698138107373520033136656),(807,111225344823623436009480237),(808,1105975),(810,13134590744420476624937),(819,83566776385560),(821,819684821747048457),(824,138553901629564),(826,126458199736344),(836,17114603673),(838,105563652882476),(839,89464347821972611783745544),(842,81922005672021),(853,92362869375004),(858,11806425167262682292249),(870,131953811390528),(872,1441249191900200992),(881,141300197212272),(884,10957874945921974403120),(887,123157516968032),(896,229256563794005),(897,14430150825),(898,208915598811243),(899,17114603733),(900,17114833080),(901,1157541660923494484),(905,1157514174474879040),(910,111225344855152482161369129),(913,141295700901984),(922,17181638849),(923,96720412005798554229776409),(925,17047535830),(929,1153061709117382719),(930,3791507817615253956627998588333557120564887568),(931,117659959230488),(932,99136086609449551411879961),(934,812148815586628399219605733401),(936,116559843393620),(938,1531277205324406809),(940,141300197212256),(950,141295700672576),(952,1153061709118423103),(954,118761685926023),(955,116558769324076),(957,8523359633541422145688),(959,1148520721666203798),(961,1148557008570163405),(963,9445881522747860492493),(992,12987016787980898795549),(993,1531279404817883209),(994,4612172460518827106333),(995,1769641),(996,131955891765288),(997,3416405),(998,68725181227028),(999,3481957),(1000,13134563722822712401961),(1001,25942680003081725013854013281011702741382419578886),(1002,2097335),(1003,2629929),(1004,1053968221517553861),(1005,12214657096),(1006,2097321),(1007,16778936503),(1008,117110337847449),(1009,14295687321),(1010,1053965472738410592),(1011,17114734761),(1012,3416445),(1013,3121473),(1014,21542969436),(1015,4612068860134003310621),(1016,29319587364907654114918425),(1017,209461327675424),(1018,4612122914324849606681),(1019,1153054011597389873),(1020,119307279974472),(1021,2097305),(1022,2097345),(1023,12987070831177568067609),(1024,1531292598487195668),(1025,208915598581789),(1026,3121467),(1027,1026937825378115732),(1028,999917878962200774),(1029,137453652058290),(1030,2097301),(1031,127006882062505),(1032,11806425149668885504025),(1033,12987079838376689066016),(1034,12752183446),(1035,12986944728738130567197),(1036,14429913241),(1037,990910679573004436),(1038,202868284817500),(1039,1157541660788949056),(1041,2892117),(1042,23690453084),(1043,563003286044246048),(1044,14295695513),(1045,1745049),(1046,11843318655411913564192),(1047,1445708813008863264),(1048,209461327560736),(1049,1148555909394112725),(1050,141295700803648),(1051,15772459181),(1052,125908645748947),(1054,64684320575458385446764690),(1055,1499284),(1056,2150158270771006118235229424582662),(1057,140751918506168),(1058,17181638839),(1059,1157541660923265108),(1060,954858789118541908),(1061,139103322177720),(1062,34155881083312061513179161),(1064,990912329042010260),(1065,3416421),(1066,1603389776487841893),(1067,34155881083312061513310249),(1068,628911625031406149845175746576),(1069,2924885),(1071,563009333223923732),(1072,208915598712877),(1073,141295566585920),(1074,11806208973589176516640),(1075,117109935120537),(1076,130857387352233),(1077,1153061709319864540),(1078,8486367059600433004593),(1079,1085468676877262984),(1080,17114833112),(1081,959355791273533464),(1082,17114734776),(1083,972894630655230105),(1084,1148520721598955670),(1085,138001259675772),(1086,9445881521098324631742),(1087,9408979025751650787518),(1088,279804977834492407918379769892),(1089,111225861386506744732852297),(1090,140203504844978),(1091,37782326356633139330547744),(1093,77077470591120199711760562),(1094,132506923606212),(1095,7822284272946888998961),(1097,16174817464),(1098,1157519670690938924),(1099,2398292919958219440136),(1100,563012080190865453),(1101,4612172442925231693872),(1102,4612194960923368546349),(1103,968374537145335961),(1104,77680568234652642405392433),(1105,2629913),(1107,89464347790447414392070149),(1108,855785096552456355),(1109,16980418765),(1110,17181712537),(1111,10330505466592283009044),(1112,84628386370159656615223316),(1113,140751918268569),(1114,12544240884268099248148),(1115,1531279404348022804),(1116,139103993372868),(1117,102762421346442267177754644),(1118,10330613566177009647636),(1119,107598567396306945705582628),(1120,636378257183647716534449004697),(1121,1148557009174143198),(1122,1441187619047448601),(1123,12987016787981905764384),(1124,17114529985),(1127,139654956302364),(1128,7859141735599112912920),(1129,16980517033),(1130,84631559583939103931203609),(1131,84628386424220445135052825),(1132,3449129),(1133,31434469602905265302405128),(1134,16980123832),(1135,126458065313876),(1136,139650191573095),(1137,9445877012001541890273),(1138,3481897),(1139,139654956302400),(1140,15368822853),(1141,13134568226422340100169),(1142,1582191373794443236556237485244420),(1143,1157557054086283376),(1144,14429790361),(1145,22885146716),(1146,68725986992148),(1147,99135754568056224639950865),(1148,140203907670214),(1149,1071965575851065408),(1151,837765198806908986),(1152,140203907670182),(1153,111225344855152483302449200),(1154,1080989263283986477),(1156,100613703344213),(1157,13577880060690558484528),(1158,2398355970353002627080),(1159,68725651447828),(1160,104465887019143),(1161,89464348038150891455676424),(1162,99135643833548586854195208),(1163,1441187619047579689),(1164,16778936483),(1165,8782540868951955669640180626825224),(1166,5756068766866727477272),(1167,139100435169308),(1168,623959260669640768609394696217),(1169,16980517048),(1170,117660630114368),(1171,5111761468819357388612169588088857),(1172,138550478782588),(1173,138552827412535),(1174,279803768023152512159233417241),(1175,107598567364772951415431204),(1176,9334872209761770315830),(1177,139650862153783),(1178,864753257909059625),(1179,17181712599),(1180,141304223744064),(1181,9335119983066211024996),(1182,90673421170501635002310673),(1183,12752183319),(1184,3023177),(1185,4612172460519766851664),(1186,100065759518744),(1187,1932097572630560800),(1188,49849214274198931265674694322282496021),(1190,1144046262452805830),(1193,1769655),(1194,116560447397972),(1195,2292179711696774761222180664901661),(1196,34155733455309678701781017),(1197,139652339597376),(1198,279803768465896887926399508505),(1199,1053962173263822902),(1200,1008892082800304153),(1201,963857191877664917),(1202,64684320575458385446764693),(1203,1042401130417969196137072238600),(1205,30528955996465789566951449),(1206,12549718044),(1208,193520556802127),(1209,208922578231388),(1210,17181450423),(1212,117659018911784),(1213,111225344855148633400934441),(1214,12281438231),(1215,16174817463),(1216,12349489173),(1217,176486985211996),(1218,1466422),(1219,100066833457192),(1220,1441187618846269481),(1221,99135754491495030974652441),(1222,563009332753702937),(1223,1125997774250328198),(1224,154485746286624),(1225,16978903068),(1226,1657386792259280944),(1227,16979066908),(1228,153933775577095),(1230,1441205211435089949),(1231,10330469437794794242065),(1232,864785694038827049),(1233,1139541013222342768),(1234,1135035763589218428),(1235,127248740497679774533287961),(1236,89464348029139843910148101),(1238,29319587364915350897664025),(1239,1008895386972848156),(1240,12952371228),(1241,123151745122332),(1242,131948911886364),(1243,1441187617638129681),(1245,37782916823603376439337033),(1246,1062978170289602773),(1247,279807093712908632553433726984),(1248,139649990410366),(1249,37782658542144952042070041),(1250,13577880060690826919984),(1251,27985420396),(1252,17047625953),(1253,89464237222583958203867144),(1254,1441205211434975257),(1255,11806353092075116109849),(1256,118780098020886115820675078),(1257,2654360106766767139432033658823866070401264967394774794244),(1258,1153061708514549982),(1260,77682007170795373673767081),(1261,1876037),(1262,13134568225872584187940),(1264,209463139803204),(1265,25503244413),(1266,562996687229132825),(1267,68725181227033),(1269,37783101264017565820461081),(1270,37783101264013717529763865),(1271,17114341560),(1272,4612172460518826811417),(1273,12349317267),(1274,37783101264013718066536473),(1275,12349530260),(1276,8486371569796391895126),(1277,4612194982365254492201),(1278,84627943648315082530856985),(1279,13134644787616005070889),(1280,563005485268770889),(1281,1499157),(1283,14362787967),(1284,12886368320),(1286,4612194985665668907056),(1287,101167352135815),(1288,4612172457769041264672),(1289,9408852906269715636422),(1290,12064648055249806393410),(1291,123709353894071),(1294,4612194960923569791008),(1295,3023169),(1296,2292179711696774707174586888618009),(1297,1441205211435032607),(1298,99135754491495030840434713),(1299,99136086636478846428848136),(1300,9445872508951536042110),(1301,13221912710),(1303,11843278096073809510408),(1304,9445872506202085826686),(1305,202864257794080),(1306,89464679944441726964629529),(1307,37783101313559911037378585),(1308,140204712853688),(1309,250085952602926880966257614870),(1310,140204713033918),(1311,125358687903844),(1312,84628386433217747979804692),(1313,140204712804530),(1314,137453383622834),(1316,17114833079),(1317,1144042962843959422),(1318,140752589594808),(1319,105565331120192),(1320,17181712597),(1321,37783101264007119117721625),(1322,130870389266233430349479961),(1323,107900798693555476030062617),(1324,628911625732486018982373203993),(1325,16175161573),(1326,1876053),(1327,11806353092076257017881),(1328,17181614233),(1329,111225344864155832655814697),(1330,279803768465896887926399565853),(1331,5192928283521507985457252730798112),(1332,11946762388),(1333,11946631316),(1334,139650863120448),(1336,138550679928919),(1337,138552827887740),(1339,17114603703),(1340,138552693194852),(1342,12544348973407935168532),(1343,1153054011731583152),(1344,1157525168248848438),(1345,15436529791),(1346,14564253849),(1347,131956697014313),(1348,194068164771872),(1349,1026913081601368137),(1350,8855446054062535483441),(1351,4612194980717128130608),(1352,37782916796572980434305056),(1353,16175079623),(1354,14295818424),(1355,140203907670230),(1356,117659959361576),(1357,8634107672321068671133),(1358,141304357847136),(1359,1053962173263577112),(1360,100617126486182),(1362,212522434585259104270048712509895716488465103276056582),(1363,1153061708313092311),(1364,77380661420844623282774231),(1371,131955757670512),(1375,1585388571379613728),(1376,140204578537635),(1377,9224331401442813452422),(1378,16980517047),(1380,139652339302428),(1381,14362337352),(1382,139652339761236),(1391,8264970105220118610004),(1392,117110270664857),(1393,117661972070486),(1394,116561118265408),(1396,117659757854806),(1397,1769625),(1398,17181638809),(1399,15302287460),(1400,279803768724151304958333263904),(1401,116560447176758),(1402,14227898452),(1403,12349284499),(1404,1008907482473635936),(1405,15033852000),(1406,139648245416020),(1407,2072634),(1410,954863736786714770),(1411,1417274),(1412,1134996176539451420),(1414,9372081028506978877609),(1415,100067168403484),(1416,100059182366748),(1417,15827815375333176713248),(1419,118477608307068424572575750),(1420,8412724156710349512773),(1421,16175079607),(1422,208915598630997),(1425,111225344864159682825560109),(1427,34155290679404314486874137),(1428,4612194960923569791017),(1430,89464347903039054343880729),(1431,819717261635272745),(1432,125351036813340),(1436,794813122560893141157247393800),(1437,1153054011731836977),(1438,314462462345670801870058397721),(1439,626466879183182193674789658649),(1441,1139543208150614056),(1446,10330559522981749661718),(1450,139103322169528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c05382790811 0x1e9c350899d121a 0x2584188803504ea 0x66213ac35f0756) (w 0x2a1c1458275038a 0x4c16082310052 0x6661f6801504ae 0x9d625e8ac50dd5)) (q (w 0x2cf425e8ac5123d 0x8ec04186d284f3 0x1e343c5841d023a 0xa413a803504f2) (w 0x66400983ed0462 0xd7c32542758582 0x4c0cc801504ea 0x2d5410389868333))) (q (q (w 0x1b0425e8b4284eb 0xe14157427980ae 0x202446382a106f6 0x169c1d9855f0bbe) (w 0xc0446284830b46 0x1aec08e86c11516 0xd7c1d586830d62 0x9e435b835f0c96)) (q (w 0x4c12b801504ea 0x237a0ccc19907da 0x14ac2eb88e3167e 0x15c16e427589fa) (w 0x11e41e5878e8517 0x82408e80610542 0x1e2c0e3841f0602 0x8c4014828b0f22)))) (q (q (q (w 0x9d412b84fd00e6 0xfb400980150332 0x1860cc801300aa 0x1ce5aa81ef0a71) (w 0x156c37582510df5 0x168c2d284bd11b2 0xc0c15482530b9e 0x2fc27e8073038a)) (q (w 0xd7c32583ed04ae 0x540cc801300c2 0x1adc0e2898680c3 0x54009806104f2) (w 0x1f7424884fe802b 0x76c3da88690a02 0x9a402b84370972 0x1f7410c89d880c3))) (q (q (w 0x18425c878f12aa 0x4c13488d30462 0xd944254061802a 0x28843d240738432) (w 0x106421f81c30972 0x8ec4078a3f063a 0x2b2c0398a07054e 0x54030825707da)) (q (w 0x46c41f40738026 0x234c0398ab68333 0x281a009c013002a 0x5403080130a9e) (w 0x18400a8219036e 0x5618084828027 0xc9a030c96503e1 0xc2a039c28d0122))))) (q (q (q (q (w 0x36c1134209806a 0x94e11c86a681b7 0x1b0212bc3b3157d 0x258c40a42758386) (w 0x76c4b2805d034e 0x2440d9405d840e 0x1c3c11786988367 0xa2e001860084f3)) (q (w 0x21f204ac3930129 0x228c4db42c18a4e 0x2543a242dd933e 0x1fa426b8b1d0e0a) (w 0x9dc2d085a30f96 0x2102182c2dd038e 0x21f216cc16b05b2 0xb413b430b8a46))) (q (q (w 0x3c16d80f4805b 0x32c076832900d6 0x18541f1857d0b96 0xe5404888030c36) (w 0x1ae01685c90036 0x66c13b40f592da 0x25b42b685a101ea 0x1a84160869a81eb)) (q (w 0x88c11782790d4a 0x137411786a48583 0xc9e3f386b8863b 0x18a21c2c7e70d5d) (w 0x190c1c2815b0fce 0x7040e180c110b2 0x1f9c35040c18376 0x1aac11786a502b7)))) (q (q (q (w 0x112c27843858446 0xe12060cb1d0182 0x6ec0e183858026 0x175c3de43b781ea) (w 0xb0426e87a10f56 0x168438082410026 0x1b9a160c3b704ee 0x235434343bd902a)) (q (w 0x168c26b84c3045e 0xb041c283b704ee 0x1a94185869a8583 0x9e6111822f04f2) (w 0x16843f480bd0581 0xb0607a83b704ee 0x15f4076818d1319 0x6361ca80910c36))) (q (q (w 0x63406080f70b91 0x66c16083950026 0xb6160802d01ea 0x9e2060c42d0309) (w 0x4c088831d023a 0x3d601682410986 0x64c0c880110089 0x90418e82788023)) (q (w 0x616454898e808b 0x6361c982db0645 0x21428980c10451 0x81c40a852303ee) (w 0x8bc35289610d0e 0x3d418e8045068e 0x90400980bf0312 0xb408e811103ba)))))) (q (q (q (q (q (w 0xb6016811112da 0x11639e86451081 0x21625b8349098d 0x1a4a060c9c70bf5) (w 0xb6016822f13ce 0x5fc0bd89d105b1 0x64c0c6801081eb 0x46458b855901ea)) (q (w 0x18542e5861b0aca 0x46274883109d2 0x210207ac4430386 0x1be20b5c2dd02d6) (w 0x636242817f897e 0x1bec008c4430021 0x1b9c37681bb031a 0x1f7435489e70c5e))) (q (q (w 0x2cbc354418d8a46 0x63411c86c68327 0x1f5437989e70d0e 0x63618585230a26) (w 0x1ae363806b161d 0x148413b86fb0386 0xecc30d85150b52 0x4741c4882709d6)) (q (w 0x90c0c686ed0dea 0x66e1208245048e 0x205428a834f1089 0x76c48881848453) (w 0x231c3584185840e 0xe2427586190bbe 0x61213cc6bb023a 0x1aea0c2c20713e6)))) (q (q (q (w 0x1a82160c1851212 0x1a5434d42d98b92 0x63416085c9107e 0xb0640a80a70052) (w 0x1b741c487ed139d 0x107c16a42dd8f4e 0x186c2d482770ebe 0x1dcc36b844309d2)) (q (w 0xc7616e89ed038e 0x1d0432480110dad 0xb744f681c70ee6 0xb644f6869a8693) (w 0x172429083490472 0x205405382c10faa 0x914120818d0336 0xb40148243048e))) (q (q (w 0x66e0c286fe831b 0x1f5429880110f79 0x1b840cd86c50376 0xa44f386a50472) (w 0x1bfc3a987850cb6 0x24243d540118026 0x4c37f80110337 0x9141238243031a)) (q (w 0x4601682410052 0xad20c6c2390d49 0x16a42af89b7003a 0x7601a861b0c2a) (w 0x157c45783210565 0x1fdc13b85a309ae 0x7427584e9085e 0xd437c84170546))))) (q (q (q (q (w 0x2a4c18686eb11f2 0xb4431786ed0df6 0x763548523079a 0x14fc420802f024d) (w 0x1fa446c8b1d0e0a 0x23404985a10b46 0x64c0e3830504ee 0x18bc37386ed003a)) (q (w 0x5fa00ec6a905a2 0x23637d8a9311f2 0xb54239814b00dd 0x159c2198a0d0b0e) (w 0x30c4e9414b8c36 0x186c0a5816b0126 0x9ac4f38243048e 0x24e12285410b06))) (q (q (w 0x24c58e87051081 0x7408c808d0326 0x1f7435481f50de6 0x91c12283cd0a46) (w 0xb4431786e70dda 0x136412184db12be 0x1ad4035401d8022 0x1bb412287e70df6)) (q (w 0x13ac30d85a9023a 0x90c00e86f50712 0x1b1c29081ca80d7 0x1aa44f689cf0df6) (w 0xf640d682fb00d6 0x18642d485df04ee 0x4741c484eb0c36 0x136c4af801d0dea)))) (q (q (q (w 0xa4121801109b2 0x1ae53b801d805a 0x26bc31a856f1179 0x1ac2e481f10112) (w 0x80c45481f9014e 0x442598241003a 0x81c2918588811b 0x30e43a86c08127)) (q (w 0x21d416e823905b1 0x205410380a70186 0x1ac046801d0482 0x1a6c11c831c8187) (w 0x50413c89ed027e 0x30c247820703ee 0x90400e808d00d6 0x91c12280110966))) (q (q (w 0x1aa2008c02d0052 0x2b200ec6fb0fce 0x3d4370406b86c2 0x1ef44f386a50472) (w 0x1d4c3c2865b1636 0x4c0cd80130e36 0x91412382430dfe 0x4c01680110e36)) (q (w 0xb63b780448023 0x11626884dd0e31 0x2363cf82310e1d 0x148428a81dd0109) (w 0x44022808d0052 0x8c438b40858482 0x21600880850f76 0x1e7a046c38b01d5))))))) (q (q (q (q (q (q (w 0x114120830b0462 0x248436140ad8022 0xdd42bc80e28187 0x22f403683d300fe) (w 0xe2c3f884d70bbe 0x1a8c2d185a70122 0x36411786b50386 0x1ea4125824d023a)) (q (w 0x4432b87810dfa 0x1b60428231015a 0x24426b893f0189 0x8bc35a86a30b46) (w 0x9043d4811d01b2 0x1b405682310022 0x2052036c029010a 0x1f5203fc2070172))) (q (q (w 0x1fc06140858a42 0x24c3d480850f76 0x1e7c37e80110482 0x1fe03682430022) (w 0x15ec47281270fa5 0x235c0dd856f0ae6 0x8ec34386c70122 0x105c0318065047a)) (q (w 0x1be424383c7006a 0x28f428a89310dd6 0x148404f811d003a 0x1bd437686e70c5e) (w 0x151c43f86fb0c62 0x146c11440658026 0x4c2a380650127 0x1ad411d86c680cb)))) (q (q (q (w 0xecc1e985e30b52 0x47428d85151262 0x4c2a3887f0dea 0x106c09d8160813f) (w 0x4c2a38092815b 0x189a032c065013e 0x91403240938012 0x1fc03682410486)) (q (w 0x19452486f280cb 0x196036824300fe 0x1ad401e87c11549 0x168c2ed80ed0652) (w 0x15bc26b857b0f96 0x1a8c0488b4d0716 0x1fe0088a7080db 0x1ad204fc7230fa9))) (q (q (w 0x1a8c36f8b4d1146 0x2e6008822f045a 0x2744033817b031d 0x177c1b388bd070e) (w 0x169c017859309ae 0x1ad444b85a10b46 0x61436f88a10d86 0x195c13480e50472)) (q (w 0x1f5408e874f0f02 0x2e438c8247048a 0x29c04287bb013e 0x441208013102a) (w 0x2e438c824500da 0x2143dd809f023a 0x29c00987810cae 0xbe0088241102a))))) (q (q (q (q (w 0x1b60088013013d 0x168c26b8a031179 0x4411c86df0d6a 0x27e1208815014e) (w 0xca435a803d1549 0x15ec3e585a301da 0x2d341c5856f09ae 0x47404f86a30122)) (q (w 0xb4404287bb00da 0x136402289a5048a 0x2054053802f09b6 0x195c032824100fe) (w 0x1baa017c0110f02 0x1a1c3ee86a913fa 0x1baa01ec51b047a 0x257c3c186f7116e))) (q (q (w 0x1a1c04884fb084e 0x1082022c51b047a 0x257c01f804301be 0xdec1d280ed01d6) (w 0x1bb42bd87cb008a 0x1b1c11e86870122 0x15bc01e403f8476 0x8c40148245007e)) (q (w 0xef407b801b0a1a 0x8f43438111014e 0x151c28d8241147a 0x1bd201ec0b10026) (w 0x8f4343803d0366 0x2c428d85150766 0xf600985470482 0x24a021c24315fd)))) (q (q (q (w 0x143401f4045859e 0x15bc3e587550dea 0x8f43438111169a 0x91c12186e70c5e) (w 0x144c1188029048a 0xf400985470482 0x1940178a490a36 0xf612186fc805f)) (q (w 0x1bd201fc5d5077d 0xfa032c7110486 0x1efa018c1fd0062 0x8f43df403f8462) (w 0x864362406d8022 0x4c03686a480ff 0xbc01f406d805e 0x2d3201fc0130022))) (q (q (w 0x20542d180a709ae 0x90c37086ff0d6a 0x23bc01f871b0476 0x1efc12087230a52) (w 0x1b40098011005e 0x90c3ea86fe807f 0xbc3df82310e36 0x4601f80130022)) (q (w 0x1fd2017c7f50de9 0xc1c30d403f8022 0x24e3f984e880db 0xc9c35d8a9300d5) (w 0x1bd204fc5210fce 0x2e64d987a7113a 0x1bcc36a889d0f39 0x1fd404f80b903ea)))))) (q (q (q (q (q (w 0x2fc11782390052 0x130435f40c38022 0x743f38a9311f2 0x1f9c01f86bb091e) (w 0x2e42fa8a9881b3 0x36411780290fea 0x2e600880c3068e 0x29dc4d988990f4d)) (q (w 0x4405c87f5010a 0x7d401f869a8173 0x130c05c80c38d32 0x7da06cc0b90d0e) (w 0x1fd434d40e384b6 0x4405c80d914ee 0x1bcc260879a8173 0x2fc549806b11f2))) (q (q (w 0x1524571406b8a46 0x71c13785a10fd2 0xc7c03581f50f3a 0x2aa2035c0b90022) (w 0xfc2dc40d9890a 0x148406c84c681eb 0x4407a802e81b3 0x3d626e80d9005f)) (q (w 0x69c53f823903ad 0x100c3f2805301ef 0x2a9c1a684d90a2e 0x131c24288f901b2) (w 0x3d43fa802f0a42 0xbe0ae801104d2 0xaca07ac03f0f2d 0xd420f82511632)))) (q (q (q (w 0x17042d582a50ebe 0x156c3828095163a 0x16943f488d90abe 0x9bc1fd85a10b46) (w 0x1dcc3d38a8d0b72 0x574008803f0e82 0x1bec4f686f4827f 0x3d4017813f0297)) (q (w 0xbe06180b900d6 0x2a4c035c8f908f5 0x152457940c3868e 0x1bec02f85a10fd2) (w 0x4418f80c30986 0x131a061c02f0172 0xd1c18f80bf06da 0x130c0a540f58a42))) (q (q (w 0xbc05c80c301ea 0x2a4c47c8382805f 0x17602e81588187 0x3d626e825b0451) (w 0x1fd44d98b290f4d 0xbc0088a77010a 0x7d4495402f8172 0x285415240858dfa)) (q (w 0xa3447582af0862 0xfec17287b10832 0xc04463837d0ce2 0x177c26183870ece) (w 0x168c2d388530abe 0x1f9c3dd82710b42 0x1e04008831f0d86 0x1ea408e86fd0e9e))))) (q (q (q (q (w 0x9b205cc02f010a 0x3641b6413f945e 0xc7c05f8671098e 0xbc43d8521010a) (w 0x3dc4d2414b8026 0x145c26c80530806 0xdb4553834d01b2 0x19c4263848511f2)) (q (w 0x57418f8269017e 0x1a8c042814b0a42 0x2e449380b9005e 0xbc00880850f52) (w 0x20fc0a68b08810b 0x21405f86c300ee 0x10fc3194077805e 0x3de20a86548173))) (q (q (w 0x47413689a70b45 0x1dc0dd8a770f52 0x1a8c04282390dbe 0x23e2017c011005e) (w 0x80c0f840779526 0x2b14061408583b6 0x147c3ee40c3847a 0x1a7405c86908297)) (q (w 0xc7c0a5868305ca 0x8f44c980c30d42 0x113c3d740b9805e 0xba061c9a31276) (w 0x36434c414b847a 0x151c26084c30d3e 0x1a1c3508013005e 0x1a0c4ac869082d7)))) (q (q (q (w 0x1f5434d816b0fba 0xbc05c814b0a36 0x1284170830e805f 0xf0c02988c307be) (w 0x6ac13240b990fe 0xf0c05c80fd1186 0x1fbc37e40b990fe 0x2e605c886a81fb)) (q (w 0x1e620a5c7ef0d85 0x5ae3ae86b904be 0x1bac354825f0ded 0xb940fa816b0986) (w 0x148c017831f0fba 0x5640038b0482d7 0x76c40a81fb04c2 0x29dc0b5417f840e))) (q (q (w 0x616048880082d7 0x44400884c101f9 0xfc3db40fd805e 0xfc3b3418f8f4a) (w 0x3f40c741938ebe 0x6ec09f40fd82d6 0x1b6401a84170292 0x62c136413f8d7a)) (q (w 0x17442e685a90f9e 0x22ec2b4828d0d4e 0x244088801112d6 0x62c09f86f68317) (w 0x4fe08880110dde 0x1afc3d6896b0f49 0x1f6c3b1413f827e 0x3f402a823b027e)))))))) (q (q (q (q (q (q (q (w 0x1563f3816b005e 0x169c477838b1625 0x9c43f781930f52 0x44400880130a36) (w 0x9c207ec16b005e 0x3f43ee413f905e 0x25743dd418b80aa 0x1fbc0a581930f52)) (q (w 0x1e9a0a5c0110222 0x63e3af86bb164e 0xecc0c7838b027d 0xc7c07e814b058a) (w 0x5ac01781110022 0x290202ac18b00aa 0x44437e879f1322 0x168c3688a7e827f))) (q (q (w 0x27f426c84d70fca 0x27c553875f01b2 0x4405f8521090a 0x1540b5802f0222) (w 0x1f740c74055868e 0x5ac017805501fa 0x44400889ac80ab 0x1560178055013f)) (q (w 0x154017809f0875 0x14843ea805582d6 0x1fbc39184c8813f 0x4c01781110022) (w 0x284207ec055040e 0x20b43b3414b887a 0x146c477827102d7 0xe2c02a80130faa)))) (q (q (q (w 0x44404f80fd0fde 0x13c2017c011005e 0x51c05540558fd6 0x272204fc12702ce) (w 0x235c46740fd805e 0x9b42d184d70ed2 0x8ec36286e10376 0x47401f87bf11a6)) (q (w 0xbc00880fd0f56 0x2c5c015403f8026 0xd40938167028a 0x1d4c3c2865b083e) (w 0xafc3b481c70026 0x2543828b1d0b2e 0x168c3f484d711b2 0x16dc362805f0b42))) (q (q (w 0x4437f89370e46 0xfc3de87530f0a 0xae1e6802f0026 0xaa04ac03512cd) (w 0x1cea015c36112a6 0x2fc26186ff07c2 0xbc009802b0f42 0x1da420f809481fb)) (q (w 0x168c26186ff040e 0xac3d0801100be 0x1ef407e86c5038e 0xae0178013007e) (w 0xbc13484e51619 0x5e423b8424812b 0x165c02382990872 0x16d42aa85590b1e))))) (q (q (q (q (w 0xca41ba800f0072 0x32c2b5811f118e 0xe2c04680ed102e 0xbc3a987850122) (w 0x1f2c2bd859f0026 0xe1c2d184d70b42 0x4413885a70bbe 0x2543df88cf023a)) (q (w 0x1eac01f87bd02ba 0x3e009802f0056 0x3c36289590ed1 0xac3d5803f0f7a) (w 0x1f72007c02f0026 0x294437a40118a36 0x1c1c35d402b8de2 0xe62918a4c805f))) (q (q (w 0x1e9a01fc35d1425 0x1ea436b87e7113a 0x2a0401540478bea 0x3c1178029008e) (w 0xbc35b402b89fa 0x9fa015c00f0056 0x2f43c840478486 0x7c2046c6b70fce)) (q (w 0x8640db89f315d2 0x28ac25b40958146 0xd041ce87d909b2 0x1ae41af831101c2) (w 0x25605180950c56 0x111c48287e70d79 0x234261809509d2 0x47413885a10fd2)))) (q (q (q (w 0x4c2046c00f008e 0x1d9c57884c306f6 0x1b0c05187e70f76 0x11c08e808d0f26) (w 0x25436c408d801e 0x16843f485490986 0x1a9c3f382710dba 0x11c04686d30dbe)) (q (w 0xae015811d001e 0x28c10c898503e1 0xac00786f10d52 0x11e268851c8057) (w 0x1272015c23d0055 0x11aa046c3010826 0x54441f81d9029a 0x9a4106887503b6))) (q (q (w 0x2343db40ed801e 0x3b401540fd8ece 0x3c0b286b681db 0x1582015c02b01da) (w 0x23b406440ed8386 0x1f141f481370556 0x70420789dd002e 0xf8c0888a110362)) (q (w 0x13c430a85e70c36 0x3b200bc4470722 0xd7c3cb40ed8222 0x2a743ee411f8f16) (w 0x51652887a8826f 0x12da0a8c02b02b5 0x8fc0adc4dd03ba 0x1f9c3c887c91072)))))) (q (q (q (q (q (w 0x5e6015800f04d2 0x23c045847f02f9 0xed452080170aae 0x1ffc3ce876505fa) (w 0xd9c1af85f913e2 0x6c43e48a230a8a 0x16a41f185df0382 0x183c30d86191422)) (q (w 0x1d2c3be87af09e2 0x1f9c48287910ca6 0x47427e800f02f2 0x4dc0a8801d0722) (w 0x5c3f386dc802f 0x5c3f387ba802f 0x1a5c383869a802f 0x3b622180ec803b))) (q (q (w 0x3b436980390dad 0x512076c00f0432 0x7407687930e46 0x1a7a00ec4fd001e) (w 0x104c2388a950802 0x1a44180849d0932 0x1ad42d282190ab6 0x1a8c34284430386)) (q (w 0x1ad2076c00f0d2e 0x1b6202ac44300aa 0x28dc217843d07e6 0x4de1c880550d9e) (w 0x1e4c10c81b714e5 0xb9c2364145801e 0x3b409b814482a3 0x5e0158017003a)))) (q (q (q (w 0x11a00ec35f10e1 0x5a023c4590a32 0xd7c26340118022 0x1b042908a99002f) (w 0xba09bc00f0d6e 0x16843f484f10722 0x1adc09b84430e6e 0x4434186a7001e)) (q (w 0x242c533402f8056 0x7435b41378602 0xbc3618a99001e 0x1e409140118022) (w 0xbe56181f0803b 0x7cc03cc00f0491 0x48e00780110d6e 0x1e440a2c39100a9))) (q (q (w 0x1e4c0918521108e 0x3c34b86d309fa 0x146c03c41238056 0x4435b81f30246) (w 0x3b434d4079801e 0x1ec421f80fc81db 0x1ad42d2855b028a 0x10f451b40fd8386)) (q (w 0x1b6436b86cf0247 0x1f5400841798dbe 0x20fc1978a4282fb 0x76c017418b83b6) (w 0x1dd4284850f1152 0xaa41af8311034a 0x662017c0d3041a 0x3f4255418f8a42))))) (q (q (q (q (w 0x3b40bc85230a36 0x148c28d854f031e 0x5f4017857101a6 0x83405f802b00f2) (w 0x51436040118022 0x1a0c35386c30d76 0x146c29185210022 0x12b2008c02b02fa)) (q (w 0x90c583402b8486 0x1e61ae83dc805f 0xc42e981810b2d 0xf641ea83bf071a) (w 0x89c11280cb0ad6 0x169c2cd84d70bbe 0x54138859f0b46 0x1324423811d0602))) (q (q (w 0x19043b583470eb6 0x56121800f0e72 0x3c00a84c30f11 0xc62768276802b) (w 0xc2065c43d0f19 0x135c2bd87e90b46 0x205405380c50ade 0xc60888241048e)) (q (w 0x1f744238391095a 0x5437882390d2e 0x1f9c11687910052 0x19043b584fd0432) (w 0x1adc008800f0e72 0x251a00ac00f0f26 0x211c2d383010722 0x1a5c2648111118a)))) (q (q (q (w 0xa411c875b0486 0x8643f3822d0f22 0x1adc00884fd001e 0x20fc00786f10f26) (w 0x4200ac0150112 0x48c37b40c5845a 0x3b634386fb0dd6 0x1bac0768599146d)) (q (w 0x231a076c6870df6 0x1a643ce875d0722 0x9c42d385df0986 0x133422080ed0486) (w 0x8643f3823912c2 0x31401487030e0e 0x4fa07ec0150022 0xbc35187a9036e))) (q (q (w 0x1bf410c82390072 0xbe00a801101fa 0x1e743ae80e7118d 0x177c26182270d32) (w 0x9c42cf85a70b36 0x258421d80ed0486 0x1f9c11c803914e6 0x31401487030432)) (q (w 0xbe00a8011005e 0x16fa073c20d036d 0x18242f085b30246 0x153c04d811b0c0e) (w 0x39c2b8883f0472 0xbc106803910ea 0xbe00a8011017e 0x39e1a08a9b067d))))))) (q (q (q (q (q (q (w 0x3b62d1855f0569 0x1a0a07ec521098d 0x168404a87e90b86 0x50c35d811d04e2) (w 0x541af83470d86 0xa401786a90486 0x148400b4095818a 0x47414786ba8237)) (q (w 0x16a446282710d06 0x46c36085490c36 0x1aa412180950d7a 0xbc36180c50052) (w 0x254c00a831106be 0x25e404ac01506be 0x16d209fc02f0d52 0xc446380c9011e))) (q (q (w 0x1c440a81cd014e 0x27341ec8241048a 0x16a41f185df0b9e 0x209c30d86190776) (w 0x1aec4b083910b86 0x81c12980390d06 0x1acc00a80110312 0x31401486290d5e)) (q (w 0xbc04a86b90d86 0x4411d8015827e 0xf6c07d801c8023 0xf0c188835500f2) (w 0x6ac031401d86ba 0x21f428880530202 0x56c00e839f09b2 0xc441aa8775051e)))) (q (q (q (w 0x12da00ec35d0786 0x81c507402f8a0e 0x9d2018c1db131e 0x4ec35640538376) (w 0xfaa031c72b0d96 0x21843654071888e 0x1b2a03cc72b0e62 0x27fa04ac0130a5a)) (q (w 0x6fc05640c5883a 0x32642d88b6815b 0x3ee0bb81af0321 0x15f42b2893d0fa6) (w 0xe4422384ef0c36 0xd7c23041438226 0x5e62f3818682b7 0x1c9a0bec35f054d))) (q (q (w 0xda451c41819482 0x1e540078680831f 0x86c38441938026 0x76c02e89648333) (w 0x45c13b405d840e 0x4de08e81368337 0x1c7c14683f70e55 0x16c42e341a5850e)) (q (w 0xe540d28328834f 0x6961ca88f30122 0x13220d5c44309e1 0x86c3f041b18eda) (w 0x70610d85028367 0x1cca0e5c8750e5d 0x55444f41cd8e12 0x12e44ad8a6d0e5a))))) (q (q (q (q (w 0x170c39881cd09fa 0x1ca445d85cb0c2a 0x1a2c2fb81df0382 0x86c044809d012e) (w 0x76c03a41cd8e56 0x86c4ad8a6d06c6 0x72a0ebc19900eb 0x172c30a84e9087a)) (q (w 0x75c39883890646 0xa3410d872900ea 0x1c7c0e681c10e3e 0x27ea03aca5d0e56) (w 0x20ac39241c18602 0xc4417a407580ea 0x72e31b8207053e 0x12da0e6c42907e5))) (q (q (w 0xe5c3ec81cd1412 0x23ea0e6c33f0682 0xa9c3ec84270982 0xc4c18883f707e6) (w 0x81c37281cb039a 0x77c38941cb8c6e 0xcfc1bc880b03c2 0x296c1fb87d90626)) (q (w 0x72c27e8537091e 0x26844df41cd89ca 0x115401a8301083e 0x1c7c14387d9085e) (w 0x19a418983f707e6 0x75e0e5872900ea 0x1a2c0738a091109 0x157c2ed88c70226)))) (q (q (q (w 0xd4180841f056e 0xd041bd82870e3e 0x1d433481d7067e 0x1ccc41a81cb0e52) (w 0x39e3e386ad039a 0x218c0eb84f5067d 0x1ab426380e70e62 0x12ec41a40e78f8e)) (q (w 0x81c0f484cc8397 0x7341c48724839b 0x14a4431807909d6 0x280c45a41d78e5e) (w 0x172c38f82e50e56 0xc7c1c481d70c2a 0x1c920ebc8630aee 0x14a411f81d702ca))) (q (q (w 0x1cbc2908a6d0e5e 0x76640587d883af 0x1a2c0f4c39112e5 0x8bc34541f58146) (w 0x218c39281a50453 0x91603a866903ae 0x186c0db83e30301 0x60604481f503de)) (q (w 0x60407384c503e1 0x218c122822f0d16 0x19a40eb81dd0aee 0x31438f40e780ea) (w 0x204c39387030d5a 0x6941c881130e4a 0x18542f380750cd2 0x8a443086190bbe)))))) (q (q (q (q (q (w 0x218c2bb80e70e56 0x3160eb86cb106a 0x204c073c1c50e4d 0x1cac43086190bbe) (w 0x1a2c1c88113039a 0x15dc4318245045e 0x19a40eb86cb106a 0x314372418180ea)) (q (w 0x39a062c2390302 0x44c1c888270772 0x31434581a50e4a 0x19a44318577106a) (w 0x1cbc2908a6d00ea 0x39e0d2868a818b 0x21120c0c0c50fa9 0x31426341a586be))) (q (q (w 0x1f5426086e4839b 0x105c59641d7818a 0x1cac20e816683eb 0x50453f81ad05ca) (w 0x136426d89010c1a 0x1cb43978485018a 0xd4288871f03ae 0x130c393834d0e3e)) (q (w 0x314397848511f2 0x1b942c2831f039a 0x29b40eb872d0302 0x18e439841818302) (w 0x245457241ad932e 0xc7c39788f90542 0xd40eb872d1266 0x235c0d641cd8dca)))) (q (q (q (w 0x1fa40e685bd07c6 0x19a406287d50302 0xd34153418180ea 0x131c19684b6835b) (w 0x11e02384c6839b 0xb320ebc1d70e59 0x6043944229890a 0x1b9403b89328303)) (q (w 0x75c39784c9040e 0x1f74356871f0302 0x1c9400b82f480ef 0x1de264820700ee) (w 0x6061fb8287137d 0x183203bc0c500ed 0x1b92062c46908aa 0x1c9a0ebc933038a))) (q (q (w 0x1ccc15484bb0606 0x75c153424580ea 0x91403b848f08ce 0x75e438863f12a6) (w 0x11240ca82db07dd 0x92610f84ce848b 0xda4125c21f0999 0x94610f8892849b)) (q (w 0x14fa0d5c3910355 0x27fa129c1330272 0x67c034425b90a6 0x9bc0b0816901e6) (w 0x19ea034c5670b52 0x443dc40f38022 0x201427441618026 0x3c33d4227844e))))) (q (q (q (q (w 0x97e051809d0f1e 0x7940a6803b0169 0x23d43c7403b8416 0x76c0f880890142) (w 0x1ee428d87b7040e 0x22c43b1414d8026 0x19ec40885a309ae 0x1ee429087b5029a)) (q (w 0x97c34f80890026 0x82e10381db03e2 0x3c33d814d0fa9 0x1d8c1ad87b4829b) (w 0x9863d6838910ea 0x1f520a6c14d0e59 0x1ed2105c6bf0416 0x1d8a135c72d12fe))) (q (q (w 0x9ae1358443146e 0x1b6c13588290cf5 0x1cb411a82330d3e 0x82e3db82070416) (w 0x9ae3dc80130e59 0x1ed444981610e59 0x19ec2a787ad0246 0x82c0ae876315c2)) (q (w 0x59434f82070f6e 0x1ee40c58a3882c3 0x58411b872d0026 0xa240e04161840e) (w 0x1afc4bf87b50ec6 0x82e12a80da8383 0x1e6c25d85e90f71 0x1d8c4fa867b06c6)))) (q (q (q (w 0x70444987b512a6 0x8cc34f87b70db6 0x1e3c0a68235046e 0x1ed20a6c20702c2) (w 0xe544bf885f0886 0x8dc11987b70db6 0x19ec00780910e5a 0x5860a687a506d6)) (q (w 0x1ee439680570f69 0x15e29185350a62 0x3c34f82350e59 0x22b4265867b02c2) (w 0x5343d2820700ae 0x285c01c826a80af 0x5343d280570f1e 0x80c0b84057840e))) (q (q (w 0x58610089f6829b 0x24ba0a1c13b0285 0x22cc3cd40c98192 0x70602b8a8282e3) (w 0x19ec3c789f50ec5 0x14944fc81711086 0x1a7c3cd81c10f72 0x1ed411b87b7046a)) (q (w 0x15c37c84c31126 0x706221871c82e3 0x9820b8c21502e1 0x1a243d2821b05ca) (w 0x4c3dc800f0cf6 0x9563c781710e5a 0x86c12a87090f6d 0x9563c7800f0cf6))))))))) (q (q (q (q (q (q (q (q (w 0x5c439680130f72 0xa240e38a2084c3 0x20ac35f867b0ec6 0x15c37c82430fba) (w 0x5c4396871504c2 0x12dc0f58a3884d7 0x17c445c840b066e 0x9ac217886b1462)) (q (w 0x98402387870f6a 0x4c3dc84d10a36 0x1d8a0f5c1710e5a 0x9cc2d2855b0c9e) (w 0x1be412186db10da 0x1eb438a811700ae 0x1a7c0b8872d03d6 0x46c1af87b50756))) (q (q (w 0x15c37c84c30f36 0x1cb400987b904c2 0x11ba0f5c23b02e2 0x7ac3d283a10172) (w 0x15c37c851b09a2 0x5c439680130f72 0x1c1c13040b984c2 0x5c439680130f72)) (q (w 0xdec12f80e083d7 0x1ed40a280550d3e 0x1e94261879b0236 0x2e43db826103d6) (w 0x1cb433d80130f72 0x51602b86f902e2 0x1fa411c85c30d3d 0x1edc12185cf0b42)))) (q (q (q (w 0x1cb433d87150172 0x1b6c02b86f902e2 0x148c00e40b9828a 0x1be405c87a508de) (w 0x98400987b900ae 0x98441581710e5a 0x13740ee8a44803b 0x5c439680130f72)) (q (w 0xd444b40b9803a 0x2c408881bb028b 0x1a2433d80f30ec6 0x4c3dc80570df2) (w 0x3ce3cd81710e5a 0x2c40dd81450ec5 0x1e6c02b86f9027e 0x1b6c07987a5022e))) (q (q (w 0x2e400987b9045a 0x8bc34f81710e5a 0x8c4415867b003a 0x4c3dc8255003a) (w 0x273200ec1710e5a 0x2a244634057838e 0x3ce2a585488173 0x4fe0118025015d)) (q (w 0x7fc12c80130bed 0x23fc0f188790cba 0x9400280230006 0x18c402d805900a2) (w 0x182425685e082e3 0x3c424803f02ca 0x90410085f704ce 0x2bc0ff8a0f0516))))) (q (q (q (q (w 0x140118003130a 0x1640288027004a 0x5c4111863100b6 0x4fc31840278cb2) (w 0x940ed883c807f 0xc01f80270c62 0x283a013c631040e 0xfe31889850402)) (q (w 0x4dc028ca1f1399 0xc431840af883e 0x1400185bb09a2 0x76c0ff4003804e) (w 0x8c00184fd04ce 0x18c402d8059004a 0xe01f81710446 0xa002c0351225))) (q (q (w 0xfec15440038ca2 0x96242801c8047 0x72013c4010039 0x100c00e403f880e) (w 0x16e202801c80b3 0x7209fc3fb02b1 0x55400e415382a6 0x56647c801c82ab)) (q (w 0x720b8c4890039 0x20400e415782ae 0x7ae4a6801c8103 0x72069c0d30039) (w 0x2a5c00e40cf819e 0x88e1fd867483ff 0x7212ac3fb0c79 0x124c00e42598ef6)))) (q (q (q (w 0x9861e5801c84bf 0x720a7c14f0039 0x13fc00e42678a02 0x9b61fd838284d7) (w 0x5fa06cc0d90039 0xfec02e417f87f6 0x76114801c80bb 0xd5a114c4c30be5)) (q (w 0x3fc2d941038206 0x187c30d808907c6 0x178430483af0b86 0xb2c10381650072) (w 0x3c30584e50586 0xe600180130b76 0x55a081c35f0205 0x16ec00a815d0982))) (q (q (w 0x17fc141801309ca 0x4c2dd80150072 0x40c114403989ca 0x2fc1418031130a) (w 0x290c268800f0c16 0x16ec14280390c0e 0x7aa018c0030026 0x6c05940398a66)) (q (w 0x2ce06587908037 0x83c1b188c10995 0x40e00181ce8197 0x98a0e7c00304b9) (w 0xc16141eb8006 0x8a60018284841f 0xa0212ec0030595 0xc19e42638006)))))) (q (q (q (q (q (w 0xe001861e84e3 0x19f400980110f79 0x57410e82210e5e 0xeb213cc1b704eb) (w 0x7ac13240f381e6 0x1ec08281cf0346 0x1ee2898511094e 0x1ea20d1c1e5096d)) (q (w 0x8243af41cf846e 0x7ae012851083cb 0x22fa132c23b0f51 0x4ec497427f94ae) (w 0x654074869a8503 0x15942a68323047a 0xa0406485ed0bd6 0x1b5c0e1843f0276))) (q (q (w 0xa343d487a704ca 0x3a60e787290ebe 0x1e2c07487dd0d75 0x73c39480130e46) (w 0x57400840e98f46 0x1aec03281e48507 0x8f44b087ab0506 0x1c8c53086770f52)) (q (w 0x1960e787290026 0x796104897d1475 0x258411880650ebe 0xa0c35d813b047a) (w 0x70c0748a610cee 0x1ea43d382650dae 0x1ca400987230f56 0x192074c7a3039e)))) (q (q (q (w 0x3c3c58231158a 0x3a411d86d70f46 0x1960e787290f52 0x1eac03281990ced) (w 0x73c39480130f52 0x1eac0c785dc80cb 0x4c3d480650436 0x1bd2032c1cf0e52)) (q (w 0x3c08f84c30faa 0x4c39180650cee 0x1c8c26381cf0e52 0x1960e787290026) (w 0x259c4b085a304ed 0x1bbc01a820702ca 0x2a343d384150ebe 0x1ca414186bb01fa))) (q (q (w 0x4bc0ec40e99192 0xfc0ab850707ee 0x222a0e7c02702e2 0x7b41fb81d98152) (w 0x22143f241ed8622 0xd0414d8afb0152 0x73c153831103da 0x3a426384cd12a6)) (q (w 0x2a646487290506 0x4c39482150999 0x12a2054c0a90f56 0x99605481ed86be) (w 0x1eac2138833096d 0x4c1f9883903be 0x81c10c872902ae 0xd7c1538027042a))))) (q (q (q (q (w 0xa2619d81f0850b 0x1eac01c80130e51 0x12da145c5070856 0x1324145883915f6) (w 0xa9c1328027050a 0x7c2054c0a906be 0x96c2c241d583aa 0xd403282658c76)) (q (w 0x1e8c3af86bb083a 0x1ff2142c6d70152 0x6fc0dd87290aee 0xa1635d86d7050a) (w 0x4c54685210f55 0xa2e26482330e52 0x4c54681590f55 0xa9c14582150e52))) (q (q (w 0x2c1a145c28506be 0x1e9c21e828f9136 0x1bd400987ab02b2 0x19410a82070e52) (w 0x2a43d1835f054e 0x1032142c28b050a 0x2fc14281d504b2 0x2bec18f811f06be)) (q (w 0x8640a781d4823f 0xd7c1538afb023e 0x131a0eac4cd023f 0x71c1474285953a) (w 0xa2e032843d0e52 0x1bc16b82d30b29 0x9dc48b8811093a 0x96c2d085850bf6)))) (q (q (q (w 0x71c14586d70276 0x1eac142841b087a 0x81c39486f50026 0x1f1c35d81d5042a) (w 0x1e8c0328649023e 0x3a607480a98152 0x2a407484b90f55 0x1e9a054c0a903da)) (q (w 0x1943af889301e6 0x8543c5800f0e52 0x2a43c5800f0e52 0x1e8c05482e481d3) (w 0x86c57c40a981d2 0x243a074c0a90cee 0x27434d83950112 0x19dc0ef821b03e2))) (q (q (w 0x2b7c07480650152 0x77c05486770436 0x1db40e4406581d2 0x2a1413040a984d2) (w 0x78c07140e9899a 0x3ce0ee886681c7 0x110c0bc861509d1 0xa5c0d38308823f)) (q (w 0x21c02d417985a6 0xcdc4468a4a80b7 0x192c51483a90736 0x5f60be84c6810f) (w 0x1c820d3c88f0f21 0x26520eac7850026 0x7760e38057143e 0x78e0e38a331329))))))) (q (q (q (q (q (q (w 0x14840ac8a85099d 0xa16291806483db 0x192145c52b00c9 0xd84032428f86ca) (w 0xa9629a80648533 0x192154c52f00c9 0xe8403242ab86d6 0xace2988064855f)) (q (w 0x19215ac3a300c9 0xe9403242b78a4e 0xb061e18064857f 0x192161c3c100c9) (w 0xe6403242c586ba 0xb2e1e683c880cb 0xeba167c3cd06d9 0xf3429b42d1879a))) (q (q (w 0xabe15783a685a7 0x11e0438529008d 0x158a002c4170009 0x149401c40878832) (w 0x4c32387208073 0x134406c81fe85ab 0x1c84007866e81b3 0x1acc20f81e285b3)) (q (w 0x1e1406c82830efa 0x8f4312811105aa 0x13402582b90576 0x8dc39082bd0092) (w 0x6643c241e38eae 0x78e0f1866f05aa 0xb560f184bf0edd 0x19ba16dc2ab099d)))) (q (q (q (w 0xbac45987571316 0xb7628d82d505da 0xb860f184170ead 0x19bc00780170ed5) (w 0x248c10a821b0e42 0x5b2173c2d50a52 0x250416e416d840e 0x4c0e387850936)) (q (w 0x1df40b682f105d6 0xb760f182e105ce 0x5b416e88dd0e41 0x19ba0b6c6b303c6) (w 0x1e1428d82831166 0x5b416a80130432 0x84610888dc83c7 0x5b60b681e30e42))) (q (q (w 0x8540f1c2990995 0xb7614584c685ab 0x1e12170c28f098d 0xa140ea42e782b2) (w 0xc440ec41d5854a 0xbb60ea82e083b3 0xd1c25d82a705cd 0x1bb425e878485cf)) (q (w 0xd7c26389530a42 0x12c02482e7005a 0xaf415d82b9009a 0xbc417582c685cf) (w 0x1df2163c16d0f02 0xbc63ab82c705ce 0x12fc37681a50059 0x130425c87850a42))))) (q (q (q (q (w 0x124163877d05e2 0xaec15c804d0096 0xb20d2c757057a 0x130425f86ed038a) (w 0x134025804905ce 0xb1e15e82bb0572 0x232431280f90e41 0xb43c2835f02ca)) (q (w 0x130425f84b90dda 0x134025804905de 0x1e0415e82bb0572 0x772016c2ed02da) (w 0x8543598721083e 0xbb41af81b70f8e 0x20e401740f98eae 0x1e140ed89530faa))) (q (q (w 0x130c25d80270dda 0xb407c876f054e 0x20ac33782c70efa 0x12c02481a50c9a) (w 0xaf415d82b9009a 0x85410d82d8805b 0xbe264802d0ed6 0x250c1e888e90c99)) (q (w 0x25c42ec87cb0f86 0xbac01781d50712 0x134025804905de 0x1dac15e82bb0572) (w 0x1d5c0b68781005a 0x198c00786ca805b 0x12604e8239005f 0x24005826307ed)))) (q (q (q (w 0x12e45584d509a6 0x1702026c02d11d9 0xb402740f9805a 0x5b60168366809f) (w 0xdba055c02d0155 0xb409041a5805a 0x19e01680668243 0x27a0eac02d0a7d)) (q (w 0xb4129409f805a 0x50e016814283bb 0xb6a016c02d00d1 0x443704069843e) (w 0x94e00981c70386 0xb6a15cc2ab15d9 0x275215dc013108e 0x3e215bc2c1056e))) (q (q (w 0xb9207cc2970b62 0x111c17942bd9056 0xacc294838b0f7e 0xaac26642c7851a) (w 0x106421f895705b3 0xb1e16387bd0386 0x287408680ef0241 0x9a432d87bd05a6)) (q (w 0xe2419140ef8f7e 0x8940bb80ef0566 0x183c30a859b0b96 0x1efc223822709d2) (w 0x20fc11e86ff0486 0x1c6c04e828d017e 0x2bf416386a5045e 0xaf4077c7690f66)))))) (q (q (q (q (q (w 0x37404580ea821b 0x89611e86968243 0x188a113c299054d 0x132163c46308a2) (w 0x1a3c09c81af037a 0x52401a800503ea 0x13608b8696800b 0x7b20a4c4c103d5)) (q (w 0x474339821b0982 0x4c3ca82430126 0x5220d7c3730e4a 0x1e5426d81af0586) (w 0x1c341b987250026 0x1bc20a4c2c7045a 0x5260a481af8faa 0x90c02f87dd0d6d))) (q (q (w 0x186c2d487d50de2 0x1c340a4879109d2 0x8cc3924149845a 0x2cea0a4c7510292) (w 0x16a4260826f004a 0x8ec3c984e90c36 0x1f5437882430292 0x226a0a4c22d0e1a)) (q (w 0xb1e116870d038e 0x8e415d804d0125 0x1adc00a82190ce6 0x90c0a48791058e) (w 0x8ec3c987d50de2 0x1c92026c22d0e1a 0x1c92026c04d06ee 0x1e5400981498ffa)))) (q (q (q (w 0xfcc059404d809a 0x134217823b0f26 0x107401a80ec8167 0x19cc17d875b0b9e) (w 0x1e3425282a1044e 0x131c01281590436 0x90c26084c902e6 0x1f9c35b87d50de2)) (q (w 0xdcc39280130f2a 0x10bc116870d0166 0x37c0ea404d809a 0x214c0c340b381ba) (w 0x204412d85a081bb 0x1e5414186b70836 0x10443e240df8026 0x37c339821b0576))) (q (q (w 0x8c411787930d2e 0x1343698791087e 0x7f4083874281bf 0x39408b823f04e6) (w 0x1e540e1822504d2 0x2f43c9804d0da6 0x180c2d487e90bbe 0x1d6c32786050bf6)) (q (w 0x1343698aed0556 0x1e3406f80130f22 0x1c3412181ae81db 0x6920b9c78d01be) (w 0x82408c81110216 0xfbc0bb829102e6 0x214c0c88195048a 0x1d6c51a85850b26))))) (q (q (q (q (w 0x1c340e1843f0c82 0x134369813b01be 0x1adc3c687910836 0x19cc00987950506) (w 0x1e4a06fc14901da 0x13436980d91386 0x56411386b70f1a 0x1c9400987950fce)) (q (w 0x3b606f84c706e6 0x28ea085c6730982 0x1a5c0bf8111014e 0x19cc0098795047a) (w 0x1e4c08586f10d6e 0x272c2c2885301ae 0x19cc076875b006a 0x1adc0dd878d0276))) (q (q (w 0x1c9400987950fce 0x13436980df06e6 0x3b610d8874809b 0x1c940098795009a) (w 0x13617280df06e6 0x129206fc7d703e9 0x1272085c3f105be 0x156c3e783ef02f2)) (q (w 0x52614c83528233 0x7c20b9c21715ed 0x5cc10b80a11382 0x5dc52e879482ef) (w 0x61e17b82d882ff 0x8dc14e87bf0f7a 0x1da43ca87b3042e 0x1f720d2c17702fe)))) (q (q (q (w 0x1ccc0bf821701de 0x77c0f841a5834a 0x21bc26685bb01aa 0x8ec3df81870f7a) (w 0x1da457b81a50dc2 0x1e540bf87b3042e 0x72439940d582ee 0x5de06a8681001e)) (q (w 0x1b8c3df89f50ed1 0x1a940bb80a90a5a 0x1a040078733046a 0x1c0c3d040a981aa) (w 0x2a43ca86ff0986 0x5de22384f08153 0x5fe06a8a590d01 0x61e05486e30371))) (q (q (w 0x61c0bf82330dc1 0x1ccc05482030362 0x8d447387bf0d4a 0x534018417f8e66) (w 0x3c3ca80850136 0x2a40bf80d50d02 0x2c441f86fe8153 0x22407087a101ab)) (q (w 0x225c2d184d701fe 0x1b140dd80350336 0x225a0a6c11d0152 0x28c07087a101aa) (w 0xd408e814d0d4a 0x35605486c50376 0xb620a6c1170319 0x5360a6817f8436)))))))) (q (q (q (q (q (q (w 0x53434081110319 0x61e0f0847c829b 0x354340821b01dd 0x13dc37088570f2a) (w 0x1ef449c83e50476 0x71c51940d58a52 0x35405486c4831b 0x1a1a06ac7bf0e46)) (q (w 0xc5411441a5846a 0x10f41c884f0835f 0x1e443c686970f26 0x7560ed826a8363) (w 0x1620fec9e10c71 0x260445a405988e2 0xe5440186150b96 0x35437082390d4a))) (q (q (w 0x1da410281db01de 0x1e543ea82bd0f66 0x264c35140d58fc6 0x826316877e840b) (w 0x85e37080130d95 0x1b82112c5210a66 0x85a114c0130506 0x1b3a10bc285054a)) (q (w 0x1b82118c6d305ee 0x25444a426b8972 0x20ac33140958dbe 0x131c1b182f88523) (w 0x1f54363429d8cc6 0x8c214ec29d0577 0x45c46342318522 0x89411886dc857b)))) (q (q (q (w 0xb92118c29d012a 0x85c11886d90522 0xa142634217853a 0x1b4c370828f0463) (w 0x2fc365802f0026 0xa3c1724291842e 0xb1e10e84ce853b 0x1f7216dc2150521)) (q (w 0xa9426442df854a 0xa4616d829105cf 0x211216dc4c10d8d 0x1b4c37082db0316) (w 0x25400980bf005e 0x85c11b86cb09ca 0x1b744d080ae8317 0xa44367818b01b2))) (q (q (w 0x25400981070dc2 0x85c11486a709ca 0x56204ac2370d96 0x63448140af82fa) (w 0x47404a86df087a 0x1a9c20f81c70522 0x1b1a083c2170452 0x16a43ea8a5f1236)) (q (w 0x1a9c148811d0c0a 0x26f20c5c2170452 0x4dc21784d909b6 0x62c20f81c71206) (w 0xd420f81070db2 0x1b4c35381c70d9e 0x4c00782290dc2 0x1b2a09bc291042e))))) (q (q (q (q (w 0xaea09bc1370ffa 0x4c37080af0982 0x4dc36e87fd0d96 0xdcc017418b8da6) (w 0x4dc36e8217017e 0x149413541378316 0x107c512418b826e 0x34c1f886a7050e)) (q (w 0x176c217855f0316 0x48c4638a370db2 0xe4408986cf0602 0x1b7c14882170d0a) (w 0x4dc11286dd012a 0xe4434240d3846a 0x231c367418b82ca 0x169c2ef811d031b))) (q (q (w 0x85c11486a700ae 0x1b7406986cb0522 0x1b4c0c58137044a 0x85c05f80d3005e) (w 0xbe04a86df0522 0xa4404a85c30dbd 0x18642ef818c81a7 0xe4409b82250dba)) (q (w 0xa4408980950dbe 0x26c4069c0d3042e 0x4dc112829105a6 0x10bc5104095812a) (w 0x8bc364824307e6 0xa4436386cf083e 0x89436e802f04a6 0x1a1436582290d4e)))) (q (q (q (w 0x4dc04a852501a6 0x41c367402f842e 0x1494365802f0db2 0x4dc11286dd012a) (w 0x2561fe8a62805f 0xcfa069c1050595 0x1572082c311058a 0x78400141078722)) (q (w 0x4de37483168007 0x207c026418b887e 0x1f743ea86a8831b 0x129c081807a842f) (w 0xf5a03dc081004a 0x2342040c3d906e2 0x40e10181db1152 0x1a42101c28f0995))) (q (q (w 0x1a7434b822585ee 0x12ec0db86988453 0x94c4f786a484a7 0x1a8c10e822904a7) (w 0x13c2114c2df0422 0x37c4c4406d80da 0x240a06fc1b5028e 0xe242734147887a)) (q (w 0x9ae1588a7c836b 0x131a148c427004d 0x97416842b18532 0xac3cf420f841e) (w 0x1aa212ec4c30d32 0x71c05c42bb8cd6 0xb1603a86688173 0x13ac29086110cf9)))))) (q (q (q (q (w 0x19b400981170d02 0xb2e162867f0cbe 0xb6e36285210d81 0x8e434581230e3d) (w 0x1cc403b80750cd2 0x3141f942eb8466 0x28dc38f40c58466 0xe7434583f3085e)) (q (w 0x1cc4175872b018a 0x8cc03b80750cd2 0x19941208102818b 0x19e421e802b0126) (w 0xfda049c1170cfe 0x40e10c84cd066e 0x40c33e80930cbd 0x148414182391056))) (q (q (w 0x40e062822d0052 0x40c00a882b0cc1 0x443304103818a 0x1d84121892c8023) (w 0x86c43b42eb8dee 0x179c42a84a30cbe 0x10f420d85490c2a 0xcc414f42ed838e)) (q (w 0x19e410d80a110ee 0x77c107429f85da 0x86c0508af703e2 0xb2a107c29f0cfe) (w 0x1bea14fc37b06d2 0x1a84050883f0056 0xa7c107867d11de 0x83e01485210026)))) (q (q (w 0x1b6121859900d9 0xccc0d183f51581 0x1b4332883f10e6 0x83c415867f0cfa) (w 0xa4290823306f6 0x8e408180c5045a 0x83e1bd89ea8347 0x83c351816b1021)) (q (w 0x5ba0b5c11d06f6 0xce44a9420f9306 0x1a8401586fb107e 0x8e40d1816b11de) (w 0x148411680290206 0x62c0c50026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875130472236912331505668),(1,990909028023681172),(2,49183545469678380495379195807093956631),(4,128657491853459),(5,128657491853475),(6,131952268165232),(7,5704785945),(8,1148510274157289512),(9,1040449),(10,1148556447806980121),(11,17181630677),(13,212945636025510547506212257796),(14,9445881516147971907686),(15,138552961630248),(16,1067479020399337635),(17,1630311),(18,140203907735654),(19,15973531750),(20,1523770),(21,4612122903329330618397),(22,71946574880161485753076496610791489560),(23,1409068),(24,89070240276505),(27,9740205143287027277828),(28,1157553760383803494),(29,9408663733092046102681),(30,9297978736455878959163),(31,13288915046),(33,139092583505975),(34,1126028564334477490),(35,9445872508951535984766),(36,864777450117832748),(37,16980599013),(38,17181605972),(39,1751925545827958790),(40,1661881593176129561),(41,1080956273908129837),(42,37783101264017565820493849),(43,11806425167262682259481),(44,11140980838),(45,636373723047601755185506050150),(46,64684283614407446584533095),(47,1441214007528112169),(48,7896035226496384942232),(49,8412580083309285474341),(50,139103053766752),(51,2804112281281264459785),(52,140750441619552),(53,1148550410493542582),(54,567014321093945650627672989737),(55,3300651862799550348130901652447504217611141126),(56,13134644787616005070884),(57,12544240880419002884121),(58,12886155328),(59,12885819456),(60,14020660528482568470592),(61,9445881521099398545510),(63,139650392899624),(64,1585320401255923744),(65,31435797845041965414219784),(66,12282306708),(67,97020466443138347389263913),(70,111225344855151933546635312),(73,343042513174757556527894168027589714878488),(74,7464206539726112064183526400270375),(79,3300651863962746514136990435403236947538280452),(84,17047036030),(85,215421515808933400127878594564),(86,10920981453922304860198),(87,1153061708514369638),(89,2150123604822501335320604474130436),(90,9408663734191557648528),(91,9297983254902872915992),(92,34155733486834876093374496),(93,819742003801809042),(94,208915598811181),(96,24764194924),(97,1139541012483276900),(98,77682892884746132774035553),(100,34155881029262267035975700),(101,1148536115768516761),(102,14295572633),(103,7010586996361904955494),(105,1004422578033909857),(106,1144014920934735937),(107,13134644787066249257001),(108,140204713058406),(109,1414164371814473757),(110,1878063173798830121),(111,31132533372477877369774105),(112,120960709206164),(113,1148520721666203814),(115,7084252354571519131673),(116,9372026979261451804774),(118,17114734745),(119,636377955394775034314831175725),(120,1585320401322631191),(121,117110539100313),(122,1153061706769326263),(123,13134590743870720811049),(124,262470492258837264976979705860),(125,90673421233555328924459044),(126,17114734808),(127,84628386370172851560062996),(130,990910129816895584),(131,12987070831176628543513),(132,85837127659277656353087508),(133,9445818464107209990349),(134,77682855684975821459038253),(138,1062181872851422762905601449992),(140,4739062180264293245549874890880678384057319428),(141,140203907539157),(143,563012082606645289),(144,85837127659278206108901395),(145,37783101282034713645785113),(147,10920940892388331905032),(149,1860009738398629923),(152,9298149886439818182740),(154,13134568226422339739683),(155,2292179711696147517866733505642521),(158,3006801),(159,783718705347706983),(161,1393934065102628239501694128520255545387679750),(162,22065294500891888929939478),(163,911161652015335430038917554224),(164,999917328870719584),(165,37783101282031964330000416),(166,1144009421564157985),(167,108862993883238),(168,9298240007368016109740),(169,100616656707686),(170,100616522457190),(171,891812793053102182),(172,140203907399782),(173,120960709206212),(176,12953510036),(178,14295687325),(182,1765436344710070278),(183,11806353092076055748637),(184,140203504746598),(185,11342651539),(186,207996898847158477818741964804),(187,1711436584656273453),(188,29017319088586640263872516),(190,17181614279),(191,1253472),(192,567010694132073417445858476040),(194,1531292598487195673),(195,16778977427),(197,18777455061148785623970305639182532633),(198,116556554731584),(199,1148557007496085657),(201,139652205051969),(203,37783101282017119312257049),(204,17114833049),(205,1441205211434975261),(210,106115086336028),(211,8855392024066247000113),(213,14020088508101597437981),(214,14967054535),(215,14295916706),(216,940910601038988823215668469844),(217,14295646361),(218,1711436585126076501),(219,14430150840),(220,17181368489),(224,111225787599528249327460393),(226,14430150839),(228,17181450409),(229,141294761074752),(230,1153058957856121010),(231,636378257663254055251508265062),(233,131953610186864),(234,100616656568422),(235,9335083944373252522048),(236,9408870920118334955698),(238,2150158270166174178968100162125830),(241,140751918268512),(242,30408139107708811962711778637407059993),(244,1711493760871571485),(245,9445881521099398430822),(246,1148550408479907942),(250,89464311009550906924777497),(254,563003285909971012),(255,140203907530854),(257,140751784050784),(258,85770228826140),(260,77076917049170455245963416),(261,1414200105942376477),(263,567014320503649840268967338013),(264,16980123817),(267,17180311592),(273,117657945563160),(274,47152719159951254941769756),(275,14564253792),(276,8412584585258840498204),(277,1581114),(280,17114529888),(290,881503981245039526144649830436),(292,140751985451161),(293,14497095833),(294,14295769241),(295,92366560895079),(296,16174817433),(297,959372835851304988),(298,117660629917760),(299,1585389679212765216),(300,7896035226495378194534),(301,15385147564608570368041),(302,76170222544800058240884791),(303,828762947690086502),(304,1144046262116991078),(305,13221773458),(306,309516445619226141136750190600),(307,855784546461098086),(309,462838519895844878377684163627336862015513),(310,100066027954204),(312,990910679573217442),(314,131953811857520),(316,1080982122364477552),(319,2292179710789637620596498720129049),(320,107598567364772951415431209),(321,140199074471961),(322,17249067104),(324,977398230349709490),(325,17249050720),(327,14564368480),(328,130307900096614),(329,12544240884268099280916),(330,13134550210373489074181),(331,11953868503918762827780),(332,14564384864),(334,15369707616),(338,17248559200),(339,1753287),(340,141304224686176),(341,14563876960),(342,37783101313563760603562032),(343,1139532208202743836),(344,17181630560),(345,17248952416),(346,121510330343520),(347,1148550411902967904),(348,17181122656),(349,819747494782246921),(350,106389641527147772022104093),(351,139103053652064),(352,140202699579488),(353,140202699612256),(354,12885426200),(355,140751985451177),(356,479164099986066680690411536419840562765844),(357,636377349603573552351887982616),(358,1153061708312830135),(359,977398781111894113),(360,9298154428527721807969),(361,9482770506746634436705),(362,140751918342240),(364,12349284448),(365,1157517471667585064),(366,16980312160),(367,12953395296),(368,17181614176),(370,1876180),(371,12953518176),(372,117660629598263),(373,37886689558222642584736598286695473177),(378,117660630564928),(379,4612194980717128228937),(388,12396644407632368042000),(395,89464679944432381115793433),(397,16779010195),(405,1661887643107762244),(421,12282175636),(441,1974465),(443,2089153),(447,17181253785),(470,13134644792563807723593),(472,12282208409),(487,140202028310681),(497,3547417),(555,14362787943),(576,13503584176538450182190),(581,229256563884124),(582,1144046262788374702),(593,4612172460517820334109),(599,10331000880144083845145),(619,3449113),(625,131955757547623),(633,16980598910),(636,111225344864159682825420845),(669,1139531116543770772),(670,14499438098204019703812),(676,208915598811237),(678,3514709),(680,125908645748885),(685,3481969),(687,3449161),(690,3547437),(691,3547433),(698,3514649),(701,3416349),(702,3547421),(703,1085497817693896828),(704,3186987),(710,14361886775),(712,3219755),(713,3416365),(714,309516445619203623138613297164),(716,1876077),(717,3383611),(718,37783101282034713109012505),(724,3547457),(727,14362787912),(729,10872832072),(737,208915598680093),(741,3449173),(751,3514721),(754,1031443625975152818),(755,3449189),(759,3383655),(763,105563989098560),(768,89070643593240),(771,138549337931900),(773,116559105376340),(774,1053962173263904832),(776,14056927944257059758112),(777,1878060425221546020),(784,65289927305006456155340949),(796,208915598680149),(803,2072769),(805,16980517080),(807,111225344823623436009480237),(819,83566776385560),(838,105563652882476),(842,81922005672021),(870,131953811390528),(881,141300197212272),(897,14430150825),(900,17114833080),(901,1157541660923494484),(910,111225344855152482161369129),(913,141295700901984),(922,17181638849),(931,117659959230488),(932,99136086609449551411879961),(934,812148815586628399219605733401),(940,141300197212256),(950,141295700672576),(952,1153061709118423103),(955,116558769324076),(994,4612172460518827106333),(995,1769641),(997,3416405),(998,68725181227028),(1000,13134563722822712401961),(1002,2097335),(1004,1053968221517553861),(1005,12214657096),(1006,2097321),(1007,16778936503),(1009,14295687321),(1011,17114734761),(1012,3416445),(1014,21542969436),(1020,119307279974472),(1021,2097305),(1022,2097345),(1025,208915598581789),(1027,1026937825378115732),(1029,137453652058290),(1030,2097301),(1032,11806425149668885504025),(1034,12752183446),(1036,14429913241),(1037,990910679573004436),(1038,202868284817500),(1039,1157541660788949056),(1041,2892117),(1042,23690453084),(1044,14295695513),(1045,1745049),(1049,1148555909394112725),(1050,141295700803648),(1051,15772459181),(1052,125908645748947),(1054,64684320575458385446764690),(1055,1499284),(1057,140751918506168),(1058,17181638839),(1062,34155881083312061513179161),(1064,990912329042010260),(1065,3416421),(1067,34155881083312061513310249),(1072,208915598712877),(1073,141295566585920),(1074,11806208973589176516640),(1077,1153061709319864540),(1081,959355791273533464),(1082,17114734776),(1088,279804977834492407918379769892),(1089,111225861386506744732852297),(1091,37782326356633139330547744),(1097,16174817464),(1099,2398292919958219440136),(1101,4612172442925231693872),(1102,4612194960923368546349),(1107,89464347790447414392070149),(1112,84628386370159656615223316),(1117,102762421346442267177754644),(1123,12987016787981905764384),(1132,3449129),(1133,31434469602905265302405128),(1134,16980123832),(1136,139650191573095),(1138,3481897),(1143,1157557054086283376),(1144,14429790361),(1146,68725986992148),(1147,99135754568056224639950865),(1153,111225344855152483302449200),(1154,1080989263283986477),(1163,1441187619047579689),(1164,16778936483),(1166,5756068766866727477272),(1170,117660630114368),(1172,138550478782588),(1173,138552827412535),(1174,279803768023152512159233417241),(1178,864753257909059625),(1180,141304223744064),(1182,90673421170501635002310673),(1185,4612172460519766851664),(1186,100065759518744),(1188,49849214274198931265674694322282496021),(1193,1769655),(1195,2292179711696774761222180664901661),(1210,17181450423),(1213,111225344855148633400934441),(1218,1466422),(1219,100066833457192),(1227,16979066908),(1228,153933775577095),(1232,864785694038827049),(1236,89464348029139843910148101),(1242,131948911886364),(1243,1441187617638129681),(1245,37782916823603376439337033),(1249,37782658542144952042070041),(1250,13577880060690826919984),(1255,11806353092075116109849),(1258,1153061708514549982),(1261,1876037),(1265,25503244413),(1266,562996687229132825),(1267,68725181227033),(1271,17114341560),(1272,4612172460518826811417),(1280,563005485268770889),(1281,1499157),(1295,3023169),(1299,99136086636478846428848136),(1306,89464679944441726964629529),(1307,37783101313559911037378585),(1309,250085952602926880966257614870),(1311,125358687903844),(1314,137453383622834),(1317,1144042962843959422),(1319,105565331120192),(1321,37783101264007119117721625),(1322,130870389266233430349479961),(1323,107900798693555476030062617),(1324,628911625732486018982373203993),(1326,1876053),(1328,17181614233),(1330,279803768465896887926399565853),(1332,11946762388),(1333,11946631316),(1337,138552827887740),(1340,138552693194852),(1342,12544348973407935168532),(1344,1157525168248848438),(1346,14564253849),(1351,4612194980717128130608),(1352,37782916796572980434305056),(1354,14295818424),(1359,1053962173263577112),(1360,100617126486182),(1363,1153061708313092311),(1380,139652339302428),(1382,139652339761236),(1397,1769625),(1398,17181638809),(1399,15302287460),(1402,14227898452),(1403,12349284499),(1416,100059182366748),(1425,111225344864159682825560109),(1432,125351036813340),(1436,794813122560893141157247393800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc04488b10ed1 0xac30d86ff07c6 0x4c05486c509d6 0x2e608e80b88207) (w 0x106c336881d028d 0x88a0a3c1c7087a 0x51c33e80af002e 0x5ae26080ae828f)) (q (w 0x68e221881d0381 0xbc116806d0051 0xdec180841f0346 0x1b40b5867c80db) (w 0x1a0433f86650cda 0x51c33c406d8026 0x1a0433f837b00da 0x1f74330406d8026))) (q (q (w 0x12ec3df406d80da 0x62a0a3c21d13de 0x4ec20e81bf0602 0x62e007867882d7) (w 0x1a82062c0c5005d 0x225a14fc691083e 0x1332176c11d0162 0x4c39542ef950a)) (q (w 0x4c03b42f18f66 0xdcc3c842f38f7a 0x16843f481e885f3 0x19a408b81c704ee) (w 0x6ec3f6819a83d3 0xac33382fb8722 0x1a0429087d50cca 0x19a40f4867d0026)))) (q (q (q (w 0x4c3f3868083d3 0x19f441282bc85fb 0x19b40f4866105fa 0xba0f4c6690722) (w 0x10f415642fd88ba 0xc0e20e81c70602 0xc16180843d0f89 0xba11dc23b005d)) (q (w 0x8e40174307845a 0x2a7a185c65f0473 0x116c08542bf857e 0x19603282be8217) (w 0x88a15fc2a910d5 0x2a7c16181eb0562 0x134415f845f089e 0x88c03d42bf8552))) (q (q (w 0xafc032844f056e 0x19a2032c2a909a2 0x1943408013046e 0xc8c11e894880cb) (w 0x17b42f585650a9a 0x198409d82810192 0x19e4146843f0fba 0x191c33481c30516)) (q (w 0xc7c17280650cfa 0xb8433940658cda 0x19611d828b00ca 0x32634080130cd1) (w 0x13e2154c43f0e39 0x4b409f42b7837e 0x38c16682090352 0x146c29680c881c7))))) (q (q (q (q (w 0x8cc01740c98faa 0x22ec17287ae825b 0x1cbc152831f0eca 0x24633e8091001e) (w 0x2442e586150b85 0x3c431872f054a 0x20d426440918cfa 0x4fe1348275097a)) (q (w 0x1e744ba84bb0dc5 0xbe409f86fb04f2 0x1a8404887dc827f 0x24609f80bf046a) (w 0x4fe048837f0cf9 0x1f1c1b181cb0f39 0x4fc048867d04d2 0x19f440c84e28123))) (q (q (w 0xbcc13a872f0506 0x5cc006413f8122 0x4fc2668a85029e 0xbcc39782830cfa) (w 0x1a2006c2750122 0x12f43de4069854a 0x2444ba86fa8123 0x2412048c2f3054a)) (q (w 0xae433e413f85ca 0xa141bb872f001e 0x226a048c7910122 0x26d40148053027e) (w 0x3437d80e5045e 0x14c09f8a90829f 0xac014822d005e 0x2440a786a1022e)))) (q (q (q (w 0x4fe00686fb0f22 0x4fc3508a030f99 0xec43c887bb0e5e 0x1cbc007867d027e) (w 0x4fe1bb87bb0f22 0x53e3d78a010ec9 0x172c04489db14f9 0x5841c484eb0c2a)) (q (w 0x1ef417981d3029e 0x1e443dd8091027e 0x53e0e8802e827f 0xba0b0c189047d) (w 0x624236417388d2 0x7460c489a08397 0xba010c021005d 0x62403141d3906e))) (q (q (w 0x1e60c4807880c7 0x69a0a8c18902a1 0x53401741898312 0x4c36688dc805f) (w 0x5363dd84fd05e6 0x5343dd81990f79 0x1b344f7872e834f 0x1ef40d3867d001e)) (q (w 0x81c527414d829a 0x4c14784cd034f 0x8b641f8a4e8413 0xa9400982090e49) (w 0x15244f187b28413 0x1b1440885a10fd2 0x1a94054876d0d02 0x64c39242098412)))))) (q (q (q (q (q (w 0x8601083f28467 0x292c0c9837b10a1 0x10bc0b9821b09e2 0xfcc11384cd03a6) (w 0x1fa42a482f104c2 0x71c26088650b42 0x1efc05486c51502 0xbcc1458013005e)) (q (w 0x8fe41f82b3054a 0xa9411f822d0e65 0x1660a08058845b 0xacc152820905e5) (w 0x1cc4346868b13ce 0xa941458075058a 0xe544438a80847f 0x1240c986a501aa))) (q (q (w 0x71c017822d063e 0x4c3df80a90d8a 0xa94179823f0516 0x8e4104402f8566) (w 0x1efc01787950142 0xa2c116823f0026 0xbe15982a505e6 0xbc104c3070051)) (q (w 0xba2116c4c7005f 0x81c372822d0532 0xb840c9422d842a 0xbc10d822d047f) (w 0x132c1558192845b 0xbc26442758406 0x62c395402f845a 0xbc14284c88317)))) (q (q (q (w 0x8c6118802e845b 0x81c11882990e8d 0x1c9a118c22d0436 0xbc14284c30562) (w 0x3c11682070dca 0x132116c231025a 0xbc142822d05c2 0x1bec0cb86f6805f)) (q (w 0x226a0cbc6650d0e 0x26d434e81c7087a 0x8b611c8687040a 0xc4404482c90ecd) (w 0x1e7c09884d70bbe 0x15c26185a30b4e 0x1bf433f87bb023a 0x131c28d8521018a))) (q (q (w 0x29ca118c31f005e 0x8c6118835f0476 0xda411d80c51035 0xbc050821b14c2) (w 0x9e411886c284f3 0x9e411d867f0506 0x9e6062833e8463 0x90c261892d0f39)) (q (w 0x82401785af1622 0xc404d8343050e 0x9c41af82a702b2 0x8c42728015035e) (w 0x6bc535830a835f 0x28443940038006 0xbaa001c1af0006 0x1a8414381d90b3a))))) (q (q (q (q (w 0x130c34c811b02b6 0x197c00a83070052 0x77c11c86870366 0xbc11884e50006) (w 0x76401581968007 0x54072811b02b6 0x139412e411b89ca 0x7fc0cb415b81ca)) (q (w 0x65e272801501ca 0x74c3ec88331015 0x56c0cb41af87ee 0xac332411b8236) (w 0x6cc08dc1af0236 0xc118802f03be 0xbc08d800282b7 0x1802001c1b30462))) (q (q (w 0x9c41b4811b8062 0x56c00184b503c2 0x1d8405c87ae8007 0xe001820882b7) (w 0x8220a5c1c70295 0x56c0a586fb0056 0x5408e80af06f6 0xc0628a6100da)) (q (w 0x65e11884e5005e 0x139406280af1369 0x65c01780030462 0x298403680150b3a) (w 0x13940178003018a 0x560cb8b310462 0x541fb8337098d 0x8c42728003018a)))) (q (q (q (w 0x142c4214003805e 0x55412c81f7148a 0x6cc41f809b0236 0x9a00ac20703b6) (w 0x54001406d8a0e 0x13042e186fc8007 0x202a00ac5a10fd2 0x2408d415589b6)) (q (w 0xb4417183408013 0x115a0cbc0e106be 0x8e40cb8003107e 0x2034017823b02aa) (w 0x211419781f0832f 0x65c1888457040e 0x115c00141978006 0xd7c0118620835f))) (q (q (w 0xc0d7831101c2 0xbc11d8197018a 0x74e48e867e835f 0x2cc4341859d0d41) (w 0xa220ecc02f0722 0x71c0a241f7840e 0x23bc3618767022e 0x51600986a30cfe)) (q (w 0x7640ad814b09c5 0xb2a0adc02f023a 0x48c35e41d383a6 0x56c16d86b10d06) (w 0x174010814503a6 0x29c4a981f70686 0x9a425b850b03f2 0x65c06285210006))))))) (q (q (q (q (q (q (w 0x8ec0d78207005e 0x254a001c01302aa 0x6bc001883f065e 0x24a001c1af038a) (w 0x3433f865f03d2 0x148413480030506 0x8ec11c83070052 0xe0d98197005e)) (q (w 0x29841b4823b04f1 0x78408d802f0142 0xe00184b503be 0x40a010c02b005d) (w 0x1bfc06a86810722 0x8e401486a50042 0xc11d87bf060e 0x2492001c02f0026))) (q (q (w 0x1664395402186be 0x1a2c38f8123146e 0x8e43988077058a 0xbc001823b025a) (w 0x8e407387308007 0x24e392805d8476 0x1a92062c2c50006 0x8e401487bf0056)) (q (w 0x4c01783070476 0x8b410d81ec81cf 0xbc01584c10cbe 0x8e407381f3001e) (w 0x2992081c3070052 0x7b43b3813f038e 0x48e007867f0436 0x814091801502dd)))) (q (q (q (w 0x8e401482430206 0xc01783070476 0x5607381f307ca 0x7f2091ca010cd9) (w 0x5161c486b1051a 0x2bdc0f881df0b65 0x51443a800d05ee 0xbc00a80e70436)) (q (w 0xbdc0064145818a 0x1984336821910ea 0x3c017814502ab 0x56062801501ce) (w 0x86c57b892903e1 0x3c11d80150cfe 0x8ec37e4015818a 0x28043754145907e))) (q (q (w 0x540a2802f107e 0x1a5c182875a802b 0x1484385813f0472 0x5402687950a36) (w 0x3140098003005e 0x540018af4802b 0x56e00182e4828b 0x200c0b7c6110ec1)) (q (w 0x1a743d8838b022e 0x8e411d802f02b6 0x4fc43a80a8832f 0x4c001819705b6) (w 0x54264821b0476 0x65e10d80c5028a 0x6be33f81e90cbd 0x8ec11c81970316))))) (q (q (q (q (w 0x3140178145001e 0xe441074145802a 0x3c37887930d2e 0x62c3c64197835e) (w 0x6ce08b86108317 0x514081883f0ded 0x56c3d880030f1a 0x4b411d80c5002a)) (q (w 0xc11c80a4802b 0x1d9a052c0bf002a 0x172081c71f0a5a 0xa20a2c00f025a) (w 0xc1c11d8725032e 0x2fc001802f025a 0x4fc1c8814a82b7 0x146c29080110e16))) (q (q (w 0x1c9411980130506 0x1e340968113017e 0x2640a2869702b6 0x7cc00a8003005e) (w 0xc53c4099814a 0x231c41188ba814b 0xe2c08b80a50ece 0x274044802f0d46)) (q (w 0x1a5400a40a5802a 0x4fc0528145805e 0x39c28d80030a42 0x29604c812d058a) (w 0x6c20adc8c70eb5 0x56c2ec87e905ca 0x1e4c1c88117027e 0xbc04e80a50d2e)))) (q (q (q (w 0x146c0018521002a 0x26409682c501ce 0x124015865e814b 0x146c05286730cfe) (w 0xbc09682c501ce 0x82404c80150006 0x4c06a86fe8057 0xe44181875a8133)) (q (w 0xbc0a286970d6e 0x29600a809d0006 0xbc05288f50f19 0x29600180150112) (w 0x29206ac8f50c15 0x148409f800305ca 0xc09682c50132 0x2ca052c02b017e))) (q (q (w 0x3ac14a829308e6 0x15ec3e5885307fe 0x9cc2cf85a10bde 0x32c12081410542) (w 0x1e7c12f81f903f6 0x195c3a780bf016e 0x2ce20d81c7024a 0x9cc12084bf019d)) (q (w 0x2cc19285d10b52 0x71c08b838b0112 0x264290813f14f2 0x4b418382c50052) (w 0x1bf430386a30d86 0xc01780a50f26 0x261404b809d017e 0xb12052c02b002a)))))) (q (q (q (q (q (w 0x294296851b0132 0x181a052c0bf0056 0x2d40a7803b01aa 0xe240d986388077) (w 0x1bc437e86870dd6 0x2a4290813f0076 0x8ec09682c50026 0x27404b8985014a)) (q (w 0x224001802f017e 0x1992015c02b002a 0xee37286f1001e 0x19fc0d781550cf1) (w 0x24a04bc15d0ce6 0xbc11c80970506 0x2e43ad40938006 0x1adc3bb86970722))) (q (q (w 0xc017800f0f26 0x177c15e866c812f 0x197c1c486390c32 0x25c339867f0092) (w 0x148409f8093018a 0xc01785250a36 0xb12049c02b002a 0xc0498193025a)) (q (w 0x17411940978056 0x24c0c98097025a 0x540f780030056 0x19e2049c7fb0057) (w 0xbc33f81af0246 0x3c00a80490126 0x8ec001802b009a 0x5402e82c4802b)))) (q (q (q (w 0x1ff4001802b009a 0x2c00440038056 0x2e00686c08013 0x3f4113829900d5) (w 0x1d6a00ac875040e 0x1e4a015c66d001e 0xea017c67f001e 0x16a448b82430faa)) (q (w 0x62c22384e90c36 0xf1400440498022 0x7ac167844f08be 0x1dc290864b00f6) (w 0x134400a848f06e6 0x1761b9803b0982 0x17400b845701b1 0x17629087d50a42))) (q (q (w 0x148400b8457015d 0x81c07a80e280d7 0x148403581b9003a 0xc0b28160803b) (w 0x1ae00e805d06e6 0x4e42af88f70155 0x225c46d85a30266 0x4744e780df0546)) (q (w 0x1b9c37982bb082e 0x6ec26086eb0cca 0x1f9c00180af0022 0x54247837300ee) (w 0x1ac00b801d0052 0x42c004401d8a42 0x6b400189d50092 0xb3c55387e702b2))))) (q (q (q (q (w 0xbc2908029098e 0x1dc00a805d003a 0x96012848f06e6 0x7ac0ac81ad098d) (w 0x96290802509ba 0x5429082cf098d 0x26ec0c54049803a 0x1dc2035c42f05fa)) (q (w 0x2413784db078a 0x186c22d844d0b52 0x26ec27881bb0316 0x94015852100d6) (w 0x7401780150712 0x3c330804900ba 0x1f9c247837300ee 0xfcc0c54049885e))) (q (q (w 0x18542f380d700d7 0x198401280030092 0x7401787e7001e 0xdcc247807700ba) (w 0x13c4223806a804b 0xe240018049004a 0x5402e801d005e 0x1341b9848f00ee)) (q (w 0x560768521003a 0x1fec10d810d0005 0x123c12880770026 0x12bc37f401d802a) (w 0x6ec2d182ed09ae 0x2a43628035139e 0x1e843b4811d0026 0x13241598193036e)))) (q (q (q (w 0x5400e80130d02 0x224c03b40258006 0x1da012c48f004a 0x5411f4049842a) (w 0x123c02482b3003a 0x95c1aa4049804a 0x1e84188835f01c2 0x177c44b82ed014e)) (q (w 0x273c3b485a7006a 0x28c36281bb0dfe 0x940548003040e 0x4c340811d0326) (w 0xdcc03b8015003a 0xa02ec049091e 0x2c451d406b85f6 0xbc43b487a10276))) (q (q (w 0x1efc2948047002e 0x81c0dd86ff00d6 0x4740c980250006 0x1a94024801d0d02) (w 0xdcc03b801300ba 0x4c03f8015091e 0x54012837300ee 0x22c0ee4015891e)) (q (w 0x96223848a803b 0x104c2ad89c5004d 0x110c27882ad0c2e 0xe2400180478386) (w 0xa9c34b86a30602 0xb6441487090d22 0xa0c32f88f10442 0x1a8434580130d4a)))))))) (q (q (q (q (q (q (q (w 0xa1c1354049802a 0x12e413083f70542 0x157c2e585df118e 0x185430c865f0602) (w 0x2b2427588f10d22 0x1a9400a86a10712 0x176024821d13de 0x132401c829107e5)) (q (w 0x12410e82528073 0x1ac02e869680d7 0xa9414e82c680bb 0x17410886a280d7) (w 0x1a82024c04900d6 0x17602480150452 0x197c035c2850571 0x1a2c00986a50506))) (q (q (w 0x894351407b80ba 0x1ec06687090d2e 0x4c35282830cbe 0x54350805d0d16) (w 0x1a92024c0490d3a 0x197c34582830026 0x1260248221043a 0x4c02ec2150d15)) (q (w 0x157c3a6407b8d4a 0x273c34b85a3039e 0xa14345800f0006 0x1a0c00a86a10a4a) (w 0x9b403d865f0092 0x20cc09781cc80ff 0x55c0b8803f07ee 0x3c02e409382fa)))) (q (q (q (w 0x1fc04982e480bb 0x1ee136807b0092 0xd1202ec05d0cbd 0x1a8a03fc2af03de) (w 0xa1c147807f04b6 0x214c2fe83ef0c9e 0x1a2c18b858511b2 0x8540df843f0276)) (q (w 0x17434b86910006 0x1ec34e841b0cbe 0x12434180150d42 0x133a02ec21b040e) (w 0x132203dc2ab054a 0x47c350407f80ba 0xc0248683002a 0xe2418080468127))) (q (q (w 0x1a2c34b86910046 0x5435085251056 0x12e435240978006 0x240c3484097812e) (w 0x1a2c4e785a50ab6 0x197c25c86a50a4a 0xc22181bf012e 0x1a840248683082a)) (q (w 0x4c3454097802a 0xa1415280a58d4a 0x98203fc07f012e 0x25e00a8285044e) (w 0x29e00a8a9504c1 0x156c348829f1205 0x1a5c055c1b50c2e 0x12434181bf014e))))) (q (q (q (q (w 0x5435080030886 0x17426684c9012e 0x29e049869d00fe 0x12434181bf0155) (w 0x25c00a86a10886 0x1a7403f84c9099a 0x25e001805d0126 0x2a540e7806d0fbd)) (q (w 0x29c04b86971072 0x1a7403f84cd0992 0x12602e80490126 0x1a8c296851b0149) (w 0x12602e84c90092 0x28404d803110e5 0x17615282d48063 0x185c2ad897b0ed1))) (q (q (w 0x1ef40df84430356 0xc05486c5002a 0x1b446e87be80db 0x8d4024406d842a) (w 0x1a6034806d00ff 0x1ff42968a590f7d 0x1fc00a87bd0006 0xe04084818280db)) (q (w 0x3e42c0804f0116 0x4a421185ad02ea 0x64449e82970342 0x9141f780ad056e) (w 0x106c21f864f1352 0x164c2bd800f0276 0x168c46c85a110a6 0x6fc0cd85a50ab6)))) (q (q (q (w 0xe3c21a801c8117 0x240c4588a350102 0x1da420f83010172 0x135c46c855b0bbe) (w 0x66c2d185a50b4e 0xc0df87530cb6 0x2a436280150f7a 0x760368733023a)) (q (w 0x110c4e78a1f1205 0x1da420f823d0f7e 0x1b1400a87bd037e 0x7402480030152) (w 0xb7200ec06d0e66 0xb5c2ca406d851e 0x229c0e0806f02f2 0x17c13b8811146a))) (q (q (w 0x16842c285fb136e 0x64c03687bf04b6 0x2fc0df865b001e 0x106c001813b003a) (w 0x543de80a90d8a 0x1da452b828080bf 0x1db410a82030f2a 0x6fc09d805f0e66)) (q (w 0x2a436280150f7a 0x1ff202fc01d0006 0x982036c7330eda 0x414153883f11c2) (w 0x1be00a80a3056a 0x156c0b380590929 0x110c2d185a511b2 0x6fc26387231022)))))) (q (q (q (q (q (w 0x16601a841f051e 0x23841038b391021 0x1da420f803500b2 0x1b1400a87bd037e) (w 0x1bc02480030152 0x1ecc036819300da 0x7605f801d00be 0x86c00a84c101d1)) (q (w 0x1a0403480750132 0x22043ca4059803a 0x1da4077827514c2 0x1d410d80150f7a) (w 0x4ec00e868100d2 0x1b1400180590f66 0x110c4bd401d8152 0xad40244059837e))) (q (q (w 0x5412582d280bf 0x922034caed09ca 0x4c03a8069054a 0xd8c5664069803a) (w 0x632034c06906d2 0x20ac034801d0026 0x74009807480d3 0x4c125807480db)) (q (w 0x12e4074406f803a 0x1b400e8015043e 0x1bc00e8363147e 0xe24221894280db) (w 0x1e643d883010772 0x215c00f406f8ec2 0xc3cf83630ece 0x1fe4575401f8976)))) (q (q (q (w 0x1ec00f84bb05ee 0x4c05f821b058a 0x7e0368069003a 0x4c05f82370589) (w 0x53200fc01d003e 0xc7c09f806d89ca 0x7e00a801f00d2 0x3c00e81990cc1)) (q (w 0x1a611b86ad0026 0x1984023821b05dd 0xc041c48003001e 0x7a023c0150016) (w 0x1244f8866113de 0x11c3568215046a 0xc00584430602 0x1ac400a80690d86))) (q (q (w 0x740358660808f 0x1982035c013001e 0x18542e5818505b2 0x8d4024839509de) (w 0x11c03586ad042a 0x2c03486c30886 0x98a023c0150006 0x28dc33040699232)) (q (w 0x1d6152820280d7 0xf3c292806b0405 0x1ae00a800b003a 0xa3c1528845130d) (w 0x13f400f8661146e 0x85402386b700d6 0x1b0c22182350092 0xc00a800b046e))))) (q (q (q (q (w 0x86c008406b8d62 0x1ac3568013003a 0x4c008801c80f7 0x20a403580118d5a) (w 0x11e03d80470d6e 0x72008c2150021 0x1c2400e406b93de 0x206051804880f7)) (q (w 0x1cba049c0590e5d 0x1cc204bc1bb03a2 0x1c7a049c71f0126 0x54c41e40998056) (w 0x28e01787308137 0x296061857f0f75 0x57420b824f0ec9 0x2a649a872e814f))) (q (q (w 0x2ae33c841b0cf9 0x66a057c2390091 0x9ba059c1bb010e 0x2d60dd825b0b42) (w 0x4d4095815f0321 0x27ba05bc13b02f6 0x72061c01d0426 0x8f402440c58582)) (q (w 0x106430985fa8197 0x1d6a066c43f0c9e 0x1343858285151e 0xc00a87910312) (w 0x4c00e82690f1a 0x8bc02440cf85ca 0x35e00a874a81ab 0x46206cc0150cf9)))) (q (q (q (w 0x15c20d8a351352 0x15e4db88e5038e 0x194a06fc33507f1 0x91c06d40e1802a) (w 0x38e00a876481b7 0x32073c0cf0e49 0xbe4073400d802a 0x3ae067881e81d3)) (q (w 0x7a076c1db04cd 0x864008401f831e 0x2961f280a48023 0x21a077c41b0551) (w 0x105c0024087837e 0x3d626c801c800b 0x7207cc4db0039 0x146c00e40fd8a4a))) (q (q (w 0x42e142801c8213 0x72086c5130039 0x144400e41198a2a 0x48e27e848c803b) (w 0x582024c09d0091 0x1db40f1409d81ca 0x4963ea86e481cb 0x1cc2095c0c50291)) (q (w 0xa3442689e50516 0x1cac38f82c500ee 0x179c1d6871e826b 0x265c39880790c2a) (w 0x1cac0018077026a 0x10fc13f82c480f3 0x1ab400a809700c6 0x1cac00180790fba))))))) (q (q (q (q (q (q (w 0x1e652e871f00ee 0x1f7209ac28b0405 0x24640ab41459272 0xd7c15384c11072) (w 0x13cc03c80e703ae 0x34a0a4c1f3028a 0x22400e810d0a76 0x2c424b80c708e2)) (q (w 0xd7c14787270602 0x13cc49c807901ce 0x17f42c58575006a 0x214c1f7828711b2) (w 0x25c16283170b0a 0x1dc20d843f002a 0xc0a280630d5a 0x24e426381490e56))) (q (q (w 0x7649c81250e3e 0x39c03b816b0269 0x69c162800300f2 0x1cac3ee86ad003a) (w 0x5ac35640638e3e 0x1e4073835f0f8e 0x1c7c03b872b0006 0x18e16280630516)) (q (w 0x76c0a9805b0135 0x18c492405b802a 0x840eb4063803a 0x7403c80e700c6) (w 0x39c1af8254803b 0x83402d402180f2 0xda417a84c3042e 0x39c1af8727054e)))) (q (q (q (w 0x18e010815d00f2 0xfc41a1842702a1 0x18341f88173002a 0x10ac09180f90fb2) (w 0xc540ab81e7096e 0x6a400e8015000e 0xd7c1538027007e 0x1e010807901ce)) (q (w 0x12dc25d80f90c19 0xfcc41c829b084e 0x9c393812f07ee 0xd7c1538021007e) (w 0x1a010c07901ce 0x18c01085f70aa2 0x1812003c07901ce 0x24c04b813b14aa))) (q (q (w 0x1c7c03b80150006 0x39c14783690cd2 0x74003872b00f2 0x1c03186ac800f) (w 0x1db2010c953000f 0x1b9400384c7097a 0xd413240218042 0x7439882c50e3e)) (q (w 0x18e0018015012e 0x1c7c01a83010301 0x1cc403b8443058a 0xc00a8097003a) (w 0x2a401080630e56 0x1c3e3401d802a 0x452003c01d0d5a 0x33a00ec033037a))))) (q (q (q (q (w 0xf438c4021801e 0x7840ef811a8067 0x31408c403d817e 0x124040818a80c7) (w 0x2bbc1348a6b00f3 0x1e400881f08127 0x574134809315de 0x156c02c87608023)) (q (w 0x19e44e785a500b3 0xc00886bd0126 0x1bda008c0150f5e 0x21143cc80978986) (w 0x17c147810b020a 0x24c0c580790022 0xa2008c01304d2 0x32c3d8405f81aa))) (q (q (w 0x3444a940118022 0x9cc1208815107e 0x70c00882d9022e 0x81c00180150f5e) (w 0xe2c463876080f3 0x6ac3d8801f019e 0x16842d387e90bbe 0xc16c8079022e)) (q (w 0x81c00a87af0022 0x1ec408487d480f3 0x543d780130356 0x80a049c0110006) (w 0x16843f480930216 0x19e40c5811104ee 0x4c008826900f2 0xc00a87af0386)))) (q (q (q (w 0x28dc3b04079840e 0xe440b781aa8127 0x45c00a87af0f62 0x1d840218a648137) (w 0xb6404d801f019e 0x1ebc0e180110436 0x1e437b8003002a 0x10e03c8096803f)) (q (w 0x42408581ab0f61 0x1e6203cc0150f5e 0x1fa403c8043002e 0x62c08882770b42) (w 0x44134801f0cf2 0x543d781c30026 0x191c39540118006 0xc0409b40178022))) (q (q (w 0x10e04987ae803f 0x61433c4079802a 0x44395821505b2 0x30a049c0170f62) (w 0x1e433c88f100de 0x13bc30a85cb0126 0x24143d7878d072a 0x1cac03f80150006)) (q (w 0x1be00b87b10022 0x1d400a89050085 0x1fc037824d0cf2 0x1ec4008872b042a) (w 0x185a021c003002e 0x10c35e81ab00b2 0x1ec400a87af0006 0x44395807f002e)))))) (q (q (q (q (q (w 0x44395821505ce 0x16a401682768023 0x5c2f68070802f 0x19fa00bc13b0376) (w 0x2ac00b402d80ca 0x10e008800f002f 0x80a00bc0170021 0x15c37d810b040e)) (q (w 0x226c30d86170b52 0x111c0dd813b09d2 0x39c00b801100be 0x5fc00380af0086) (w 0x42c1704017802a 0x32c00b802f0087 0x5e023817f000e 0x674184813d0901))) (q (q (w 0x9143e8828101ee 0x15942f3893d0322 0x2c8c0bb861b0c2a 0xe5401281a30bf6) (w 0x10fc20d81bb0276 0x364007802d0006 0x3c0bf8011002e 0x42c170800701ce)) (q (w 0x3e407a8008802f 0x5e00b80468013 0x5e00b810b0fb9 0x80a012c27f0b19) (w 0x1d643fe402f842a 0x19c0ca4017802e 0x2b40b48565033e 0x161430d810f05fe)))) (q (q (q (w 0x5dc0a584a30346 0x106c1c4825b016a 0x71c001813b087e 0xc09f88570ece) (w 0x5c0738015008e 0x1bea02bc0070022 0x128c06a4059802a 0x1baa02fc1bb088e)) (q (w 0x226c00a86fb019a 0x4ec223805f0052 0x5c00880030376 0x1f8c02b405f800e) (w 0x334336405f80be 0x17c00180d90276 0x17e00380170022 0xcc48b80870ecd))) (q (q (w 0x1d9a019c0150f76 0x1eec01980d50166 0x44001834b002a 0x15c00380a1002e) (w 0xce023805f0cfe 0x5c00889c3015d 0x128a02bc033000e 0x15c00181bb088e)) (q (w 0x15e00b8011000e 0x10fc0dd801f0ecd 0x5409d87bb0836 0x1cc400b8011015e) (w 0x1eea00fc0570066 0xc045805f802a 0x1cc432b874f003e 0xcc00b801100ae))))) (q (q (q (q (w 0xce11d801f808e 0x60a02bc0cb003d 0x154c2c8804f01b6 0x10409480370aaa) (w 0x2b424a819d0846 0x156c49e8191032a 0x642cd859311b2 0x167c2d085a30b4a)) (q (w 0x6ec13b80b311b6 0x10fc20d81170276 0xcc02b80170022 0x540a64033800e) (w 0x7c01984e501ce 0xcc08480d914c2 0x9f41f74033803e 0x168400c88530116))) (q (q (w 0x10fc065819b0106 0x106c0e380030276 0x5c08e801f0022 0x1e7200cc033000e) (w 0x38c51d80b1148a 0x47401e80150022 0x8ec09d81bb002e 0x38a01bc01109e6)) (q (w 0x5401b86fb03ca 0x4ec0dd8017023a 0x39c00c80110476 0xcc00f8007001e) (w 0xbdc2d94019808e 0x193a00fc21b15ee 0x1d9c20c828d0656 0x10fc0f881df003e)))) (q (q (q (w 0x5c024821b0022 0x7e07380070006 0x19fc015c2f70055 0x5c073800f003e) (w 0x201a007c0070022 0x7e007821b0102 0x354014889d1255 0xc00c800f0e06)) (q (w 0x214375400f800e 0x39c01580a28053 0x156c32780288057 0xa621f84e90c2e) (w 0xa433f803d03e1 0x86400f802b0102 0x6400b8011001e 0x6400680070006))) (q (q (w 0x10644ab400f8196 0x6410c807a803f 0x39c079809c8053 0x7c25187668057) (w 0x7e01581c3087e 0x19fc3b380510c9d 0x70c00f84a30386 0x44014800d087e)) (q (w 0x3c00180170032 0x3f43fe800d800e 0x8dc02f400d801a 0x4c03f8076801f) (w 0x12f40064017801a 0x4fc03680e88033 0x4c03b8015049a 0x12e4006401f801a))))))))) (q (q (q (q (q (q (w 0x4c00780768053 0x3ec0b6400f801a 0x4840a1808f0a7a 0xe4408980b70416) (w 0x179c2be860f0b36 0x111c09d893d0c2a 0x34430861b0aca 0x5c007822b0022)) (q (w 0x7c06c80150016 0x4c03b80d701c2 0xa94017400b801a 0x2440068013000e) (w 0x132005c0150016 0x4c4cb400f81d6 0x40c3ee4017801a 0x7e023800d0026))) (q (q (w 0xd8c33f884d00fd 0x133429681470f3e 0x1c10a80110fba 0x3400580470026) (w 0x1bf200fc00f003e 0x14b41af8a9500b6 0x12f401487dd099a 0x1c10a801f049a)) (q (w 0xb7c023800d0026 0x11c0068013000e 0x5e0398016803f 0x7540a98351007d) (w 0x12ec3ae84b9099a 0x1c10a80190dd6 0xae00680470026 0x3b40a9827b1541)))) (q (q (q (w 0x13400c86f10052 0x2c008802b05ee 0x11c0068013000e 0x6dc3ae4029803e) (w 0x692015c00d0976 0x2a5402d8665020e 0x220c3ee84cd06be 0x177c00c802b0602)) (q (w 0x2f430b86190ab6 0x85421f8029049a 0x440238013000e 0xb7c005800d003e) (w 0x340098007008e 0x1c32387668033 0x17ea00fc00d0026 0x7c18080ef01ba))) (q (q (w 0xa600580110032 0xb41478025001d 0x10fc02e817f0e6a 0x640df80110276) (w 0x1c01482a50016 0xb2012c00d0026 0x17ac2a6817f002e 0x2c008801f0502)) (q (w 0x6439a828f001e 0x340098007054a 0x76c03040178052 0x58c0a080170dfa) (w 0xd414085ed0ace 0xb4147800f003e 0x85402e817f0e6a 0x1c01482a5004a))))) (q (q (q (q (w 0x6fc09d800d0026 0x2c00880190836 0x640058011023e 0x3e00980068017) (w 0x34007800b0259 0x1bc412686648017 0x603e8000801b 0x1a2008c3f30015)) (q (w 0x2a009c3130636 0x119400540178536 0x7e1fb800a8033 0x2a012c4530015) (w 0xb9400540298fb2 0xb6025800a8057 0x2a017c0390015 0x29400540338bca))) (q (q (w 0x2e06f800a806f 0xbe10a8a95005d 0xa9c188818700d1 0x72c2138009004e) (w 0x5400f8011002e 0xbc0018007001e 0x4c01440099056 0xb4008801f004a)) (q (w 0x640128044801f 0x2600780088023 0xaa007c02d0021 0x4626080098012) (w 0x115a009c4b90011 0x8dc37e8a5301ca 0x1bac3328003042a 0x9a400881a500b2)))) (q (q (q (w 0x1bf200bc0090026 0xe2c20983010346 0x8dc07e81c9008e 0x69402c86eb001a) (w 0xc05f80130022 0x5c0bf8009002e 0x4c100806a801b 0x1e003800d801a)) (q (w 0x3c404f807d0035 0x177c00e88b1000a 0x4cc09c84d711b2 0x225c46d85a30b4e) (w 0x6ec08e8391139e 0x2401a80070006 0x7d404a8748800b 0x225c09380008023))) (q (q (w 0x35c071803501fe 0x229c08e84d71332 0x1c4e785a311b2 0x16843f480bd0006) (w 0xc029831f139e 0xf45348047014e 0x2400a8081000e 0x157c51381308003)) (q (w 0x9dc05c85a306f6 0x241808035023a 0x14c000805f0ece 0x2040658a69008e) (w 0x1c01e831f0006 0xcc2664001802a 0x1407140178432 0xe4402a80d7014e)))))) (q (q (q (q (w 0x11c00080150006 0x24003803d002e 0x130441f86fa800b 0x1f6a00cc009002a) (w 0x156c0088009107e 0x168c2d288d90abe 0x14c00080191022 0x5c02380150006)) (q (w 0x460048007007a 0x246440580370015 0x5600a87bb005a 0x2464405800f0015) (w 0x135c07f8767005a 0xc400a88110b46 0x11c00280110112 0x1c01e8001002e))) (q (q (w 0x110c06089028003 0x104c00380030386 0x2400080d90cda 0x240648944800b) (w 0x2c002867e8017 0x23404c40018002 0x110c0da86170ab6 0x8406c81c301ce)) (q (w 0x2400380030002 0x130401d4003801a 0x1c00080210192 0x28a002c00d0012) (w 0x3400080050006 0x400980428003 0x2ec08080628007 0xd6442284b10632)))) (q (w 0x8c14c80c50256 0x2400080130216 0x1c00180210446 0x15882b0012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1421 90),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3830⟩,⟨(R (R Z410 u25 25) u41 41),(R u101 (R u65 Z1692 65) 101),Z2832,Z3959⟩,⟨(R u71 Z748 71),Z2028,(R u59 Z3230 59),Z4050⟩,⟨Z1038,Z2333,Z3477,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u124 Z1440 124),Z2700,Z3884⟩,⟨(R u90 Z482 90),Z1765,Z2888,Z3976⟩,⟨Z780,Z2135,(R u124 Z3295 124),Z4068⟩,⟨(R u7 Z1148 7),Z2367,Z3615,Z4146⟩⟩,⟨⟨Z264,Z1553,Z2767,Z3921⟩,⟨Z547,(R u101 Z1889 101),(R u59 (R u57 Z3014 57) 59),Z3995⟩,⟨Z917,(R Z2167 u122 122),Z3323,Z4089⟩,⟨Z1196,Z2411,Z3665,Z1196⟩⟩,⟨⟨(R u71 Z332 71),Z1597,Z2794,Z3940⟩,⟨(R Z623 u5 5),(R u101 Z1934 101),(R u121 Z3150 121),Z4016⟩,⟨(R Z992 u28 28),(R u124 Z2255 124),Z3386,(R Z4108 u100 100)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2486,Z3763,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z1427 124),(R (R Z2645 u116 116) u123 123),Z3861⟩,⟨Z440,Z1723,Z2843,Z3964⟩,⟨Z759,Z2033,Z3240,Z4054⟩,⟨Z1076,Z2341,Z3512,Z4132⟩⟩,⟨⟨Z141,Z1499,(R u101 Z2734 101),Z3899⟩,⟨Z496,(R Z1814 u100 100),(R Z2908 u116 116),Z3982⟩,⟨(R u1 Z823 1),(R (R Z2143 u44 44) u58 58),(R u124 Z3301 124),Z4072⟩,⟨(R u71 Z1174 71),Z2372,Z3619,Z4151⟩⟩,⟨⟨(R u7 Z306 7),Z1557,Z2772,Z3925⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1896 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4001⟩,⟨Z926,Z2197,Z3333,Z4094⟩,⟨Z1201,Z2430,Z3708,Z1201⟩⟩,⟨⟨(R u7 Z339 7),Z1606,Z2798,Z3945⟩,⟨Z670,Z1958,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4037⟩,⟨(R Z996 u28 28),(R u124 Z2265 124),Z3417,(R Z4113 u100 100)⟩,⟨(R u121 Z1279 121),(R (R Z2562 u49 49) u58 58),Z3780,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u90 Z1431 90),Z2651,Z3874⟩,⟨Z453,Z1728,Z2866,(R Z3968 u100 100)⟩,⟨Z770,(R u121 Z2093 121),(R Z3258 u123 123),Z4058⟩,⟨(R Z1098 u30 30),Z2345,Z3519,Z4136⟩⟩,⟨⟨Z159,(R u94 (R u90 Z1533 90) 94),Z2754,Z3906⟩,⟨Z503,(R Z1840 u44 44),(R u121 Z2940 121),(R Z3987 u100 100)⟩,⟨(R (R Z859 u82 82) u113 113),Z2148,(R u124 Z3307 124),Z4077⟩,⟨Z1184,Z2380,Z3635,Z4156⟩⟩,⟨⟨(R u71 Z319 71),Z1562,Z2783,Z3930⟩,⟨Z576,Z1905,(R u121 Z3132 121),Z4007⟩,⟨Z948,Z2205,Z3339,Z4100⟩,⟨Z1220,(R (R Z2456 u44 44) u64 64),Z3715,Z1220⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2806,Z3950⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4041⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z2278 37),Z3434,Z4117⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3801,(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u124 (R u90 Z1435 90) 124),Z2659,Z3878⟩,⟨(R u90 Z472 90),Z1735,(R Z2883 u64 64),Z3972⟩,⟨Z775,(R u121 Z2106 121),(R Z3263 u123 123),Z4063⟩,⟨(R u94 Z1117 94),Z2358,Z3545,Z4141⟩⟩,⟨⟨Z164,(R u94 (R u90 Z1543 90) 94),Z2760,Z3914⟩,⟨Z535,(R u37 Z1873 37),(R u59 (R u57 Z3010 57) 59),Z3991⟩,⟨Z876,Z2156,Z3317,Z4085⟩,⟨Z1191,Z2388,Z3654,Z4161⟩⟩,⟨⟨(R u71 Z327 71),Z1580,Z2790,Z3936⟩,⟨Z596,(R u37 Z1910 37),(R u121 Z3142 121),Z4011⟩,⟨Z966,(R Z2221 u123 123),Z3373,(R Z4104 u100 100)⟩,⟨Z1232,(R (R Z2461 u44 44) u64 64),Z3759,Z1232⟩⟩,⟨⟨(R u71 Z369 71),Z1637,Z2811,Z3954⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z2000 71) 101),(R u94 Z3204 94),Z4045⟩,⟨Z1027,(R u101 Z2310 101),Z3443,Z4121⟩,⟨(R Z1390 u123 123),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3825,(R Z1390 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1422 90),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3831⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1698 65) 101),Z2834,Z3960⟩,⟨(R u71 Z749 71),Z2029,Z3231,Z4051⟩,⟨(R Z1049 u5 5),Z2335,Z3501,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1447,(R u37 Z2716 37),Z3896⟩,⟨(R u90 Z485 90),Z1773,Z2900,Z3978⟩,⟨Z805,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u124 Z3296 124),Z4069⟩,⟨(R u71 Z1163 71),Z2368,Z3616,Z4147⟩⟩,⟨⟨Z267,Z1554,Z2768,Z3922⟩,⟨Z557,(R u101 Z1890 101),(R u59 (R u57 Z3015 57) 59),Z3997⟩,⟨Z919,(R Z2168 u122 122),Z3327,Z4090⟩,⟨Z1197,Z2414,Z3670,Z1197⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1598,Z2795,Z3941⟩,⟨(R Z625 u5 5),(R u101 Z1936 101),Z3155,Z4034⟩,⟨Z993,(R u124 Z2259 124),Z3390,(R Z4109 u100 100)⟩,⟨(R u121 Z1274 121),Z2487,Z3764,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨Z441,Z1724,Z2855,Z3965⟩,⟨Z764,Z2035,Z3241,Z4055⟩,⟨Z1089,Z2342,Z3514,Z4133⟩⟩,⟨⟨Z155,(R u94 (R u90 Z1527 90) 94),(R u101 Z2740 101),Z3900⟩,⟨Z497,Z1831,Z2909,Z3983⟩,⟨(R (R Z833 u25 25) u49 49),Z2144,(R u124 Z3302 124),Z4073⟩,⟨(R u71 Z1175 71),Z2374,Z3620,Z4152⟩⟩,⟨⟨(R u7 Z315 7),Z1558,Z2773,Z3926⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1898 101),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4002⟩,⟨Z943,Z2200,Z3335,Z4095⟩,⟨Z1202,Z2432,Z3710,Z1202⟩⟩,⟨⟨(R u7 Z340 7),Z1614,Z2799,Z3947⟩,⟨(R Z675 u30 30),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z4038 u100 100)⟩,⟨Z1001,(R u124 Z2268 124),Z3424,Z4114⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z2563 u49 49) u58 58),Z3782,(R u94 (R u90 Z1315 90) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u90 Z1432 90),Z2653,Z3875⟩,⟨Z455,Z1729,(R Z2880 u64 64),Z3969⟩,⟨Z771,(R u121 Z2096 121),(R Z3259 u123 123),Z4059⟩,⟨(R Z1100 u30 30),Z2346,Z3528,Z4138⟩⟩,⟨⟨Z160,(R u94 (R u90 Z1537 90) 94),Z2755,Z3907⟩,⟨Z519,(R Z1842 u44 44),(R u121 Z2941 121),Z3988⟩,⟨Z865,Z2150,(R u124 Z3308 124),Z4078⟩,⟨Z1186,Z2382,Z3645,Z4157⟩⟩,⟨⟨(R u71 Z320 71),Z1563,Z2784,Z3931⟩,⟨Z581,(R u37 Z1906 37),(R u121 Z3136 121),Z4008⟩,⟨Z952,(R Z2217 u123 123),Z3351,Z4101⟩,⟨Z1221,(R (R Z2458 u44 44) u64 64),Z3752,Z1221⟩⟩,⟨⟨Z360,(R (R Z1630 u30 30) u64 64),Z2807,Z3951⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1988 71) 101),(R u94 Z3188 94),Z4042⟩,⟨(R Z1021 u116 116),(R u37 Z2285 37),Z3436,Z4118⟩,⟨Z1341,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3818,Z1341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u124 (R u90 Z1436 90) 124),Z2660,Z3879⟩,⟨(R u90 Z476 90),Z1755,(R Z2884 u64 64),Z3973⟩,⟨Z776,(R u121 Z2109 121),(R u124 Z3291 124),Z4064⟩,⟨(R u7 Z1137 7),Z2361,Z3589,Z4142⟩⟩,⟨⟨Z184,(R u94 (R u90 Z1544 90) 94),Z2762,(R Z3916 u100 100)⟩,⟨Z540,(R u37 Z1879 37),(R u59 (R u57 Z3011 57) 59),Z3992⟩,⟨Z877,Z2158,Z3318,Z4086⟩,⟨Z1193,Z2389,Z3656,Z4163⟩⟩,⟨⟨(R u71 Z328 71),Z1592,Z2791,Z3937⟩,⟨Z602,(R u37 Z1912 37),(R u121 Z3143 121),Z4012⟩,⟨Z969,(R Z2222 u123 123),Z3382,(R Z4105 u100 100)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2482,Z3760,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z1641,Z2813,Z3955⟩,⟨(R u71 Z736 71),Z2011,(R Z3205 u122 122),Z4046⟩,⟨Z1028,Z2329,Z3452,Z4123⟩,⟨(R Z1391 u123 123),Z2594,Z3827,(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u90 Z1423 90),(R (R Z2643 u113 113) u116 116),Z3832⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1703 65) 101),Z2837,Z3961⟩,⟨(R u71 Z751 71),Z2030,(R (R Z3235 u61 61) u64 64),Z4052⟩,⟨(R Z1072 u69 69),Z2339,Z3509,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2722 u49 49) u61 61),Z3897⟩,⟨(R Z488 u66 66),Z1791,(R Z2906 u116 116),Z3979⟩,⟨Z811,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u124 Z3297 124),Z4070⟩,⟨(R u71 Z1167 71),Z2369,Z3617,Z4148⟩⟩,⟨⟨(R Z269 u5 5),Z1555,Z2770,Z3923⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1892 101),(R u124 Z3097 124),Z3998⟩,⟨Z922,(R Z2169 u122 122),Z3328,Z4091⟩,⟨Z1199,Z2420,Z3689,Z1199⟩⟩,⟨⟨Z334,Z1600,Z2796,Z3943⟩,⟨Z652,(R u101 Z1937 101),Z3158,Z4035⟩,⟨(R Z994 u28 28),(R u124 Z2261 124),Z3397,(R Z4110 u100 100)⟩,⟨(R u121 Z1276 121),Z2541,Z3776,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u124 Z1429 124),Z2648,Z3868⟩,⟨Z444,Z1726,Z2856,Z3966⟩,⟨Z765,Z2051,Z3246,Z4056⟩,⟨Z1092,Z2343,Z3515,Z4134⟩⟩,⟨⟨Z156,(R u94 (R u90 Z1531 90) 94),(R u101 Z2742 101),Z3902⟩,⟨Z499,Z1834,(R Z2910 u116 116),Z3984⟩,⟨(R u65 Z849 65),Z2145,(R u124 Z3303 124),Z4074⟩,⟨Z1182,Z2377,Z3632,Z4153⟩⟩,⟨⟨(R u7 Z316 7),Z1559,Z2780,Z3927⟩,⟨Z574,(R u101 Z1901 101),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4004⟩,⟨Z945,Z2201,Z3337,Z4096⟩,⟨Z1205,Z2435,Z3712,Z1205⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1627 u28 28) u30 30),Z2803,(R Z3948 u100 100)⟩,⟨(R Z678 u30 30),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4039⟩,⟨(R Z1017 u82 82),(R Z2271 u100 100),Z3432,Z4115⟩,⟨(R u90 Z1317 90),(R (R Z2565 u49 49) u58 58),Z3783,(R u90 Z1317 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u90 Z1433 90) 124),Z2654,Z3876⟩,⟨(R Z465 u26 26),Z1732,(R Z2881 u64 64),Z3970⟩,⟨Z773,(R u121 Z2100 121),(R Z3260 u123 123),Z4060⟩,⟨(R Z1102 u30 30),Z2348,Z3530,Z4139⟩⟩,⟨⟨Z161,(R u94 (R u90 Z1538 90) 94),Z2757,Z3908⟩,⟨Z525,(R Z1843 u44 44),(R u121 Z2944 121),Z3989⟩,⟨Z868,Z2152,(R u124 Z3309 124),(R Z4080 u100 100)⟩,⟨Z1187,Z2383,Z3651,Z4158⟩⟩,⟨⟨(R u71 Z321 71),Z1569,Z2786,Z3932⟩,⟨Z587,(R u37 Z1907 37),(R u121 Z3137 121),Z4009⟩,⟨Z958,(R Z2219 u123 123),Z3352,Z4102⟩,⟨Z1228,(R Z2459 u64 64),Z3757,Z1228⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1631 u28 28) u64 64),Z2808,Z3952⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1997 71) 101),Z3198,Z4043⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z2291 37),Z3437,Z4119⟩,⟨Z1358,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3820,Z1358⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u124 Z1438 124),Z2663,Z3880⟩,⟨(R u90 Z478 90),(R (R Z1760 u66 66) u100 100),(R Z2885 u64 64),Z3974⟩,⟨Z777,Z2112,Z3292,Z4066⟩,⟨(R u7 Z1145 7),Z2362,Z3610,Z4143⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u94 (R u90 Z1545 90) 94),Z2764,Z3918⟩,⟨Z541,(R u37 Z1880 37),(R u59 (R u57 Z3012 57) 59),Z3993⟩,⟨Z880,(R Z2164 u122 122),Z3319,Z4087⟩,⟨Z1194,Z2392,Z3660,Z4164⟩⟩,⟨⟨(R u71 Z330 71),Z1594,Z2792,Z3938⟩,⟨Z605,(R u37 Z1913 37),(R u121 Z3144 121),Z4013⟩,⟨Z970,Z2250,Z3384,(R Z4106 u100 100)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2484,Z3761,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R u1 Z1666 1) 37),Z2815,Z3956⟩,⟨(R u71 Z739 71),Z2022,Z3211,Z4048⟩,⟨Z1030,Z2330,Z3458,Z4124⟩,⟨(R Z1392 u123 123),Z2613,Z3828,(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u124 (R u90 Z1424 90) 124),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3854⟩,⟨(R u65 Z428 65),Z1712,Z2841,Z3963⟩,⟨Z758,Z2031,Z3239,(R Z4053 u100 100)⟩,⟨(R Z1073 u69 69),Z2340,Z3510,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u101 Z2729 101),Z3898⟩,⟨Z493,(R Z1813 u100 100),(R Z2907 u116 116),Z3980⟩,⟨(R u1 Z814 1),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3298,Z4071⟩,⟨(R u71 Z1172 71),Z2371,Z3618,Z4149⟩⟩,⟨⟨(R Z270 u5 5),Z1556,Z2771,Z3924⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1895 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4000⟩,⟨Z924,Z2170,Z3331,Z4092⟩,⟨Z1200,Z2427,Z3691,Z1200⟩⟩,⟨⟨(R u7 Z335 7),Z1603,Z2797,Z3944⟩,⟨Z659,(R u101 Z1939 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4036⟩,⟨(R Z995 u28 28),Z2262,Z3401,(R Z4112 u100 100)⟩,⟨(R u121 Z1277 121),Z2560,Z3778,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z1430 124),Z2650,Z3873⟩,⟨Z451,Z1727,Z2859,Z3967⟩,⟨Z768,(R Z2060 u100 100),Z3247,Z4057⟩,⟨(R Z1097 u30 30),Z2344,Z3517,Z4135⟩⟩,⟨⟨Z158,(R u94 (R u90 Z1532 90) 94),Z2753,Z3905⟩,⟨Z500,(R Z1839 u44 44),(R Z2911 u116 116),Z3985⟩,⟨(R u65 Z851 65),Z2147,Z3304,Z4075⟩,⟨Z1183,Z2379,Z3633,Z4154⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1560,Z2781,Z3928⟩,⟨Z575,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R Z3104 u116 116) u122 122) 124),(R Z4005 u100 100)⟩,⟨Z947,Z2203,Z3338,Z4099⟩,⟨Z1217,Z2437,Z3713,Z1217⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2804,Z3949⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4040⟩,⟨(R (R Z1018 u82 82) u116 116),Z2276,Z3433,Z4116⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z2567 u58 58),Z3784,(R u94 (R u90 Z1326 90) 94)⟩⟩⟩,⟨⟨⟨Z61,(R u90 Z1434 90),Z2657,Z3877⟩,⟨(R u90 Z469 90),Z1734,Z2882,Z3971⟩,⟨Z774,(R u121 Z2102 121),(R Z3262 u123 123),Z4061⟩,⟨(R u94 Z1104 94),Z2356,Z3534,Z4140⟩⟩,⟨⟨Z163,(R u94 (R u90 Z1539 90) 94),Z2758,Z3910⟩,⟨Z529,(R Z1844 u44 44),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3990⟩,⟨Z871,Z2154,Z3314,Z4084⟩,⟨Z1189,Z2385,Z3653,Z4160⟩⟩,⟨⟨(R u71 Z322 71),Z1579,Z2788,Z3935⟩,⟨Z595,(R u37 Z1909 37),(R u121 Z3138 121),Z4010⟩,⟨Z964,(R Z2220 u123 123),Z3372,(R Z4103 u100 100)⟩,⟨Z1229,(R (R Z2460 u44 44) u64 64),Z3758,Z1229⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2810,Z3953⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),(R u94 Z3200 94),Z4044⟩,⟨Z1025,(R u101 Z2304 101),Z3439,Z4120⟩,⟨(R Z1389 u123 123),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3823,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u124 Z1439 124),Z2666,Z3881⟩,⟨Z479,(R (R Z1761 u66 66) u100 100),Z2887,Z3975⟩,⟨Z778,Z2117,Z3293,(R Z4067 u100 100)⟩,⟨(R u7 Z1146 7),Z2366,Z3614,Z4145⟩⟩,⟨⟨Z261,(R u94 Z1550 94),Z2766,Z3920⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),(R u59 (R u57 Z3013 57) 59),Z3994⟩,⟨Z883,(R Z2166 u122 122),Z3321,Z4088⟩,⟨Z1195,Z2408,Z3663,Z4167⟩⟩,⟨⟨(R u71 Z331 71),Z1595,Z2793,Z3939⟩,⟨Z609,(R u101 Z1932 101),(R u121 Z3149 121),Z4015⟩,⟨Z977,(R u124 Z2252 124),Z3385,(R Z4107 u100 100)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2485,Z3762,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u1 Z1672 1) 37),Z2831,Z3958⟩,⟨(R u71 Z742 71),Z2025,(R u59 Z3229 59),Z4049⟩,⟨Z1032,Z2332,Z3469,Z4125⟩,⟨(R Z1393 u123 123),(R Z2617 u49 49),Z3829,(R Z1393 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
