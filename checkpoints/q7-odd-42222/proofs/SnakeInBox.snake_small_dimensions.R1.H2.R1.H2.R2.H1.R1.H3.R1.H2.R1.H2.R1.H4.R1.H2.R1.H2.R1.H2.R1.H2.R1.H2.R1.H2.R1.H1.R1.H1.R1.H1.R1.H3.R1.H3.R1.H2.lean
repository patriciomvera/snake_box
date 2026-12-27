import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 130304007577741) (lf 68725718605909) (lf 3375481)) (node (lf 7674638256168252833928) (lf 855785096552530070) (lf 131407277777095) (lf 94568469331996)) (node (lf 120407194837147) (lf 12752126112) (lf 139654017433774) (lf 138550545711156)) (node (lf 55528088969221) (lf 15906480269) (lf 3326223) (lf 16912449615))) (node (node (lf 1122439) (lf 16040452267) (lf 123709890928797) (lf 11275395112)) (node (lf 29139004497941) (lf 136901614280873) (lf 62129454227529) (lf 138548935098396)) (node (lf 990879889489084564) (lf 117111747322053) (lf 1859763) (lf 17047142454)) (node (lf 30239321546787) (lf 941365585509941392) (lf 3391797) (lf 136353804124246))) (node (node (lf 900812294652502150) (lf 3691421747) (lf 15101296848) (lf 15033171975)) (node (lf 117110136348821) (lf 8389091381) (lf 136904835670185) (lf 136350717116456)) (node (lf 10805829789) (lf 99135754491495030974873608) (lf 8389615707) (lf 14227767363)) (node (lf 1384489) (lf 120960574849172) (lf 3227975) (lf 138553901154406))) (node (node (lf 1433735) (lf 1482805) (lf 13134568226422340206628) (lf 102264782405656)) (node (lf 7896026205551489900678) (lf 17114325179) (lf 68726792429613) (lf 136350985551916)) (node (lf 12013838499) (lf 1794255) (lf 17114710206) (lf 116561655005256)) (node (lf 8560081976655523119240) (lf 6510256201) (lf 3359079) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 1062944631225090188) (lf 68725987057693) (lf 3473785)) (node (lf 10134659219) (lf 12416639157) (lf 1044962122311188646) (lf 10469531676)) (node (lf 120409073868947) (lf 581699) (lf 111225344864161882050265136) (lf 13087719478)) (node (lf 125905424130211) (lf 909391) (lf 3178773) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 8781505959783715651750) (lf 139103053717709) (lf 12080701492)) (node (lf 46732801122309) (lf 16711622809) (lf 66528037642313) (lf 100066832859176)) (node (lf 1302559) (lf 1026932878649893058) (lf 8121147479) (lf 13893058618)) (node (lf 88859811120685952352403462) (lf 14698602707) (lf 3408183) (lf 126458870415456))) (node (node (lf 112160656195725) (lf 3691405347) (lf 123709823778976) (lf 917511)) (node (lf 1237015) (lf 3557138461) (lf 1117020816129196200) (lf 100067101294636)) (node (lf 15100813471) (lf 114912455598217) (lf 8389501021) (lf 15033172035)) (node (lf 10920940892388331929608) (lf 118211594469526) (lf 3195211) (lf 2080880))) (node (node (lf 3288473609) (lf 101167217918116) (lf 130307766132901) (lf 10201194520)) (node (lf 1677910025) (lf 17114325167) (lf 130307497500845) (lf 102266661453876)) (node (lf 15235080355) (lf 5436448837) (lf 3252619) (lf 136352864600136)) (node (lf 10994736874783114616866) (lf 5704851481) (lf 3162479) (lf 10994736874783114616866)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 123709890978005) (lf 3219847)) (node (lf 10403111059) (lf 12416639145) (lf 66527500755045) (lf 13892812828)) (node (lf 1286173) (lf 1630403) (lf 974947) (lf 116560447045686)) (node (lf 99517413531813) (lf 1712209) (lf 3326247) (lf 14227996756))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 9298167940976811344076) (lf 1597575)) (node (lf 99516071190675) (lf 94905178124557991190806554) (lf 128108608659657) (lf 11274936360)) (node (lf 10805829783) (lf 127008023060679) (lf 7986667575) (lf 125356808634426)) (node (lf 127005338443943) (lf 1744981) (lf 3244349) (lf 17047486560))) (node (node (lf 647185) (lf 12148170915) (lf 6778806307) (lf 16912539772)) (node (lf 84023517438318590189256710) (lf 1423169371576303644) (lf 62129722712165) (lf 109962706092076)) (node (lf 15100813469) (lf 1044949476249747592) (lf 2072796) (lf 1597552)) (node (lf 128104447402149) (lf 5839167561) (lf 3244369) (lf 128104447402149))) (node (node (lf 10805715085) (lf 101167217803412) (lf 1044961022799544484) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 140200551866527) (lf 138554371571884) (lf 12080242740)) (node (lf 1351717) (lf 14832771277) (lf 3547567) (lf 14228774996)) (node (lf 95669055742114) (lf 8120967193) (lf 3408241) (lf 95669055742114)))) (node (node (node (lf 73735) (lf 12819243183) (lf 121510733455517) (lf 3383707)) (node (lf 7748434236364146507923) (lf 12416622761) (lf 62129454243881) (lf 125354795368476)) (node (lf 121506840682651) (lf 55531042054213) (lf 811091) (lf 126456051843126)) (node (lf 1026915284316102818) (lf 101553310987325458780586000) (lf 3457321) (lf 123159664394326))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 9298154428528259072156) (lf 14227767303)) (node (lf 117110136283283) (lf 104466155389082) (lf 128108608430249) (lf 123156577386536)) (node (lf 12819095703) (lf 1646665) (lf 16712007864) (lf 138550948364346)) (node (lf 127005875364007) (lf 120960574963908) (lf 3547567) (lf 138553766936676))) (node (node (lf 1187975) (lf 12282388627) (lf 15504007331) (lf 92369177608216)) (node (lf 118208171548823) (lf 1432179320012783646) (lf 62129722662989) (lf 117659287601196)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 17114710206) (lf 2080835)) (node (lf 101716168319113) (lf 6510272537) (lf 3391845) (lf 101716168319113))) (node (node (lf 14026940553) (lf 11437512780695877238806) (lf 108203214782563847118798886) (lf 136349643374616)) (node (lf 828750302635278472) (lf 12819308705) (lf 13503516619794991923246) (lf 123157382692916)) (node (lf 24741763391493) (lf 15906480325) (lf 3326217) (lf 917583)) (node (lf 97318390292645) (lf 14698569883) (lf 3539313) (lf 97318390292645))))) (node (node (node (node (lf 1204359) (lf 792728653582860428) (lf 68725718605853) (lf 3408249)) (node (lf 1204243) (lf 828762948696850582) (lf 131407143526599) (lf 98966515908636)) (node (lf 102814874558611) (lf 104465954111648) (lf 62129856946225) (lf 17047126068)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 3490065) (lf 16913129596))) (node (node (lf 1237127) (lf 12819226791) (lf 139103322218701) (lf 11543085063)) (node (lf 29138736029701) (lf 136901614280857) (lf 62129454227497) (lf 17046929436)) (node (lf 990879889489084556) (lf 125908377215173) (lf 1728691) (lf 13087752250)) (node (lf 30239724216359) (lf 14430150867) (lf 3473717) (lf 138552827412566))) (node (node (lf 1155085) (lf 3959857203) (lf 15101296800) (lf 15033491552)) (node (lf 954848893111279762) (lf 3959791645) (lf 1117020816129425608) (lf 138549740404776)) (node (lf 123705863954589) (lf 128106595147973) (lf 8389615675) (lf 14228676692)) (node (lf 10920940892388331929636) (lf 5839052823) (lf 3342663) (lf 17047535718))) (node (node (lf 1433759) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 10201096216)) (node (lf 7896026205551422750854) (lf 12819292335) (lf 110016824881924623630434348) (lf 138550008840236)) (node (lf 15235063971) (lf 1794243) (lf 3162371) (lf 117661166649416)) (node (lf 8560118005452542083208) (lf 8120967253) (lf 3457383) (lf 8560118005452542083208)))) (node (node (node (lf 1597603) (lf 1062946280693858444) (lf 68725718556749) (lf 3506553)) (node (lf 10403094675) (lf 101717107974313) (lf 1071983720075411622) (lf 13087506460)) (node (lf 837756402579759250) (lf 680003) (lf 13577312605488242360368) (lf 109963377180726)) (node (lf 99517413499043) (lf 1712335) (lf 3227925) (lf 123159530176596))) (node (node (lf 22541666230281) (lf 1450033) (lf 121510330736797) (lf 12214919222)) (node (lf 83418980732527781374738436) (lf 136901614182553) (lf 66528037642281) (lf 102265856147496)) (node (lf 2080595991) (lf 1630279) (lf 8121147447) (lf 116560715481146)) (node (lf 100616656707747) (lf 14430134419) (lf 3473719) (lf 15033303136))) (node (node (lf 112161729937549) (lf 3691405331) (lf 1859683) (lf 1106032)) (node (lf 30238247673875) (lf 8389042221) (lf 1117020815994978472) (lf 102266124582956)) (node (lf 88521223381137) (lf 1044949476249747652) (lf 1711436586065690716) (lf 15033983072)) (node (lf 10920940892388331913224) (lf 14430027926) (lf 3244363) (lf 138555109113976))) (node (node (lf 5435957257) (lf 101167217918100) (lf 128108474179749) (lf 13892780056)) (node (lf 88520954929301) (lf 17114325151) (lf 139104127393965) (lf 12080144436)) (node (lf 12013887651) (lf 7315529805) (lf 3350935) (lf 138551887888456)) (node (lf 96218878664867) (lf 8120868889) (lf 3211631) (lf 96218878664867)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 139103322218715) (lf 3391869)) (node (lf 12013723795) (lf 12416639129) (lf 57731273498697) (lf 116558702215196)) (node (lf 6241361947) (lf 1728707) (lf 974899) (lf 117659958689846)) (node (lf 125905692598437) (lf 62128917192781) (lf 3375401) (lf 136353669906516))) (node (node (lf 92919001391241) (lf 11879702701) (lf 8265136760400524181660) (lf 13422878792)) (node (lf 117108257235091) (lf 105015911211163) (lf 128108608659625) (lf 13892911144)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 2039929) (lf 126456320278586)) (node (lf 127005875314855) (lf 46734814781461) (lf 3326269) (lf 126459138850916))) (node (node (lf 647199) (lf 12148170899) (lf 6913024035) (lf 2080775)) (node (lf 100615582834835) (lf 1564735) (lf 68726792478821) (lf 11543371820)) (node (lf 10805780625) (lf 647245) (lf 16980476124) (lf 16644595832)) (node (lf 101716705222823) (lf 8120885333) (lf 3342673) (lf 101716705222823))) (node (node (lf 14026940557) (lf 1499191) (lf 1062975421309026468) (lf 125354526933016)) (node (lf 720660063086346376) (lf 140200551833775) (lf 1957999) (lf 13893009460)) (node (lf 24741763391523) (lf 15906513101) (lf 3178761) (lf 14362001487)) (node (lf 102266259726498) (lf 8120770585) (lf 3441009) (lf 102266259726498)))) (node (node (node (lf 188423) (lf 16040468655) (lf 139103053766813) (lf 10201653272)) (node (lf 1220629) (lf 12416622745) (lf 66527500754985) (lf 126454307012636)) (node (lf 88521223348365) (lf 55531042086981) (lf 811059) (lf 12214730806)) (node (lf 1026919682362613922) (lf 123709085556937) (lf 3522857) (lf 125358687682646))) (node (node (lf 756688309946753158) (lf 11879686289) (lf 9298167940976408625308) (lf 14228185172)) (node (lf 99516339658901) (lf 102816283967642) (lf 136904835899593) (lf 125355600674856)) (node (lf 855771900802187414) (lf 40136939708425) (lf 2039992) (lf 17047175226)) (node (lf 6715398561535624495238) (lf 120960574963860) (lf 3178821) (lf 17047519332))) (node (node (lf 1302673) (lf 12550824099) (lf 1035953273856082082) (lf 94568200896536)) (node (lf 118209782161559) (lf 12819325111) (lf 62129722662957) (lf 123156845821996)) (node (lf 1335331) (lf 1695949) (lf 2089150) (lf 2080963)) (node (lf 128104447385737) (lf 8120885321) (lf 3424613) (lf 128104447385737))) (node (node (lf 11879587985) (lf 93696104730988573316399126) (lf 108203214755541699262988326) (lf 138548666662936)) (node (lf 828750302635262088) (lf 104465954111648) (lf 140203773452463) (lf 125356405981236)) (node (lf 55528357437477) (lf 13758931085) (lf 3211535) (lf 1695856)) (node (lf 97318390292621) (lf 120960977617050) (lf 3359091) (lf 97318390292621))))) (node (node (node (node (lf 1335431) (lf 1062946280693907620) (lf 68725987057749) (lf 3424633)) (node (lf 1543675923) (lf 855785096552431766) (lf 1071984270166999238) (lf 100066027552796)) (node (lf 120407060603027) (lf 12349472928) (lf 13577312605488510992464) (lf 102266795671606)) (node (lf 95119098552483) (lf 663631) (lf 3358995) (lf 2080847))) (node (node (lf 1368199) (lf 16040452263) (lf 123709890863261) (lf 11543830572)) (node (lf 46732801155093) (lf 12416524441) (lf 66527500738601) (lf 94569274638376)) (node (lf 990878240020267148) (lf 125908377247941) (lf 15168323762) (lf 109963645616186)) (node (lf 56628540153895) (lf 14698586323) (lf 3522869) (lf 17047404630))) (node (node (lf 95118293082253) (lf 3557187603) (lf 123709823778976) (lf 15301640199)) (node (lf 954862087250813074) (lf 8389091373) (lf 1117020816129425576) (lf 17047027752)) (node (lf 10805829785) (lf 110514274869385) (lf 2072701) (lf 14362001475)) (node (lf 89464347790445215167578120) (lf 14430126278) (lf 3408201) (lf 16643981424))) (node (node (lf 1695903) (lf 101716973740181) (lf 13134568226422339960868) (lf 13087473688)) (node (lf 1253401) (lf 12819292319) (lf 139104127590605) (lf 17047060524)) (node (lf 11476983971) (lf 119860593524930) (lf 3195139) (lf 123158724870216)) (node (lf 8560118009301034123400) (lf 6510256153) (lf 3539303) (lf 8560118009301034123400)))) (node (node (node (lf 106663500726406) (lf 3288719399) (lf 68725718556701) (lf 3539321)) (node (lf 12013707411) (lf 101717107974297) (lf 1908841) (lf 109961632350236)) (node (lf 981871590655615122) (lf 811075) (lf 13577312604388730732592) (lf 12214460470)) (node (lf 125905692565667) (lf 1695943) (lf 3277079) (lf 125358553464916))) (node (node (lf 40134926016521) (lf 62125695688745) (lf 139103053717661) (lf 12482723847)) (node (lf 83418980840616371656237060) (lf 9150418326558640242840) (lf 62129453998121) (lf 13087604776)) (node (lf 4228112407) (lf 56630687899719) (lf 7986798679) (lf 117660227125306)) (node (lf 127004935774371) (lf 14698569875) (lf 3522871) (lf 136354475212896))) (node (node (lf 112161730035853) (lf 12282405043) (lf 6913040483) (lf 16644104312)) (node (lf 30238650343447) (lf 8389042205) (lf 7449976939) (lf 11543273516)) (node (lf 10805813401) (lf 936859236700815496) (lf 16980476124) (lf 15301640259)) (node (lf 97318121824421) (lf 118211594469526) (lf 3342667) (lf 17047683192))) (node (node (lf 82209907429036952849055752) (lf 828761849185206420) (lf 1062977070778040516) (lf 116558433779736)) (node (lf 88520954929289) (lf 140200551866551) (lf 138554371768524) (lf 13087703092)) (node (lf 15235113123) (lf 7315497029) (lf 3416479) (lf 17047289928)) (node (lf 102816082665643) (lf 8120967241) (lf 3285391) (lf 102816082665643)))) (node (node (node (lf 2483200005) (lf 11879702699) (lf 123709890977949) (lf 3416479)) (node (lf 12013756563) (lf 16711622839) (lf 57731273498665) (lf 117658213859356)) (node (lf 88521223397525) (lf 1859779) (lf 1007715) (lf 123157516910646)) (node (lf 125906229469349) (lf 62128917192777) (lf 3408169) (lf 138552693194836))) (node (node (lf 110511187435657) (lf 11879702697) (lf 9298167940976811344028) (lf 1105999)) (node (lf 99516339626131) (lf 104466155454634) (lf 136904835915977) (lf 116559507521576)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 206716307161192) (lf 12483166266)) (node (lf 127005338427555) (lf 121510330785989) (lf 3277119) (lf 15301738596))) (node (node (lf 647215) (lf 12550856883) (lf 15504023779) (lf 2080903)) (node (lf 118207768879251) (lf 34638576148527) (lf 59930565189677) (lf 13892943916)) (node (lf 123705863905425) (lf 745551) (lf 16980476124) (lf 16912449603)) (node (lf 97318121808009) (lf 6510272585) (lf 3514795) (lf 97318121808009))) (node (node (lf 10805715081) (lf 11437512784544503578662) (lf 1892455) (lf 126454038577176)) (node (lf 828750302635278484) (lf 140200551833759) (lf 62129856929895) (lf 116560312827956)) (node (lf 55528088969251) (lf 14027432077) (lf 3211529) (lf 15033172047)) (node (lf 1417261) (lf 14832853203) (lf 3457393) (lf 1417261)))) (node (node (node (lf 319495) (lf 11745452199) (lf 123709890928845) (lf 10469212167)) (node (lf 29138736029715) (lf 16711622837) (lf 57731273269289) (lf 10469900316)) (node (lf 720662262378037388) (lf 55531042021381) (lf 13651140118577370775602) (lf 136351656640566)) (node (lf 1026919682631073957) (lf 123709085556881) (lf 3326251) (lf 126458199326806))) (node (node (lf 900803498022609030) (lf 11879653521) (lf 1843297) (lf 14362001415)) (node (lf 117108525703317) (lf 3959857197) (lf 136904835899561) (lf 126455112319016)) (node (lf 53328528744465) (lf 44535120453641) (lf 16712007864) (lf 13423370312)) (node (lf 8486285992611741450374) (lf 117112082825364) (lf 3227973) (lf 15435956326))) (node (node (lf 1433745) (lf 12550824083) (lf 1876069) (lf 98966247473176)) (node (lf 118209782145171) (lf 12819325103) (lf 68727060930637) (lf 125355869110316)) (node (lf 11208532131) (lf 1679555) (lf 17114710206) (lf 13422420040)) (node (lf 6789194545579406164104) (lf 5839069209) (lf 3457381) (lf 6789194545579406164104))) (node (node (lf 14027071633) (lf 105015777091735) (lf 108203214782563847118569510) (lf 17046896664)) (node (lf 1269787) (lf 12752191664) (lf 139654017630414) (lf 12080513076)) (node (lf 29139809902597) (lf 15906611405) (lf 3244303) (lf 16643981391)) (node (lf 97318390243469) (lf 1810525) (lf 3391859) (lf 97318390243469))))) (node (node (node (node (lf 1335443) (lf 1062946280693907596) (lf 68725987057741) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 855784546461073558) (lf 1071984270166999206) (lf 102265050841116)) (node (lf 120409073885339) (lf 565315) (lf 13577312605488510992432) (lf 12214362166)) (node (lf 99517145063587) (lf 647239) (lf 3391763) (lf 2080975))) (node (node (lf 1630343) (lf 16040583343) (lf 139103322218653) (lf 12080021511)) (node (lf 46732801187861) (lf 16711622825) (lf 57731139051561) (lf 98967321215016)) (node (lf 990879889489035404) (lf 954875284611965122) (lf 8121147495) (lf 12482895930)) (node (lf 56628540203047) (lf 14295916691) (lf 3359031) (lf 125359358771296))) (node (node (lf 112711552966797) (lf 3959873587) (lf 15101198496) (lf 15301927012)) (node (lf 954862087519248530) (lf 8389091357) (lf 1049465172316979368) (lf 98967589650476)) (node (lf 123705863954585) (lf 128107132035269) (lf 8389615725) (lf 14362894422)) (node (lf 10920940888539839889416) (lf 14430126230) (lf 3539273) (lf 16912449648))) (node (node (lf 927837191354318982) (lf 101716973625493) (lf 130307766132933) (lf 109961363914776)) (node (lf 13745439023113) (lf 17114325175) (lf 139104127590573) (lf 100067638165556)) (node (lf 12013854883) (lf 1679437) (lf 3227907) (lf 13422690376)) (node (lf 8560118009301034107016) (lf 8120868937) (lf 3195245) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 68725718491165) (lf 3187075)) (node (lf 14161191059) (lf 136901614297269) (lf 62129454243941) (lf 10469629980)) (node (lf 981886983952621714) (lf 1614019) (lf 1007735) (lf 13893025846)) (node (lf 125906229436579) (lf 1958095) (lf 3326231) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 62125695672361) (lf 139103053652125) (lf 12483354682)) (node (lf 86321931657363) (lf 1531963) (lf 136904835916005) (lf 109962437656616)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 7986798647) (lf 123157785346106)) (node (lf 100617059377319) (lf 8043744303020015894674) (lf 3359035) (lf 138553498501216))) (node (node (lf 385041) (lf 12550840499) (lf 7181475939) (lf 16912449543)) (node (lf 47832447000599) (lf 8388976669) (lf 1941613) (lf 13087637548)) (node (lf 10805813393) (lf 1044945627757707400) (lf 2072812) (lf 15302418532)) (node (lf 92919941079177) (lf 6510272597) (lf 3211601) (lf 17047715964))) (node (node (lf 9731940489) (lf 99517749035156) (lf 1062977070778040484) (lf 117657945423896)) (node (lf 101715094446217) (lf 140200551866543) (lf 130307430383788) (lf 109963242962996)) (node (lf 8338730055520019054755) (lf 14027432133) (lf 3482023) (lf 14227767375)) (node (lf 102815948431523) (lf 6510157849) (lf 3342703) (lf 102815948431523)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 139103053766869) (lf 3441021)) (node (lf 14161240211) (lf 101717107875993) (lf 66528037642343) (lf 123155772080156)) (node (lf 88521223397517) (lf 1613893) (lf 1007667) (lf 125356540198966)) (node (lf 125906229502117) (lf 62128917192721) (lf 3424553) (lf 17047388244))) (node (node (lf 110512261177481) (lf 11879686313) (lf 9298167940976811278492) (lf 1695879)) (node (lf 117108525670547) (lf 104466155454618) (lf 136904835915945) (lf 117659019165736)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 2040040) (lf 136351925076026)) (node (lf 127005875298467) (lf 117112149942421) (lf 3350935) (lf 136354743648356))) (node (node (lf 9961593105864873607174) (lf 12282388643) (lf 15369789603) (lf 85772107743256)) (node (lf 100615985504407) (lf 34638576148511) (lf 68727060930661) (lf 116559775957036)) (node (lf 15100813465) (lf 876623) (lf 2089198) (lf 16913031292)) (node (lf 128104984289445) (lf 8120967255) (lf 3375461) (lf 128104984289445))) (node (node (lf 11879456905) (lf 11437512784544503578646) (lf 108203214782563847118798918) (lf 10201464856)) (node (lf 828746454143238280) (lf 12819308721) (lf 62129856897071) (lf 117659824472116)) (node (lf 29140078370853) (lf 14832738501) (lf 3227913) (lf 15301640271)) (node (lf 7315267629) (lf 14832853147) (lf 3482023) (lf 7315267629)))) (node (node (node (lf 581639) (lf 12819226795) (lf 139103322218709) (lf 10470088732)) (node (lf 46732801122323) (lf 101716973658265) (lf 66528037642341) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 97926090784102505085681668) (lf 1859795) (lf 138550679928886)) (node (lf 1368103) (lf 123709085524113) (lf 3375413) (lf 14362214486))) (node (node (lf 900812294115631238) (lf 797232803100295312) (lf 6510321745) (lf 14362402902)) (node (lf 117110136316053) (lf 3959857181) (lf 128108474212521) (lf 11275206696)) (node (lf 88521357631641) (lf 44535120437257) (lf 8389615723) (lf 1597519)) (node (lf 8486322024707295297670) (lf 990909030104334484) (lf 3211591) (lf 136354877866086))) (node (node (lf 1302663) (lf 6863008549520194945170) (lf 13134568226422340206660) (lf 100065759117336)) (node (lf 6715326495144419672198) (lf 12819325087) (lf 68727060930605) (lf 11543642156)) (node (lf 11476967587) (lf 1794253) (lf 17114710206) (lf 13893173320)) (node (lf 8560118009301034123428) (lf 8120885273) (lf 3539301) (lf 8560118009301034123428))) (node (node (lf 14027202705) (lf 855785096552530086) (lf 131407277777123) (lf 92369446043676)) (node (lf 102815008792731) (lf 12752191648) (lf 131407076245678) (lf 136351522422836)) (node (lf 55528894308389) (lf 14832738445) (lf 3260687) (lf 16644694136)) (node (lf 130304007577765) (lf 68725987057755) (lf 3252619) (lf 130304007577765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ba3e8c3230771 0x11e23e9c3d707e2 0x7c20d3c1a709ee 0x54418047d582be) (w 0x1f6615982068faf 0x180c2d0c6150b41 0x1f7630a86028fb7 0x172a3efc41f0a99)) (q (w 0x41ac85670bfe 0x105c21483648fc3 0x17762fb85dc8fc7 0x1f9e23087e58b46) (w 0x159e00085690acd 0x15c2b286110af5 0x58c22d45698002 0x1fae00381988fd3))) (q (q (w 0x17823f6c6190b4d 0xeb429245e18c32 0x1fc614c82fc8fdf 0x7ca309c6150c25) (w 0x1fce105820702be 0x19a3fac3a30799 0x6fa3fbc14902b2 0x15ac2c041bf82ca)) (q (w 0x114105456b80ae 0x11e428d82788b03 0x30413747f98a5e 0x17ee2fd851c8ff7) (w 0xeea3fec15500cd 0x156a3ffc0b3074e 0xe8c1e2480185ce 0x20162b885a49007)))) (q (q (q (w 0xd92403c3df0ec5 0x11e2404c425082a 0x133c2a7480b834a 0x203e2168554901b) (w 0x37a408c3a3078d 0x1812409c1350122 0x15c42d648158c0e 0x94c05c826a8ae3)) (q (w 0x205e25785388b5b 0x154240cc2d30ab5 0x1f8c2a8481b885a 0x207622b85248fc7) (w 0xd642bd86110b91 0x13dc27a881f80ae 0x208e0b185249043 0x12f615084bd0a79))) (q (q (w 0x14ea412c4af0a6d 0x2fc07b428f851e 0x20a60ab80f8904f 0x32415c4bb0a79) (w 0x176a416c7230c5e 0xe9c04c45db8c0e 0x20be059800c8133 0x32418c4970a69)) (q (w 0x130429e47438e86 0x20d605980f69067 0x14d241bc4e70a9d 0x15b62ec856d0c06) (w 0x8dc0c8829903b9 0x20ee058826a9073 0x127c29a483d84a6 0x115c41783bc907f))))) (q (q (q (q (w 0xe941dd482f8a3e 0x210e170855a9083 0x9a2422c7bb0e62 0xb0c39c484784a2) (w 0xb8415b4849859e 0x21360c382689097 0x19a427c6150bb1 0x20bc2384851846a)) (q (w 0x1f742ec48538646 0x21562b785a28fbb 0x86442bc13300cd 0x216e171828490b3) (w 0xb7c033485d835e 0x2186120827490bf 0x218e13187e508c5 0x98a418c5271061))) (q (q (w 0xc8c23848658482 0x2cc1d383bc90cf 0x214c0c4800d10d3 0xcc41e448538646) (w 0x21b62ad87b090d7 0x1532437c1b303c5 0x11c2438c37906ee 0x62c134487388aa)) (q (w 0x21de0c5826e90eb 0x14ac29a87db10c9 0x21e610f80668fb7 0x21ee12e825b0019) (w 0xa0243ec1af00cd 0x5740f3487f85b6 0xbac033488183ca 0x221617f888385d2)))) (q (q (q (w 0x214a3f1c7e30d41 0x109c2a84853897e 0xaae1558832910f 0xadc15d813310f1) (w 0xbf2444c12f10f3 0xb7442f488b846a 0xe3c2ae878690bf 0x22361d183ba8abb)) (q (w 0x224605e888f885a 0x772449c1ef0575 0xbc40334895830a 0xb843c3489785de) (w 0x51c099886c9133 0x17262e4835890db 0x11b244dc4cf0aa9 0xff41df489d8646))) (q (q (w 0x2286154853a913f 0x2252451c1ef0569 0x5fc3db4895846e 0x88415a48a58dfe) (w 0xcca453c501044e 0x1182454c3370972 0x86c03348ab889a 0xcc4401421b80f6)) (q (w 0xfac3468693115b 0xf9c34648af87e6 0xf2c1d183310d26 0x22bc32b80db078e) (w 0x14ac34d86950d0a 0x22be29a85270a52 0x1a6e34d84970d39 0x19a458c3a50771)))))) (q (q (q (q (q (w 0x214c33f48b381ae 0x1a7424f84ab0d32 0xf7c1e986570d26 0xf12429c68b0c3e) (w 0x12240d6800d0756 0x12ac34c867f08aa 0x1234345861f093e 0xea41e248b58662)) (q (w 0x1a5445a869c916f 0x1a6e457869b10a6 0x1a6c34684a90d39 0xe8c292469b915e) (w 0xc8c258847090a7 0xe941df48af88aa 0x22e619283b8916b 0x162245dc18d0019))) (q (q (w 0x405585630c1e 0x162603d80668157 0x16d62bf85ed0b69 0xc0a45ec24f04d1) (w 0x54c11e88bf854a 0x230e1fb810c9183 0x231612a82db056d 0x71a45ac4171169)) (q (w 0x70a463c1a5093a 0x77a464c495034a 0x69413a48cb8966 0x12c424448cd8a5e) (w 0xa0a467c4550662 0x51c3fe48d181b6 0x8740b281f2828f 0x68c16a82748ffb)))) (q (q (q (w 0x234e023820a85ab 0x9fa46ac1790395 0x3b40ee48d78356 0x154c1c0812691b3) (w 0x12cc23748db829a 0x237e29387c291bb 0x14da470c14d024d 0x36c14048e38976)) (q (w 0xc64250846491cb 0x23a606d83c891cf 0xd62475c84f0b29 0x14ac39045cb8b96) (w 0x23be1bd847291db 0x9a2478c19704dd 0x165a479c1950532 0xa7429c45978c0e))) (q (q (w 0x23de0d9827e91eb 0x14d22b7c56f0b31 0x11c10448f98a56 0x23f625a853691f7) (w 0x9aa47fc08b021d 0x2fc13549018182 0x15ee2bd80569207 0x241611d823300cd)) (q (w 0x217a196c32d08f5 0x14c413b4907829e 0x21542cc4909819e 0x21560bf88648b33) (w 0x242e06680cb0ad1 0x32486c039069d 0x148c1de490f815e 0x10641b2491184da))))) (q (q (q (q (w 0x148c13749138856 0x1e1c4894915877a 0x88c42b49138eb6 0x1a8a111c2830502) (w 0x12ac3e44857857e 0x24661208278922f 0x125446488eb08c1 0x93c137491b889a)) (q (w 0x247e14e853a923b 0xfc43d849218e06 0x249616686a29247 0x9c21acc5cd06b1) (w 0x8dc17e45cd8532 0x2176148885c924f 0x15da494c4590a49 0x145c13145778bfe))) (q (q (w 0x181430385f28a2f 0x181e01c81e48c0b 0x22dec5ff0b79 0x49a2b1c60f0ac6) (w 0x5ba495c0450296 0x7bc101492d83de 0x6cc142492f830a 0x10ec1af84349263)) (q (w 0x10ee2558534886b 0x10c2499c3950a19 0x20249ac35d06c6 0x220c2ad49378066) (w 0x3e249dc39f1273 0xe7c223493d81b6 0xbcc17a8066927f 0x214611e885085e7)))) (q (q (q (w 0x25060c181770d75 0x19a49dc93b088d 0xf124a1c2e505c6 0x4e4033494587ea) (w 0x5340ab8434928f 0x9fc06b887c9293 0x64c439487d8502 0x14641d9846290e7)) (q (w 0x98c2cc81c28767 0x252e19883c48b33 0x220c03382330601 0x253e1528304929b) (w 0x1a1a4a8c1110871 0xc02391c7231012 0xb4c180495385c2 0xdfc022843892ab))) (q (q (w 0x217c39d49578102 0x14ac38949598caa 0xd84218495b8a52 0xfdc15b495d86b6) (w 0xf4c3cc487b90f6 0x904466479987c6 0x258617086e492bf 0x19c24b1c17f0db9)) (q (w 0x152a4b2c3e307d6 0x12e40df4967899e 0x61444088950406 0x233c3d44895854a) (w 0x80c3d388cd02ca 0x18640b8817f0b4e 0x10ec25586010fb6 0x1c5435c87ab0482))))))) (q (q (q (q (q (q (w 0x169e04d83e30f32 0x149c4ad894b0e31 0x3444a85a70a56 0xfd41fb811d015e) (w 0x11404083710862 0x16402e823b006a 0xec421a8949126a 0xb044ac40598a8a)) (q (w 0xec44ae85a79106 0xb8432a47a98a8a 0x1643d482c10c5e 0x8ec180405985a6) (w 0x1642a283b11292 0x15fe2f6857e8f53 0xb6616c85b500ad 0x1642dac9490601))) (q (q (w 0x4722f6c5450762 0xae40f781fb121e 0xb04397489581fe 0x190c0338895121f) (w 0x257449a843507c6 0x17b411985450762 0xec44a480590f52 0xec42da40598a8a)) (q (w 0xf8c36d44358a8a 0x1664b282cb00b2 0x111a2dac949127d 0x220c4ac45ed8716) (w 0xec42da89490bda 0x10e23d4c2c10a8a 0x217a1adc35b06c2 0xf2a1b0c2e10f0e)))) (q (q (q (w 0x18dc1b244398662 0x10543d489358c62 0xb0439d47a9884a 0xec41ad85a69297) (w 0x31c079435b8a8a 0xd6c00180230042 0x252413085b50f52 0x2022063c5450762)) (q (w 0x1a1a2d3c6310c6e 0x24ea2dac2cd0582 0x31c21a47a98c5e 0x8c0108828818f) (w 0x20a61608722886b 0xbdc21a85ed10be 0x24ee2a283b11292 0x19c44ac75b1129))) (q (q (w 0x25a6318880892b3 0x25244b4855b12b1 0x44449d85450762 0x20a406382330476) (w 0xec44a485ed0222 0x10d41ad45ed8a8a 0x156c492435b85ee 0x31c11d85ed06b6)) (q (w 0x1b543678808818f 0x10d6166868086b7 0x255a063c0c706b6 0x1f5a01bc39f006e) (w 0x10540a8803710be 0x17b61f5866a86b7 0x1f5c335c8831295 0x151401b85ed06b6))))) (q (q (q (q (w 0xde0a884150762 0x98401b82ad0609 0xde2d381510a66 0x202408e80090189) (w 0x217c07f82b903f6 0x8ec119815100ce 0x7ec33582fe83f7 0x8ec0a883b104c2)) (q (w 0xab42f689690bda 0x14cc1308037046e 0x1c243878808806f 0xfac166865686b7) (w 0x196a01bc0370b4f 0x164063803707d6 0xf8c3b240378596 0xf2c31f405987ce))) (q (q (w 0x19ae2798560818f 0x2022414c03700b1 0x25244a987870eb6 0x225249dc5450762) (w 0xec44a4806710be 0x1e1c11d82330a8a 0x1a8a44ac8431276 0xb3444a893b9086)) (q (w 0x18dc404861e912b 0x18c616688950c62 0x20a431887290e45 0x2022318c2c1059a) (w 0x169c1f3875f0e7a 0xde31880371052 0x157a2d3c8430f91 0x59c292463185c2)))) (q (q (q (w 0x2024414416782d2 0xb2c01b86d50d9e 0xde1658037086a 0x250a0b4c17f0f69) (w 0xa4c17d80f9006a 0x259402c80db029a 0xec44ae80370f32 0xb6c14340598a8a)) (q (w 0xf8c321428784aa 0x5fc339405980b2 0xa4c17f46378cb2 0x19c4a1814112ca) (w 0x8cc2a283b112ba 0xa1c31747238476 0x1c8c01180250582 0x3ea02cc03700b2))) (q (q (w 0xb9c39d42878072 0xa4c182472385b6 0x1f5c16087228ebf 0x19543c389428e47) (w 0x8ec17f879985ce 0x1cea404c1510e46 0xec413081fb0ab6 0x8ec3cc88090526)) (q (w 0xf2a0fdc9690e46 0x15740fd480981b6 0xb04391823b0f32 0x81a02cc03700b2) (w 0x24920fdc37d06fe 0xfac337455d9086 0x15742da472387a6 0x2004372405980b2)))))) (q (q (q (q (q (w 0xb2c01b80590abb 0x48c1598202806f 0x26c0b8886480b3 0xace022892b00b2) (w 0xada2fdc6190bf5 0x8e403348298206 0x48c08180c48473 0x216244ac045024e)) (q (w 0x127c35d485980f6 0x1ab435f87db1176 0x1c5a4a4c1710d52 0x146c45d84ab08c2) (w 0xacc13187090e36 0x16e430a85a50bb2 0x1640b8860d0c06 0x22ec3da42b3808a))) (q (q (w 0x10ec29a8751094a 0x11402c89490566 0x2bc3ec84cf129e 0x11449581230136) (w 0x166170885f11da 0x243a159c6190b5d 0xdc02c83e30886 0x1696077808080b3)) (q (w 0x16be25284ab0f69 0xc022ecc1a5038d 0xc0202cc75f00b2 0xb04394475f9132) (w 0x217a02cc0590ebe 0xec41308301112a 0x3123afc059006e 0x11409181270116)))) (q (q (q (w 0xec4130894b1106 0x62b280008fb3 0x16401b87d90601 0x16602c85ed0ebe) (w 0x159602c89531249 0x15fe2c6857f00ad 0x12122c6c3311219 0x113423c45ed8662)) (q (w 0x1642b285b48ebf 0x1596011881280b3 0x1020f8c22103e1 0xc4419a40418042) (w 0xcce1888332866b 0x116a19bc311066d 0xc543f4445b862a 0x14061c785008fb3))) (q (q (w 0xca227ec38f09f9 0xc4c1d74329861e 0x6ee01281ba875f 0x6f227fc38f09fd) (w 0x8740df41bd804a 0x38601180e0837f 0x38a06fc02301bd 0xe2c1d040e38046)) (q (w 0xf6010803c8717 0xfa01dc0210075 0xc3c193403f8042 0xe861288874864f) (w 0x34210dc38f0435 0xe141cc40d18036 0xcbe00f832e8733 0xc7a00cc0190061))))) (q (q (q (q (w 0xe2427c4031860e 0x6a600e81a8863f 0x22a227cc25110ed 0x124445547e98622) (w 0x69e29781a69027 0xa0229ec2a90a79 0x10bc46d487584aa 0xbd617a855a90ef)) (q (w 0x2222417c315105d 0xe3c453406580ca 0x1f8e34587e29113 0x21f244ac01b1215) (w 0xd8c43d487d852e 0x15e2be805690f7 0x21a036c58300d9 0x1614043457d8b0e))) (q (q (w 0x14762fe851c810f 0x178a043c619010d 0x17dc2fa45838bee 0x1b62ea806c8b0b) (w 0x14722bec6150af9 0x16e42cd451d8c2a 0x166e30785e88b0f 0x22dcc6110bcd)) (q (w 0x18442e440018c22 0x17062ff85c08b93 0x15e22c5c5ff0b15 0x16dc2c745798b6e) (w 0x16462db85908b1f 0x16ca2cec5b70b39 0xc5400645b38b6e 0xc3e187800c862b)))) (q (q (q (w 0x321aec35d0019 0xc4400643138626 0xd8e1b1800c8623 0x322dbc73f0019) (w 0x1b3c00645d58e7a 0x179e356800c8bc7 0x322f4c75b0019 0x1a2c00645f58e9e)) (q (w 0x17f63a3800c8bef 0x322ffc6ed0019 0x1d4c006460f8e12 0x1856332800c8c23) (w 0x3230cc7570019 0x1d4400646658e96 0x260048364801b 0xcba005c00b06c9))) (q (q (w 0xcd2197c3870612 0xe341994335871a 0xcde1c683368667 0xc420dfc025037d) (w 0x18d42db4311804e 0xe361c687e886cb 0x178a2dbc6330ba9 0x18842f345d58c4a)) (q (w 0x179e32a85e88bc7 0x17da2f4c6470be9 0x18fc2fe45f58c3e 0x17f631d87428bef) (w 0x183a2ffc6290bfd 0x1934308460f8c56 0x185630d86148c23 0x199230cc6510c31)))))))) (q (q (q (q (q (q (q (w 0x192c006461f8c86 0x17e02f8064801b 0x1ea2032c6910fc5 0xc3c1df46218e52) (w 0x18d600485fc8c4b 0xaea084c10906c5 0x4261b1810904ba 0xefa31dc24104ed)) (q (w 0x96c15d46438a46 0xae2084c3f70212 0x191e42f806701fe 0x192e35d84d70d7d) (w 0x191a04cc25d0131 0x179a332c2330476 0xd8a345c8df036e 0x19ba356c25d04b6))) (q (q (w 0x199a367c3db07e6 0x1db2367c6cf100e 0x1c2633e86ed87e6 0x17da39ec5a10b51) (w 0x22fa39fc61507be 0x35c43a4743846e 0xb6c14982fb120a 0x1dd432085688e8f)) (q (w 0x114101474b8e92 0x4d404880e28e9f 0x14342cb85f28ea3 0x1d4e117850c8b2f) (w 0x18423abc1a11129 0x1d5a3adc00b0012 0x2c31a47578346 0x2c00485f48c6b)))) (q (q (q (w 0x2c004882c8f53 0x2400585d48fc7 0x201e19583ca8fd3 0x21d612980b504d5) (w 0x22663e088fd0ed5 0x17fa453c0b50c21 0x71a454c00b0012 0x12b40e548bb8052)) (q (w 0x1cf413148bf805e 0xc1411d88848e7b 0x236e25a8486910b 0x242e29b84b50e49) (w 0x113423d490d87d2 0x243e29781a5092a 0x183a492c31908c5 0x1c3e387800b0012))) (q (q (w 0x22a24a4c17b08c1 0x22a627286f38de6 0x255e226849508c1 0x258a4acc5830b45) (w 0x1134399495d82ee 0xb944824963896a 0x1e5a4b4c30505fe 0x25b6169896b8ab6)) (q (w 0x11824b7c2d30cd5 0x1f32268c4d1089e 0x24ca4b8c71d1002 0x156c3e74933895a) (w 0x2c00485e292e7 0xc6c2e446b38d66 0x1b24bac4d108ca 0x1b60158231072e))))) (q (q (q (q (w 0xc2e185830d0bf5 0x70a036c13d00d9 0xc54292413d8456 0xe2428549778626) (w 0xa241354979870a 0x114c23d497b849a 0xc2c123870692fb 0x1b6c0cb87a68617)) (q (w 0x70c00881c88e0f 0x62c469800a8023 0x934144826892ff 0x260e0ba84609303) (w 0x1b9a4c2c2d30ab1 0x8ac18049878a56 0x2c004800c9313 0x110c4b2477b8ef6))) (q (q (w 0x18d63b886349317 0x1e0c00580090c31 0x1e0e17382808ee3 0x93414482e704fd) (w 0x25d426c85c8931b 0xb5c13b44d989a2 0x25d622b847285af 0x70a4c7c3eb0f29)) (q (w 0x23520b9c1730342 0xea429240298052 0x14ac40086a891ab 0x1d34322881e9323) (w 0x12c423749938eee 0x11444c1499588aa 0xe141c485049307 0x4b409582b0932f)))) (q (q (q (w 0xac6129860e8257 0x63c2ea80b50d01 0x9344bd8269032e 0x13742a549998512) (w 0x2d430f44dd8816 0xfcc3b0499b8d2e 0x267e1158506933b 0x268612982510019)) (q (w 0x20b24d1c19704d1 0x207a4d2c25304a2 0x159a30ec61d0d12 0xb5a228c5cb08a2) (w 0xb5216bc247019a 0x113c22f42d5848e 0x84c10881c28d13 0xfc4221878a8427))) (q (q (w 0x26a605a85fc934f 0x19b24d3c3eb134d 0x25224c5c9a71316 0xfac39549a7889e) (w 0x160611d85809357 0x14924d6c2c10df9 0x20821d6c3ad04a6 0x143428383970726)) (q (w 0x94c12886109043 0x3741d5886a935f 0x9440cb85d481bb 0x26c6135827104a6) (w 0x12144d9c2250375 0x13844a449b58912 0x26e6129826a936f 0x9d24ddc29d1109)))))) (q (q (q (q (q (w 0x69423c84f3130a 0x92c00049858a5e 0x136c48d42498492 0x269a4dec17b045e) (w 0x6e445944d589aa 0xa4c4a1827f0502 0x269e20884429167 0x37a4dfc5830b55)) (q (w 0x95443f49c18262 0x270e14a853a90ff 0x20a24e2c2eb0ab5 0x96c451482984ba) (w 0x42df832e9147 0x272620f8550938f 0xeea4e5c4290fc5 0x105c4e549cd8a46))) (q (q (w 0x273e22a84889397 0x24441298251061d 0x1ca43f149d184da 0xa8e151853a93a7) (w 0x26124e5c7291395 0x15424eac7ed0bc2 0x2e441649cb9396 0x1fb440c88cc93af)) (q (w 0x108c20987e29033 0x1c92394c5510e52 0x1234473846112c6 0x89c27f47e38fca) (w 0x1cec4b1c55b0aae 0x276e153853893b3 0x1ba24eec3ef0e5d 0x200439d49df923e)))) (q (q (q (w 0x278e11e830493c3 0x11d426349e5829e 0x27a6153853a93cf 0x1ca639483e10e5d) (w 0x13bc4f5c37d0aa1 0x12d44ec49ed8a9e 0x1ca639487250a6e 0x1ca44ecc9cb0e55)) (q (w 0x27be26d85068e53 0x27c61ca84ad0a15 0x255a25bc4b70a71 0x105c1dd453982fe) (w 0x27ce1d183b892af 0xbf24fac19104d1 0x5fc3f149f7920a 0x238c39884d710aa))) (q (q (w 0x1ba405283e90e4a 0xa7438286ab0cc2 0x14dc4e182a70552 0x1f8e39487390a76) (w 0x70a4fcc8030e55 0x152a4fdc4a302fe 0x27fe22f89fd8a2a 0x53c0a0894313ed)) (q (w 0x135c0bf88aa93ef 0x231c19d847a9157 0x1982500c52f034a 0x5fc48d4a039142) (w 0x281e4718730940b 0xeac06f81390ab5 0xb62504c3c50796 0x14bc13c88cd019a))))) (q (q (q (q (w 0x1f8c4fc42d9834a 0xcd439283dd0e5a 0x1cd450184750c5e 0x32419583c88c5f) (w 0x1fb42f0827908f6 0x213c4558a068657 0x1cb406782790b52 0x14bc50187290e72)) (q (w 0x1c14120862f034a 0x22aa3f1c73513c2 0x1f9650388550fca 0x280c3948739014a) (w 0x1cd44f087050c5e 0x1ca43f2873893f3 0x1cd44f087050c5e 0x8b43f682d88fcb))) (q (q (w 0x22ac50285d70462 0xef4191873109ae 0x1cac1d187e50136 0x90439a87e313f2) (w 0x1ca439c862d0e4e 0x18bc50189e10e0a 0x126439a42d993be 0xdbc19442d985b2)) (q (w 0x10840a883b90892 0xe8c2da89dd0c5b 0x14dc257890d0e56 0x280c39487390672) (w 0x1ba439682d90e66 0x1ccc485853b053a 0x6842b4462f85b2 0xf7439245698346)))) (q (q (q (w 0x14dc501862f096a 0x1aaa16cc2d90e66 0xc1216cc2d9054e 0xb6429d462f854e) (w 0x1ca60a8830485b3 0x23340d2851b08f1 0x149c24d85348e67 0x1f9619888088fc7)) (q (w 0x1432485c14d129d 0x26aa486c06900d6 0x253e16c87371396 0x115446789b30bd9) (w 0x53c0a080669357 0x27760bf84649397 0x836108820d08f1 0x84614b80d701f1))) (q (q (w 0x1cea23cc29710dd 0xba42ac46218c42 0x55c310486f89f6 0x158c2dd80308c43) (w 0xf8c4ec49df86da 0x188439782cd0e72 0x2762310c2d90e6e 0x1cdc310872507ce)) (q (w 0xb3439c462185b2 0x253c39c46218c42 0x18863108661059a 0xa124a7c0d31069) (w 0x250c03389d981ae 0x2786152823d046a 0x98a227c44f08a1 0x2760bf8245013a))))))) (q (q (q (q (q (q (w 0x25da122c38f0aad 0x2c004893504be 0x94c14d883a88a3 0x211e0c788469077) (w 0x1a8a1c0c38111dd 0x1622477c73b058e 0x13943ad4589825e 0x1a443d449f98efe)) (q (w 0x1ea612782b68d23 0x11540c483110911 0x8e610c82389407 0x281e05380a10cd9) (w 0xc42505c0070335 0x2f41e04a0d84ae 0x11342478460941f 0x1c7a509c4d71423))) (q (q (w 0x2e41874a159002 0x272a50bc3bb0772 0x183a50cc2fb0452 0x1a1443a8269030e) (w 0x7c60f885609437 0x1b1a2b0c2511099 0x1b8a426c2c1058a 0x21364268701057a)) (q (w 0xa0a46bc25711ad 0xca250ec023004a 0xdde1de83bb06ee 0x9b250fc1870625) (w 0x28861d38a1f0a46 0x9601180250509 0x272a511c4ff0aad 0x289618282fd05d2)))) (q (q (q (w 0xcb6249844d0659 0xbf417f82351395 0x60c26d8a108927 0x28a62178552944f) (w 0x28ae1dd80890629 0x152a199c0270665 0x12cc4e74a2d89ae 0x124c4f28942939f)) (q (w 0xb6c12a827e9287 0x1e4c1d187a0945f 0x28ce1b7838a9463 0x1e1c00580090bcd) (w 0x104420e800a946b 0x28e619183bc946f 0x277a01dc0790075 0x27423184610146))) (q (q (w 0x16a42d0884f10aa 0x66c120815b04f2 0x5c432987590e06 0x9e204ec6c50f76) (w 0x168612080a50e7a 0x179a39ec1650379 0x28ee09089df8206 0xcd239bc2d90e6d)) (q (w 0x9c19b4335804e 0xe36013838c866f 0x2692024c37b0091 0x1dfc3ad49a5849e) (w 0x1b5636a87e88eb7 0x17a3bfc0c11351 0x1a2c476405f80b6 0x1fa625889aa8d17))))) (q (q (q (q (w 0x88a4d4c4b31405 0x1a3c30e4223943a 0x22ae24c88aa8c3b 0x28aa4a1c2911285) (w 0x14bc39949ab8a3e 0x7600e85688e67 0x24e22b4c49d1401 0x25e44104245848a)) (q (w 0x24e602e84fe9043 0x2806152803301e1 0xfea501c4170a99 0x256423d4a1d820e) (w 0x113429781a510aa 0x25662b885de88f7 0x118a23dc49508f5 0x213c2b785830ad2))) (q (q (w 0x69413c85a90b56 0x5fc22682410a5e 0x11640c2892c8ad3 0x13a4239492d84b6) (w 0x28f614982809457 0xbfc10c8077128d 0x183a4a3c021060a 0xac251fc0b50316)) (q (w 0x63c13742b184a2 0x1c2c1f487109483 0x7ac1014a438cbe 0x9a4128860e83d7) (w 0x2ec1f2865e948b 0x1c541ad8444948f 0x86411f807f148e 0x286c51f830505fe)))) (q (q (q (w 0x21d452282b104d6 0x17cc283435b8222 0x5445238714888b 0xd6e158826b06b6) (w 0xad250dc2dd0571 0xac41354a3f85c2 0xac61ad87110182 0x205423085110875)) (q (w 0x25321adc4ab0bb6 0x224a522c123008a 0x1c3a449c1070d5a 0x9aa523c4170852) (w 0x1c40254a49849e 0x153a525c121024a 0xa8425b4a4d93d6 0x6d43a786468543))) (q (q (w 0xee20dac15d02ca 0x11923a7c3210856 0x208c47d4a4f89ae 0x7bc12d832906f2) (w 0x23ee215800a9047 0x224c4118a518772 0xc940054823800a 0x14449882314a2)) (q (w 0x1afc24786bc9047 0x128c3de46bd8d76 0x12643da47bd892a 0x1af635e87bd0f66) (w 0x224c411874f0015 0x13a4005474f800a 0x29460c587fa8f67 0x1554529c4eb0015)))))) (q (q (q (q (q (w 0x29560028893085a 0x295e00288930015 0x24bc52cc0470015 0x296252dc0051126) (w 0xcca52cc0051126 0x1494444848b0746 0xf0252fc89714bb 0xdcc04082bb022a)) (q (w 0x2c215837914be 0x11a40ae8163098e 0x296c02082070406 0x7bc00288930a6e) (w 0x2422234ca5904b6 0x23ec09149098482 0x1d3a52dc0051126 0xe542cb4a5f8746))) (q (q (w 0x19942344597917e 0x11a645181ef000a 0x7bc0028665125d 0x9f43a848bf94b2) (w 0x19c03b80f301f6 0x1de09b88590432 0x86652e84c70a6d 0x86444b88fb1255)) (q (w 0x81c10187b302ba 0xaec52c88bf00ee 0x2f4411851f056a 0x7bc002889308d2) (w 0x82203bca5f04b6 0x5ba10cc18d0f66 0x20cc0c2892f03a6 0x49a0e9c1ef04b6)))) (q (q (q (w 0x80a13ec3b7076a 0x296400283b58cca 0x33c04e446983de 0x1f0c29881a5089a) (w 0x1c843dd87a50cfa 0x1af419c83b1141e 0x11a413e82db11f6 0x296410c851f03a6)) (q (w 0x297c3a781ef056a 0x14449825b14a2 0x147c0e986c500ee 0xb8403b874f14b2) (w 0x2760f7825b056a 0x23f404e82f90a75 0x96c0f78077056a 0x2761f887ca80ef))) (q (q (w 0x1eea0e9c005120d 0x184c2a5851508c2 0x9f629a8603109e 0x1f0441887dd1421) (w 0x237c13e87c70f72 0x2f449583fd0f9a 0x28fc42f8305055a 0x11a635e881b05b6)) (q (w 0x131e29a87dd1025 0x1f2a234c90508d1 0x1af63db87c509ae 0x11a42678665040d) (w 0x224c0f7821900ee 0x74c52d8137000a 0x11a612d8a5114b2 0x5a635f81690df9))))) (q (q (q (q (w 0x7bc23481710769 0x24ba234ca59000a 0x296c09b84690472 0x228c52c800503a6) (w 0x7bc51f86c483a7 0x6b4496423984b6 0x7bc0ae83b488d3 0x19921daca59000a)) (q (w 0x49a3a7c1ef000a 0x1f32409c09b07fa 0x204c3ed4823947e 0x23b4390814f04fa) (w 0x16bc51f82db10be 0x1d3c10384cf1046 0x11641da816f02e2 0x224c10c80771146))) (q (q (w 0x8e4002825b03de 0x1de0e9846914b2 0x294403b8a3f0e05 0x1f3a03bc1ef04b6) (w 0x96c52a8077147e 0x294c3e7407783de 0x8220e9c20702df 0x224c0f78a5902de)) (q (w 0x28a4005416f800a 0x224c0b781ff0f9e 0x7bc52c81d3000a 0x96c51f80051126) (w 0x7ec005416f83de 0x272c16e88a283a7 0x7ec2184239800a 0xc142d2885e84fb)))) (q (q (q (w 0x295c1b983b58602 0x9f409380c5040e 0x62c449816f0a8a 0x7bc52c86650406) (w 0x8e40028077000e 0x26c0e9812682df 0x1444986650472 0x1f6a0e9c1ef14b2)) (q (w 0x28fc3e4427d8b5e 0x1db22d2c1ef04b6 0x17743dd879711ce 0xfa4377474f8b46) (w 0x290a409c6f50cba 0x236c3a7881310ca 0x116439482a91112 0x81c26781b5147e))) (q (q (w 0x80c0c5816f02e2 0x224c10c80770cca 0x96c0f78a59000a 0x1f320dac5a503a6) (w 0x6d4381872104fa 0x80c0c58171147e 0x1444982190cca 0x74c12d81ef14b2)) (q (w 0x7bc2348a3f0d8a 0x7ec09341b584b6 0x6d43a3800b018a 0x1994101818b0472) (w 0x7bc0028893000e 0x293a0dac07714b2 0x74e2518181063a 0x1f8210cc3e50cf1))))))))) (q (q (q (q (q (q (q (q (w 0x2ec13842398802 0x49c07780c484fb 0x8a432389cb0102 0x7ec03b80071432) (w 0x57452b820706e6 0x1433282030316 0x312077c1ef14b2 0x217c0a78127076a)) (q (w 0xdcc0c584fd01de 0x28fc103820303f6 0x296412d80070cca 0x295c03b800503de) (w 0x1afc2d787c4818b 0x3160da80c481df 0x1e1a0fdc3a30f29 0x289a1b9c38f0aae))) (q (q (w 0xe3e24b85270ada 0x9e21dac2990ac1 0x9a2125c24b0196 0xa74423456d853a) (w 0x131e24884c68b4b 0xbf22d7c17f038d 0x3044bd4647853a 0x1d3e0c885cc8e53)) (q (w 0x15a3c3c1971239 0x6ea2bbc0190aee 0x93c480416582ca 0x204e1d383128377) (w 0x2fc1de4823831e 0x53417d48598746 0xe5c2b980189113 0x14340e58563072a)))) (q (q (q (w 0xa6c481456382e6 0x7600e82788ae7 0xf32449c49f11f1 0x1ac28548bf81be) (w 0x105c214869091b7 0x10643b848e7885a 0x23ee3ca86a10856 0x23ea481c3230781)) (q (w 0x23ac2314907882e 0x108c209875a91d7 0x2522497c551125b 0x118250cc4db0946) (w 0xe041934a298946 0xe062888a18864f 0x128c26b87e704c5 0x1f9e288851302fe))) (q (q (w 0xeec04d831710c5 0x218e28885130772 0x1d9244dc89b08bd 0x21c41944a1987d2) (w 0x10a43ad48718772 0x223c34f4a43882e 0x232a52ac09b0142 0x106c51a48cb9352)) (q (w 0xafc39b4a57949a 0x105c1f2879694b3 0x28d420987b1146a 0xfa447e868c94b7) (w 0x105c4b1841b0d26 0x210c39b8451057e 0x29342a8853314b6 0x296e1b98261052a))))) (q (q (q (q (w 0x1a8c52ec8290bcd 0x297e45187cf059a 0x298638f85310f45 0x29161b989cb1489) (w 0x1e5a531c55b14bd 0x41c091841907d2 0x1f0c47e876d146a 0x19c29786a3008a)) (q (w 0x1f3c32a8721059a 0xb8416f82dd05f2 0xdcc14a8a5b14c6 0x29764518a5c85bb) (w 0x297e2ad8a5b14bd 0x40c04083710245 0x6d447e835d0082 0x14bc35180450f86))) (q (q (w 0x195439082cd10be 0xb8417c82f70f9e 0xa5452d82dd14be 0x66a020c37301ca) (w 0x1140f98203104a 0x14941f481fa8337 0x235400541f382c2 0x11640f9820302d6)) (q (w 0x1dac130819b06e6 0x5ae022886f11fa 0xdf409388ff1489 0x1140b5835f0fe6) (w 0x25cc17b82eb1106 0x2984328886f1396 0x1c7c29787c10f9e 0xb0415f86a106e6)))) (q (q (q (w 0x296c29980410e6e 0xb2c3e74041852a 0x210c39b416b8dca 0x14cc37182bd0337) (w 0xb040cd41f382d6 0x1040b581f30337 0x1542020c53314b6 0xa9c02041f394ae)) (q (w 0x108c2098a348083 0x19e1b9806683f7 0x1fda16ec37310f1 0xdcc0a342f786e6) (w 0x88e1b98222828f 0x220a3e0c37310f9 0xdcc44b47f386e6 0x217e1b9894c8fef))) (q (q (w 0x1d1a179c37305e5 0xdcc005474786e6 0x19961b986648017 0x2243cc3731209) (w 0xdcc4b4400986e6 0x220e1b9897e90fb 0x26ea44bc3731165 0xdcc44248b386e6)) (q (w 0x23fe1b989ca910b 0x250a482c37313ed 0xdcc228494386e6 0x124e1b9849288a3) (w 0x16224a6c37313c1 0xdcc03b458986e6 0x25a61b98a3680ef 0x1eca4b9c3731449)))))) (q (q (q (q (q (w 0xdcc52947b386e6 0x21461b9885092ff 0x5ba4a3c373128d 0xdcc0da416f86e6) (w 0x3161b980c4836b 0x187a1b9c3a30fa1 0x257435249bb84ba 0x2c2fb49419282)) (q (w 0x272e1fe83c08bef 0xbca406c80d08c1 0x9c2ad85571272 0x1c44297878e85e7) (w 0x24e618b89ca8f1f 0x1b92359c41b0d65 0x106c31a49cb906e 0x27de526855113c3))) (q (q (w 0x28963c584270d25 0x13063b684c10d89 0x1c5251bc3e90f29 0x10429d4a459002) (w 0x294e3f387c88083 0x66a52dc797014a 0x9c1e44a5f8a66 0x248c3e643c98046)) (q (w 0x290c3e84a618082 0xfbc3b44a638746 0x299e00585b694cb 0x29a6217841b0eb5) (w 0xf943c94a6b8d3e 0x1a4c21789e094db 0x29be1f5878a93c3 0x104538ca430aa1)))) (q (q (q (w 0x29d6414861094e7 0x1a7c39b86e100ee 0xb9c16682c10596 0x1f343d085310e3a) (w 0x10453987cb0082 0x1444251880c94ef 0x98c2d185dd0f8a 0x298c52a87b7114a)) (q (w 0x144e02082610a26 0x1b8405b80770c21 0xb2c1de869f0e6e 0x203619182cd0582) (w 0xff41e08829061d 0x185c17080770a96 0x1a7c2ed87370dc2 0x28423082c10596))) (q (q (w 0x1af43f384a30136 0x143c40687b7114a 0x1f2c3e682610a22 0xf2428987c50082) (w 0x299402087930746 0x1043d6879314ee 0x106c164869e80ef 0x153c41b89f90dc2)) (q (w 0xf9403b45138aa2 0x28d203bc0410f5a 0x1af62a88a4d082e 0x1f9e29282551295) (w 0x1532406c92300ed 0xfc452248a589ca 0x1de40680770a56 0xc3a406c8010e31))))) (q (q (q (q (w 0x248e49a80090016 0xb3434b494b864a 0x24005861e94ab 0x14bc173871c94c7) (w 0x1f2a53bc7bf0ab6 0x272a53cc0410a26 0x1f3c44386a30592 0x17de00485f69397)) (q (w 0x229253dc80112b5 0x25408548a58846 0x104c1d488d507f6 0xb8438c84550e1e) (w 0x29ec2ad82e705d6 0x14ac2938887114a 0x1a82085c52b142a 0x42c4e548a5857e))) (q (q (w 0xe8c431410b94f2 0xfac3cb4863883e 0x12943d288631397 0x1f3c3dd852902fe) (w 0x1dc08580410f9a 0x14c4400871c8217 0xcc450448638082 0x1c743b4852f0f7e)) (q (w 0x156c3c982e707d2 0x1f2c43187a11392 0x1c2a431c04101ca 0xfa417b8067127e) (w 0xbac17487110c56 0x14ac4e4855b05ce 0x42c431852b142a 0xe8c3f3410b80ee)))) (q (q (q (w 0x1e9446f845511da 0x1f9e02087cd0a52 0xb3435181511315 0x3943f38797006e) (w 0x1043e6810b00ee 0x269c20e84508fcf 0xb8417482f70886 0xf261e4855b05ce)) (q (w 0xb84431c2c10e6d 0x1f9c0cd810a9413 0x1c441d183c8942b 0xf262ad82e712b6) (w 0x1f9a53cc52b04c2 0xbdc4c54a7b8ab6 0x29ec17382e90c56 0x1f9c0728a790762))) (q (q (w 0x29e650a852b00ee 0x98453c80370791 0x14ac03b87e70216 0x54422443c9942a) (w 0x2841e086a306de 0x1f9e51a8a530136 0x1f9c45b83310e11 0x14a43d288df01ca)) (q (w 0x42a3f3c0410f9a 0x28561e487bb14b6 0x108435180a114a5 0x1dc3dd8a150fce) (w 0x156c1e4c3c90216 0xbde17b84428fcf 0xbda50ac0410c9a 0xba450a852b0c56))))))) (q (q (q (q (q (q (w 0x1dc1e487e705ce 0x24188880285ef 0x1044315c41d12d2 0x156c173895b0e22) (w 0xbdc0cd852b006e 0x1de03b810b0792 0x1dc36089910d89 0x96450640778082)) (q (w 0xafc4a186a28217 0x10ac20c80088337 0xec447388fa85ef 0x1f9e2148a628793) (w 0x1b84170846914e9 0xb04165869f0e6e 0x1dc53987cb059a 0x122247dca610082))) (q (q (w 0x250e29081b30216 0x23ea4b4ca470aa1 0x23ec2958a4507e2 0x14b43df48fb94c2) (w 0x14a43ce452d8f42 0x29da296c52d0a4e 0x1e7653088fb0082 0x149c530852b1019)) (q (w 0x254a3cec8fb0f3a 0xb2c39b86e1046e 0x13ac3ad480d8582 0x201e064880691f7) (w 0x1043d6879d14d9 0x254e1f287ac8f3b 0x1caa4c8c3f10f39 0x1cb2506c7950582)))) (q (q (q (w 0x294e3d18a158582 0x14ac53089911489 0x277c091479d8f3a 0x122c1c684869323) (w 0x122e1f5899c871b 0x1cdc44382bf0d3d 0x26763e6855b05c2 0x203416681510d3d)) (q (w 0x1f3403b899d0f96 0x66a020c79d0082 0xa44517873b0caa 0x1dc47688df0366) (w 0xafc342419b8082 0x156c1708705110e 0x8dc3eb480d9002 0x1c14364868505c2))) (q (q (w 0x1c7c16082cb059a 0x14ac03b8801101a 0x1063ce819b0082 0x1de28884a71249) (w 0x1d820cdc03500cd 0x1d8a1eac78907aa 0xf561ea83cf07c2 0xbce06d82f30795)) (q (w 0x1f9a288c0af0c21 0x15363ef854d1406 0x1142359c6b30cfd 0x21ec50e479d949a) (w 0x2400585e88faf 0x197c298866e901b 0x364019806690f7 0x1852492c0f501f6))))) (q (q (q (q (w 0x14bc33a499d8012 0xf843b44a038cbe 0x1d6c1d483c50662 0x21c250ec54f09d6) (w 0x21c61d18a43115a 0x13ec0a3892d0885 0x19f20a3c64d0aae 0x104456c53b0552)) (q (w 0xb6615f82d8925b 0x104496880110f5 0x156417082d890f7 0x200c40d84810cae) (w 0x221c33842d98082 0x215450383e10cae 0x19b403b85df100a 0x23f4333853705b2))) (q (q (w 0x196443d8673125a 0x197c41282a70c6e 0x24b203bc041052a 0x10403b867b14be) (w 0x22b203bc8a10a76 0x10403b8a031002 0x51403340779142 0x25340f242d982a6)) (q (w 0x1dc3e641e58366 0x144a43dc8010c6f 0x29a42a8451380ee 0x21c43d048878d3e) (w 0x144c43d871d0a62 0x156c31b451380ee 0xaf450e86e090e3 0x14c43d081470f5a)))) (q (q (q (w 0x10433c887b0e3a 0x1cdc03b85130f26 0x51e31b887105c2 0x51c3e58a0910e1) (w 0x25320a3c0770f9a 0x14bc4b845138366 0x1de03b81470f7e 0xa0a0a3c2971261)) (q (w 0xa5c0d989cf0216 0x1a2c05788568c6f 0x1cec1e5810b0506 0x23b406d829310fe) (w 0x10433e85290f4a 0x36c14980f500ee 0x10433e85290f4a 0x216a3dfc07711da))) (q (q (w 0x1efc14982d90372 0x195429487a501b6 0x1dc47680410cfa 0x1efe005899c8373) (w 0x25a442bc3e30e21 0x1dc29588010e2a 0x20040dc485b8372 0x5bc414861490e3)) (q (w 0xb2c33086570cb6 0x19ec17382c1059a 0x6e4295865f10b6 0x1d1a0b7c04100ee) (w 0xb2c34a86d9029a 0x1a563d18a53059a 0x28f443dc10b1011 0xa4c012869501b6)))))) (q (q (q (q (q (w 0x14a442d81b905ce 0x183a012c16f00ee 0x1b2417081b51052 0xb3416587050d0a) (w 0x1dc0dc852b0582 0x1dc29580250e3e 0x104c387402590b6 0x55c223844306e2)) (q (w 0x14ac02088710cbe 0x18aa0b7c02500ee 0x110c01b8711134e 0x256c32f871f02ae) (w 0x9403b852b0082 0x1efa012c87102de 0xbcc38c416f8852 0x9429688df0cea))) (q (q (w 0x1dc29985270a56 0x61c30840258082 0x1de05785fc8083 0x1da0dac0b10c21) (w 0x106c0904077817a 0xbce27389748373 0x1cf20cdc0210335 0x95415a827f043a)) (q (w 0x18ae0c7861e8a5b 0x187a312c3130c49 0x42c4744675830e 0x1a5647386928217) (w 0x3dc07a80750445 0x12544db422381b6 0xfe41d7470f889a 0x1c66037804a875f)))) (q (q (q (w 0xd3a07bc02101ed 0x1cf601c8323097e 0x6cc25989a908f1 0xf5c1e7879288f3) (w 0xc7618e8462879f 0x1214414c15d1365 0x41c0dc44858912 0xcb60d2832c8373)) (q (w 0x623f3c4170fcd 0x63c308485b8022 0xc760c0831c90e3 0x1d7a43fc05b0095) (w 0x201c3fc475f834a 0x201e0d2849b08fa 0x4323f7c25d0fdd 0x43615a82bb026e))) (q (q (w 0x10209bc25d0a49 0x6d4138826b04a6 0x20f42fe48ad8ac2 0x23a614f856111bf) (w 0x255a496c32913e5 0x13ac2a94931874a 0x208e41183bc92af 0x22ba4adc323122a)) (q (w 0x179a411c3231046 0x25a614f8561107a 0x1e5a4b8c8470bcd 0x2594336499d87c6) (w 0x15e42e949a787e2 0x26a60c386148ba7 0x17524d9c24f0569 0x229c34f4a0384a6))))) (q (q (q (q (w 0x1a940c585e2914f 0x6440c385d48bc7 0x10436045e38bc6 0xc2418684768083) (w 0x11de0c7800c8613 0x281e1d081b504d5 0x117a504c02f0391 0x299a50ec307061a)) (q (w 0x7d42774a458012 0x296e27486f294a7 0x141c285836b0731 0x297e25581c886d7) (w 0x592530c8a90aa9 0xdec1944165843a 0xca61288a50843b 0x241a1bdc29b04f9))) (q (q (w 0x107c3f349078762 0x269e21e89a68fcf 0x18ea430c02510c1 0x8c4d5463b804a) (w 0x28060a98a009357 0x24fa439c4b310e5 0x942d0493f82aa 0x15a624e85688b43)) (q (w 0x1aca263c527098d 0x14c419646b386fa 0x14c624a875e865b 0x28ea3afc29f1159) (w 0xc3422748ad818a 0x79614881e4889f 0x1632179c18d05e5 0x14bc298458d8972)))) (q (q (q (w 0xd6e26b835a8a63 0x1bfa403c52f100d 0x1d7e36086790ebe 0xeba4bbc00b12ed) (w 0x5b422d4097812e 0xa2e14588f682db 0xc343a6849f08c5 0x16442f7430d860e)) (q (w 0x116e05c8614875f 0x219a2c8c0b70c29 0xc8c25f85ef905e 0x9a4128877e8e9b) (w 0x2dc30f4a3b84e2 0x299e1d3837694a3 0x1fea534c0b90c3d 0x15941fd4a6d849e))) (q (q (w 0xc8449143cd879a 0x29ce3f385509247 0x207a53ac0c50d91 0x18f63b987450c7a) (w 0x29de35084250f5d 0x29e6251817b0385 0x29ee49a800912ed 0x1eb253ec22109fd)) (q (w 0x7ec3d8492f925e 0x254e1f5895283f7 0x243a176c2ed04fd 0xf32487c8cd137e) (w 0x11d427f43a98752 0x13fe28a8a28879b 0x213c30989fd08c1 0x29fe1f48768937f)))))))) (q (q (q (q (q (q (q (w 0x2a0609280710241 0x11ca0f8c15f03e1 0x2d42f34a838f66 0x10ac20c86d4816b) (w 0x2a1e4a58472950b 0x178a544c4d70f19 0xa2413f4a8b8b5a 0xe94087427f849a)) (q (w 0x63c1884a8d874e 0x7c415a4a8f915e 0x4be097810e83e3 0x2a32548c18f0625) (w 0x21fe090812710fe 0x247207bc02301ed 0x8bc53c4a8d8172 0x20541c0853494f3))) (q (q (w 0xc7a1c0c4a30bb6 0x166e01885bb0b36 0x14d2277c35f09dd 0x140c46445bb804a) (w 0x13a40044a938a62 0x2a5e24f8a4e952b 0x286e47f81ed1435 0x5be2a8841702dd)) (q (w 0x22bc3e881891025 0x2a66062865a9027 0x174254dc47512c5 0x134c2a545d18b7a) (w 0x8b440f44d38a7e 0xcec231453f8462 0x5fc226847b118e 0x168c2ee856f094e)))) (q (q (q (w 0x1274504433b90aa 0x91c16b801c9413 0x129c47588c6803b 0x722253c44d0632) (w 0xc4c1dc48c78462 0x24d40058009061e 0x6740ae838c91d7 0x9429486f6833b)) (q (w 0x1c041638682926b 0x2a742da88a4953b 0x1cf40c48310914b 0x2244e0473d8e9a) (w 0x4b4068474d81d6 0xd82068c27904ea 0x270618282fd02a6 0x2a7617380d31479))) (q (q (w 0x78a46ec45511b9 0x27720f1c0390972 0xe8c51c49dd899e 0xe9c5418312953f) (w 0x1ecc4ba4a838a3e 0x2a8650d812292eb 0x2a0a3e1c9630f85 0x21424b1c3a5076e)) (q (w 0x2a0e18282ff05ca 0x28fa551c23305f9 0x137c3a94aa5849e 0x15041ff854a8ea7) (w 0x17be19185ee87ff 0x286c0f68117040d 0xbdc090411791fe 0x2a9e15289c0840f))))) (q (q (q (q (w 0xc1417f823b06c1 0x2aae08a8a1a9553 0x2ab601c82a503cd 0x2abe0a682a5050d) (w 0x36c49e885d05b1 0xebc18f493d8072 0xbfc11e8360875f 0x179a558c2a51382)) (q (w 0x1fd439f4ab39002 0xf5c3fa863e956b 0x8c00187f58c3e 0x2ade4e48027000a) (w 0x31e2fe83d3018d 0x140118003156e 0xc0634ab7804e 0x31e01380050046))) (q (q (w 0x3cc03b82cd0be9 0x14011800302ae 0xec455b86510042 0x3da010c629018e) (w 0x31c01080bf0536 0x140118003156a 0x31c3fa80c7004e 0x9c00280230006)) (q (w 0x1601785d88007 0x212a010c3750715 0x8c1e54077849e 0xf7431f4023804e) (w 0x23f451140238046 0xc326865500c2 0x1932011c0230c66 0x8c30d80031142)))) (q (q (q (w 0x8e40b87c28007 0xcd2013c4750991 0x11d4261406188ea 0x3de23a84c4818f) (w 0x1f0a19ac475066d 0x11d43ec433788aa 0x115623f87c28717 0x1f0a23fc47509f9)) (q (w 0x121c3e144898912 0x6f623a81bc890f 0x1f0a0dfc475037d 0x12d43e144b18962) (w 0x12e625c87c2896b 0x1f0a259c4b30f85 0x12043e144af895e 0x6ce0d987c28903))) (q (q (w 0x1f0a22cc4590f85 0x13ec3e144838906 0xcc619887c28987 0x1f0a0dbc1b70f85) (w 0x6c43e141ad835a 0x131641287c28363 0x1f0a264c86b0f85 0x22bc3e144fb919e)) (q (w 0x176649487c289fb 0x1f0a30dc8fd0f85 0x3743e14629932a 0x18ce44b87c281bb) (w 0x1f0a31fc9b50f85 0x1fa43e144b7896e 0x17b62f687c28c9b 0x1f0a328c86f0f85)))))) (q (q (q (q (q (w 0xa843e14655939e 0x11a623487c28543 0x1f0a3dec4750f79 0x10e43e147d99196) (w 0xe361c687c28873 0x1f0a31bc6370f85 0x16343e141e583ca 0x1fa643987c28b1b)) (q (w 0x1f0a0a3c1470f85 0x11d43c747f59286 0x1f963f287c28f1f 0x1f0a289c5130f85) (w 0x11e43e14485890a 0x14b623a852c88f3 0x1f0a40bc8230f85 0xa2c3e1482391ee))) (q (q (w 0x209654787c28517 0x1f0a0f1c1e30f85 0x6743e1484b91ba 0x1f0e40987c2833b) (w 0x5b2409c47514f9 0x8bc283416d88ea 0x21ae1e2873e88eb 0x21be3828a750d09)) (q (w 0x25f2439ca890f21 0x107c4f94897865e 0x156c49f87f2883f 0x210c39a48af8006) (w 0x233e20d877a9197 0x20ba033c00300cd 0xc1b0482f8006 0xb7600182dc86c3)))) (q (q (q (w 0x1f0210dc0030435 0xc3f947c18006 0x1fde00187f68fe7 0x16242fc00310bd) (w 0xc3a340598006 0xd76001835c8e8f 0x422332c0030cc9 0xc18941098006)) (q (w 0xd8e00183628627 0xc3a18ac0030629 0xc43c430f8006 0x1ab600186ac90f3) (w 0x274243ec00310f9 0xc31948dd8006 0x22ce00188b28c67 0x23fa442c0031109))) (q (q (w 0xc48248f78006 0x916001824491fb 0x287a47fc003142d 0xc24949058006) (w 0x24a6001894c8927 0x25ca2c4c0030b11 0xc428493f8006 0x79600181e490a3)) (q (w 0xb62492c0031249 0xc3eb42d98006 0x144e00185128faf 0x2882312c0030c49) (w 0xc4ad49438006 0x205e0018816929b 0x27024adc00312ed 0xc39e49738006))))) (q (q (q (q (w 0x25de0018a1a8e7b 0x1f0a4bec0031521 0xc55047c38006 0x258e0018962932b) (w 0x45a2f7c0030bdd 0xc55341178006 0x27060018aa8936b 0x24f24e7c0031555)) (q (w 0xc558493d8006 0xe0018a8293a3 0x1f222b6c24f0ad9 0x31408648cb9196) (w 0x24da086c00703de 0x51443c4a17847a 0x15aa4e0c9c112e6 0x170c10685af0056))) (q (q (w 0x168c19785e10ade 0x166406780cd0b3e 0x2942d0886508f6 0x6942268241004a) (w 0x83c0348576841b 0x257c09688c90b5e 0x694120802504f2 0x151c2a787c68aef)) (q (w 0x14e41d984cf0bf6 0x15dc2c98595109e 0x943bc86490b56 0x904130845d02d2) (w 0x2a435f87bd089a 0x15d42dc84e28b2b 0xdb428e80190a8e 0x7dc03485a9099a)))) (q (q (q (w 0x14e423183b30a62 0x160c46485af0aee 0x19242ca856f0bba 0x11740b480250ef2) (w 0x1ef4226824104c2 0x1a605486bf034a 0x4b4107857f01a1 0x161c4af832d1192)) (q (w 0x175c2ef87ed0bc2 0xc642538463005a 0x113412080250ad2 0x192404f8069034a) (w 0x98422e81690ef2 0x15da016c6bf0f7a 0x1fb42b785dd063a 0x219419d859f0b46))) (q (q (w 0x5a43bc8649005a 0x1ef4226826108ba 0xfa4106402d8d7e 0x1de432487bd005a) (w 0x98422e81690d7e 0x4c403d8066805b 0x1d4a034c2ff042e 0x29cc3d741698722)) (q (w 0xcb615384b6842f 0x83219dc8370db5 0xdb630d820d8f7a 0x19c454d861b1431) (w 0x228410b87b10f16 0x117614b88228767 0x21e2231c25b1375 0x6e453144a781ae))))))) (q (q (q (q (q (q (w 0x29c34b814d10ee 0x200438a88650136 0x24ac080885e8373 0x21dc531841b0242) (w 0x26c0538697029a 0x90c15e82630db6 0x6e640281b90e5e 0x6e4012860d0a69)) (q (w 0x1ec433884ab0f16 0x6e61d987ad0f5e 0x5fc0bb833b0f4d 0x6e63d587af0372) (w 0x90e15f89730e5d 0x1a5a19dc7990605 0x90e152890b0486 0x90c42889c50f61))) (q (q (w 0x29bc33881b90d72 0xada0dcc3b30f5a 0x4c4180424386c2 0x6e206fc0df0272) (w 0x95c29241b9842e 0x1e449b43b388b2 0x1e6444082d900de 0x6ac46b892905c6)) (q (w 0xb8c3e041ab854a 0x12de29182d902a6 0x1e2a266c4170aa1 0x15941e344e392ca) (w 0x7d44f687ae8a3b 0x151e19b85248a73 0xa6c41d88470c3d 0x27b22b2c1b90df2)))) (q (q (q (w 0x159429c456983ea 0x1b6c1d0861e8a73 0x1be414d883b0a72 0x85c3c589650372) (w 0x85c48f87ac842f 0x200a0dcc1b90df2 0x2e440b421780c2 0x94c30f4539904a)) (q (w 0x13cc222456584a2 0xb3c4808696888b 0xb3c36d457f8372 0x6e416586da8b2b) (w 0x16e615286068b43 0x22222fdc0b30779 0xe40f24607854a 0x1e6414041e58972))) (q (q (w 0x1ebe126828d1402 0x18ca3dec2c50e5d 0x8543ea47c182a6 0xdec14d8a3f05f6) (w 0x1a5c12782e1029a 0x6e416282cf0e5e 0x1ec42d086f90db6 0x208e0a987f28fab)) (q (w 0xf1242fc8150a69 0x16540dc48778662 0x1fec4a9878a8b2b 0x1be448f82510d2e) (w 0x16543ea86710b42 0x1cbc51f87b08b2b 0x1b6c2ca815f058a 0x168437c82510372))))) (q (q (q (q (w 0x168413786f88b2b 0x240412787bc9203 0x168437c86db1336 0x6e416785950372) (w 0x254c33847bd8db6 0x168437c891f0faa 0x26409480e09203 0x1fac081874b09f6)) (q (w 0x24043c58a690106 0xa41f987650b2a 0x6940d1819f02e6 0x161c0e5802b0386) (w 0x1c5429585350c1a 0x1eb43de81710956 0x8bc2d086f9123e 0x1f5433886db0f56))) (q (q (w 0x17441cc40998d72 0x1cba094c3690062 0x18ac0418099003a 0x1d5c0948a970f4e) (w 0x70c0e587530056 0x161c42785850052 0x183430186090fda 0x1c5429585350c02)) (q (w 0x1e2c3ba87490e52 0x8bc1f984ab1202 0x1ae43de81710db6 0x247c3d687d50ce2) (w 0x1eac0dc85a10df2 0x1b6c0dc82cf0d2e 0x1b6c14c857e803b 0x19d412989010f16)))) (q (q (q (w 0x168437c87bd003a 0x61c14c826c803b 0x6dc4c6409984a2 0x2a0416e812082e7) (w 0x118c30f810305ee 0x1ec20d1c01d018a 0x7aa136c0450fe6 0x80a08dc8f70236)) (q (w 0x266c08d82fb04da 0xa640c8874f0222 0x1be208dc01d046e 0x9b614c81eb8582) (w 0x8dc10f88f7060a 0x7aa16ec01d0372 0x46e0dc82dd0236 0x6e408d826d0925))) (q (q (w 0x187c08182068237 0x8dc02c878b14a2 0x81e0dc801d018a 0x3144bb81030c3d) (w 0x266c3a7426d803a 0x18bc3d642dd803a 0x9b416e86f9040e 0x44408d872f018a)) (q (w 0x295408dc01d046e 0xb843d842078372 0x81c37c829905fa 0x1fc2103c01d046e) (w 0xb1c397426d846e 0x46c34b81b9040e 0x81e16386968237 0xb640d788d910b9)))))) (q (q (q (q (q (w 0xb76019833a835f 0x54c17bc79905f9 0xa2400e84a7060a 0xa24126878312ca) (w 0xcee48f87ad0f16 0xda648f84e30f59 0x20c4c182390a95 0x134430f84d703a6)) (q (w 0x9f40b8818b0e0e 0xb1c34b83690536 0x180c427861309ba 0xcec38a852b0a6a) (w 0x7d43ba87490c82 0x6e42a1878b003a 0x1eac48f87ad0956 0x6e40f5811b0d72))) (q (q (w 0x7e433241eb8f62 0x1cbc42187b083f3 0x29440d141eb83d6 0x1cbc0f5801d018a) (w 0x6e416682c10d2e 0x1c1d388fe8347 0x8e60d186f903d6 0x9f60f78aa50f61)) (q (w 0x68c37c801d0c3e 0x213c27f42398472 0x10ec30b86030a96 0x1c1c295835b09ae) (w 0x25ec48e871502e2 0x1eb408d86b903ea 0x8e41fe81b9123e 0x8e600e81a30df2)))) (q (q (q (w 0x7411c827d14d1 0x8e60d186f903d6 0x1be40f580c1040d 0x6e411c872f0346) (w 0x9f61fe8966840f 0x1be4103856504dd 0x227c2a5433b8346 0x187c26b8317074e)) (q (w 0xcec0b88707149e 0x10ec301884f0c26 0x25ec27c87150a56 0x8e43978543040e) (w 0x1be448f87ad0956 0x740fa81b90346 0x760f5811b0d72 0x1eaa08dc323105d))) (q (q (w 0x2a6c3c2401d803a 0x186a0dcc32d0347 0xf743ae41eb8346 0x81e450866903d6) (w 0xc5c4478a4f0f01 0x26c05083bd0d1e 0x1714402884f10aa 0x1c3445086690b8e)) (q (w 0x14dc24687790746 0x1dcc262877702fe 0x6e435881a3040e 0x1a3c16687808473) (w 0x7418b862d083e 0x123411c83ef0682 0xe141d18537098a 0x1d7401781a3070e))))) (q (q (q (q (w 0x19a40dc86b103d6 0xa5410387731142 0xfa43b7402f8a76 0x2284334875d005e) (w 0xfb43be402f83d6 0x210c39341b9805e 0x1f7c3c087850582 0x17ca0dcc1b9003a)) (q (w 0x944cb81eb90be 0xbc3be87790952 0x1df20dcc1b9099e 0x1dbc017820787ce) (w 0x22bc33441b98372 0x1e144e4876f07d6 0x6e43ae802f0efa 0xcee19884888473))) (q (q (w 0x14121a0c3a310ed 0x22dc49143698c0a 0x1dcc3b783310b1a 0x19a40d183d707c6) (w 0x1df411c801d07e2 0x8e60dc875d005e 0xe1e005800906c9 0x107e20983e30039)) (q (w 0x10a4231c417070d 0x72249c76f0aa2 0x109c00e415182a2 0x1086210801c884f) (w 0x721cdc39b0039 0x109400e44238846 0x107620e801c884b 0x721cfc39f0039)))) (q (q (q (w 0x55c00e439d873a 0x1046208801c82af 0x72209c4130039 0x52400e4415882a) (w 0x50e0a1801c8293 0x720acc1590039 0x112400e415582aa 0x1106220801c8893)) (q (w 0x72221c4430039 0x10f4218401d888e 0x10ce21e84328863 0x289221bc43d086d) (w 0xabc452443d8fce 0xe1488002888f 0x285a148c2931279 0xa940d744a782a6))) (q (q (w 0x1624e8004835f 0xc1443282930e19 0x19a430e8157014e 0x5fc1f183eb084e) (w 0x1b4c41b85530eee 0x142c267822b045e 0x182440285850a0a 0xe1425585350c1a)) (q (w 0x15402980510712 0x941ab835506a6 0x1df411c86b10926 0x55c22440a7805e) (w 0x29e05387788473 0x9c41de8161061d 0x15cc14d883b0746 0x19a431e876f017e)))))))))) (q (q (q (q (q (w 0x1441f883d707c6 0xd541a9805500a6 0x104c1c3449386ae 0x124c24ec5510846) (w 0x23d2249c0a70de2 0x124c3be84dd896a 0x1272053c0a70de2 0x124e053875d07da)) (q (w 0x1bc41f482a30cd1 0x1544231876f0372 0x29e053875d149a 0x68c05384930ef9) (w 0x118e48f86f0814f 0xf32249c4230aa5 0x1f422043cd844e 0x10441c3407d8886))) (q (q (w 0x19c03e8387883a 0x156c2ab8139044e 0x4e63c283a3078e 0x1df2113c1eb0a09) (w 0x2272220c02f0b76 0x264c24ec4b1066e 0x14c02884cf09ae 0xd5c1aa835300aa)) (q (w 0x1d740d180a70f02 0xda422044e38372 0x1f0a1b4c389070a 0x127c3588993070e) (w 0x1d7427183690956 0xbc0dc81a30efa 0xd4c02a805300a2 0xea1c3c35706aa)))) (q (q (q (w 0xd3c1a58195017e 0x14e419184fd102e 0x1ac4150877c8077 0xec3ae84ad0952) (w 0xd2e24683870de2 0x12643be84bd0d61 0xe1c378834b092e 0x1df430d875c8697)) (q (w 0x1ddc24f84a1091e 0xe1c231434b8696 0x89a220c779069f 0x1dcc1c483850a52) (w 0x1de426b834b0272 0x1df2113c0a70f02 0x89e3bb82270882 0x1fcc0ac80730039))) (q (q (w 0x81410588130abe 0x137c11586d3032e 0xe142828979099e 0x1de405387810712) (w 0xd2c1c386f103d6 0xd3c3be87730a52 0x7ae3bc8139044e 0x1d7201dc4b10075)) (q (w 0x1bc40f5803b07b6 0xd3c3be8773070e 0x1e143bc8139044e 0x135c24f85048273) (w 0x29c3c08389070a 0x94c128836483d7 0xd2e1f6875c844f 0x19a21a7c1390646))))) (q (q (q (q (w 0xf5c1f8863d10b2 0xd4c02a805300a2 0xd9609c835706aa 0x1f94414434f869e) (w 0x19a419d85ed0b1a 0x1441eb83f10c7a 0xd541a9805500a6 0x12c419b813906ae)) (q (w 0x1d7419181a309fa 0x6e61a786f10372 0x127c1b483650de1 0x1ddc053878109ae) (w 0x248a1a7c7790372 0x23544914365928a 0x1d74378863d044e 0x127c1f6836907ae))) (q (q (w 0x1441a7877909ae 0xd541a9805500a6 0x29c3c0813906ae 0x26aa053c1b90eee) (w 0x116419884c906ca 0xd3c053851f0346 0x1dcc1eb8138814f 0x29e09c834b014e)) (q (w 0x1df4017c02f08c5 0xf8c1cf40a7814e 0x364033819b06a2 0x1df4053876f0872) (w 0x17b41128331005e 0x4e625884fb066e 0x1dcc05383d30edd 0x4e6017877d0272)))) (q (q (q (w 0x19a405383eb0edd 0x4e6017877d0272 0x29c3b7802f040d 0x1c3209cc1390eba) (w 0x1d7419888091126 0xfac1f3863d0cd2 0x154029805107a6 0x1dbc1ab835506a6)) (q (w 0x7ac2f98815014e 0xbc3be81390eee 0x72017c1a30ef2 0x1492028c39f02b2) (w 0x23f443e405387f2 0x29e022836080ab 0x225209cc1570885 0xbc02b419b805e))) (q (q (w 0x68e01785ca80af 0x15aa0dcc02f0af5 0xbc1ac41eb805e 0x89601785c8840f) (w 0x207a113c02f09b1 0xbc227434b805e 0xd4601787e0869f 0x8321a9c02f0a7d)) (q (w 0xbc2bb420d805e 0xbe017836c86ab 0x13e21abc6090a69 0x16f40d14359817e) (w 0xd0438543658062 0xdb6126852486d3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,12282306720),(2,89464311009554755215458329),(4,14631403667),(5,14631403683),(6,10872832112),(8,10920940892388331929605),(12,9740205143287027277828),(14,13959954528),(16,114912388055181),(17,136904567095398),(18,974901),(19,1117020814115668071),(20,89464347790447414392070149),(22,50779016958413228938289205),(23,338954636355382647159019178244591763791878),(24,11953868503918762827780),(27,995364245246484533),(29,1031441426146566246),(30,109961364504713),(31,109962438246537),(32,9150400302811999830056),(36,108312365498509),(40,13490069600),(41,124259512238235),(42,101167352094877),(43,1783450743219552262),(44,53199119357137855168815157),(47,102816283893919),(48,13423403111),(50,117108458356764),(51,11678236816),(52,855785096149786775),(54,129661463554701342867070988),(59,140200283381914),(62,14765138016),(67,124824616366432827151122451),(75,117661972979867),(76,99517145047188),(78,1135043453861503001),(83,860290344776081549),(85,1703885825068828578298268649308164),(90,1144013822027341973),(98,102815948365981),(99,1117020815994978407),(104,6288235307460345269194200354848786),(110,968384433085374566),(111,819751899406459026),(112,963870386419859607),(113,963870386419851410),(119,1117018063188656233),(123,1117020815994716263),(132,121510733242538),(133,968389380887961753),(134,981887535050760355),(139,8707705472689861042333),(141,1031449123533430937),(148,29017319088586640263872516),(149,94905178111042243969409047),(151,981886984153948306),(155,124258908332179),(156,14765203552),(158,10921269685947455553572),(161,88521357631584),(163,7010586999660439847014),(164,10805829728),(168,10805813344),(170,88520954880096),(171,10805780576),(172,10805715040),(178,100067035119783),(179,14094229667),(180,111228886706580777473515561),(181,139654889570357),(182,125359560679527),(183,139102516346904),(185,1148518522441457766),(205,163424709612943488351884935172),(206,4827778054639216519737397866684518),(209,1783483732595408962),(211,108203030288100962167349295),(212,10847144912193109418018),(213,1044935730206630041),(214,92919941062758),(215,6752301057431852818585),(216,96218610196582),(217,100616656707686),(218,9150400301163202388088),(219,100616522457190),(220,1765436344710070278),(221,959369537316626589),(222,783718705347706983),(223,100067035111527),(233,107599010140682712871411717),(241,60755311598653848641806438),(242,905324141758062694),(245,1841997538375368710),(248,9408695264337355702437),(249,17047724189),(252,842270448708526237),(253,139654957080672),(259,1837526928123854914),(262,17115859179572330054997606062190960646),(264,6752269527286323290248),(265,10920972448372451778596),(267,118211795812455),(268,1116976278525452373),(269,131403519107230),(270,125357748953229),(273,7932928714643803938964),(274,1769972933713297474),(275,7971868421699069449160649796501540),(284,120960238952544),(289,102816283836560),(290,2089104),(292,14499438109751106387972),(293,11437512780695071825939),(310,104465752760489),(318,1711498165360763002),(319,104465887043750),(323,7416419872882147139732),(325,7010587006259187490918),(327,16711606453),(328,968384433085554841),(336,136901345747046),(337,16711590041),(341,136902687924377),(344,828762399142289462),(345,3383611),(362,11437512782895236112425),(363,11437512782895235981337),(364,11678261401),(366,55617340003330373620801673),(374,9408681751889541742758),(377,1139536612960870563),(378,17114259615),(379,101167352119440),(388,13208400242012188368963),(389,15237830327094399754299),(390,13135108667724278554660),(391,13221773458),(392,13355991186),(393,14161297554),(394,15235039378),(398,107598235323386772274356229),(399,1648378493627318318),(403,69219342056131922356371597),(404,959366238043398301),(405,68625756520431550696725227137252343846),(406,16711491686),(407,179226167279687),(408,118210990497894),(409,14362935495),(410,14362927207),(411,15369789542),(413,8560307181928007909478),(416,118211795820646),(421,262470491963644309505084358662),(423,30529029805961730265759748),(424,262470491963644302907209203716),(425,2292174755704602402217194485432326),(426,28319894875150207070679122471971175489453024133124),(427,233104586227816),(428,959366238043398297),(429,127244054745455832122859556),(430,13758644370),(432,12819325072),(433,14698168466),(434,262470492258837264976979705860),(436,7933059318478140932150),(437,7464758664006427647793953608433680),(438,124258908299445),(441,1031445275377049801),(443,1026937827123331220),(445,99516809453721),(448,15532703507747539623977),(453,125359560630375),(454,8781668110260619231334),(455,4464621029227231617069),(460,12396644407632368042000),(461,114912724066400),(462,114912723607648),(463,114912455172192),(464,101167217877155),(468,8117553798961385881752),(470,124259512262803),(471,1328622920084013102),(473,115461003173990),(474,12148088995),(484,121510330073116),(486,16040583271),(487,136353669718103),(490,117661972889697),(511,1711436585126076507),(520,121510733455456),(521,139103053766752),(522,121510732996704),(526,121510330736736),(527,1139532216457437269),(528,121510330343520),(529,139103053652064),(530,121509793472608),(531,139103053258848),(536,9298154428528259072097),(537,8154442781860312612961),(538,774704906203734060),(539,9298154428527721807969),(540,118210990096486),(541,1693419988264558633),(542,1139532208202743836),(545,14765260896),(546,15496341444356620484656),(547,138550545973307),(548,120960239009888),(552,981896881436541108),(554,131407277744230),(556,15235047526),(557,7859128216003466666008),(558,7010587004609315938406),(564,842268249416818790),(570,111225344864161882049978409),(571,1031423831544316016),(572,69217755442460957411967078),(573,31133566412661804620914708),(575,17047609447),(576,131407277514854),(577,131406874861670),(578,70126036357782601903415398),(579,1071984269830963302),(580,1044959371652808806),(581,116561655308313),(585,139104060285024),(590,1062975420436652134),(595,936841641494454412),(599,136904835899494),(600,128108474212454),(601,128108473950310),(602,136904835670118),(603,950360138031833241),(604,128106594902118),(606,136904567070889),(608,1144051210186719272),(609,140203772993638),(610,16711983206),(611,544994935452770340),(614,16980336853),(616,13134590746069945851940),(617,1711436585059000412),(618,13134563722822712401961),(622,136902688022630),(631,130307430506668),(636,99517413482644),(637,1031442525658071142),(638,1031441426146426982),(640,17047609518),(648,9150314730021503279224),(649,824256049930510438),(651,1387176308752285716),(654,968389380820656280),(662,7010605022307299950695),(664,13208364209366676987945),(670,16712007833),(675,125908175700070),(678,139104060350560),(686,12282331180),(688,101167217844387),(689,18481602068265278406380354024298124542616476828670558900109316),(691,14647012050793696116740),(692,16980410413),(694,136901748498596),(695,3481897),(696,3547447),(697,117110136520857),(700,3350793),(702,126033542186047456325828627),(704,1062944630822379665),(705,3481959),(706,3481969),(707,3547433),(708,97318457319579),(709,3252501),(711,3350807),(712,7859042644861767557144),(715,2292179711696774707165239630397465),(716,257507548283359593711190442004),(717,2251609940124371713167009396408324),(718,3350827),(722,136904567070883),(723,1532016),(726,117110337872019),(727,89464348029142592689324040),(729,3350845),(730,102265051390005),(731,109962035609672),(732,8560194570494699421849),(734,3252549),(736,3252551),(742,99517145055380),(745,2760969),(746,94568872820780),(748,115460667629670),(749,3449189),(750,3481957),(752,3383655),(753,815242252061605928),(755,17046978706),(756,125355198398564),(759,8560320691627378376857),(762,89070912028700),(763,119861130395734),(765,959382182505422995),(766,116559105376340),(767,98966919331892),(771,855780697566322841),(775,100066430959670),(776,136350314676344),(777,3416445),(778,89070643593240),(780,138549337931900),(781,16711753830),(784,102258474131485),(786,990909026882715794),(788,1062975419631042662),(792,17114710203),(793,824256598612508774),(794,119860996178004),(795,8449433037409784873062),(797,1396149973036736534),(799,70126036357782601903390822),(801,990909029164671124),(803,136901949825200),(805,1026913082406707240),(806,69218936178212807294337126),(808,17114194022),(810,1031433177661751398),(821,17114316911),(836,13134568228071808999492),(837,1144006124371910775),(840,119860458913820),(842,1139532212229275676),(845,206718655995932),(854,14698373299),(857,9335119975916029411356),(862,17047724245),(871,117661167190137),(874,119860459044908),(886,139651399491609),(889,119860459110452),(900,139651399745657),(903,13134644787066249257001),(908,112161729912969),(913,117657945710677),(921,886458763938104537795170590761),(923,12483231802),(926,8449568162991865798802),(927,963859390900879481),(929,855779048298905753),(931,842273747243368601),(934,100066363891861),(936,117659959255191),(937,111225787599528249327460393),(941,136354073247864),(943,1116958681775538200),(952,138553096503420),(957,14631403632),(959,815240603533221972),(961,1148519072331612310),(963,1031427131153162388),(967,954863184547471444),(972,12819292304),(974,1139530564975902900),(980,104466155479194),(983,6752323575429251383444),(985,1067479020399337635),(991,119860458881048),(992,824256599149453414),(1000,1031445275242807497),(1001,117657945710689),(1003,986403779867271325),(1004,69217792367483099657945190),(1005,4464580470439084851220),(1006,3088741),(1009,206716307038249),(1011,139103053717600),(1012,1031432078418583654),(1014,3383607),(1015,124259512311955),(1017,17114325136),(1018,1044935730877767782),(1019,140200551866512),(1020,886458763938104537794700689430),(1021,959366238378950813),(1022,12483649703),(1023,120960574496915),(1024,2089143),(1025,14430150854),(1026,3547445),(1027,886458767811997358318883889193),(1029,886400735498763035597200613417),(1030,125358956970084),(1031,139104060350621),(1032,14430150806),(1036,15238159079417609338921),(1037,16980287645),(1038,125908175700131),(1040,500914421643819640010762882085025894088710),(1041,140200551653529),(1042,69218862391245859177250918),(1043,7859141737247776358536),(1045,136904567234744),(1046,102265454215226),(1048,206716307120231),(1049,136902688047273),(1050,7859141721854412218504),(1051,16980418733),(1052,815246651652620424),(1053,12147957907),(1054,101167217713299),(1055,1693419988264558693),(1056,120960977641620),(1057,2089147),(1058,15301640250),(1059,125906430894243),(1060,138550947717149),(1061,1062975417483559014),(1062,138550546104379),(1063,3416421),(1064,11879653534),(1065,124259244089522),(1066,11363649243207575085076),(1067,954863184681639990),(1069,49186790657690541945617043362045624329),(1070,100617059377302),(1072,1396149973036736550),(1073,102262970974261),(1074,1387138925356941332),(1075,8560320698775009566884),(1076,117111142949011),(1077,7748524312754874630265),(1078,88521357598816),(1079,6715348961458999623708),(1080,9150616484391481917560),(1081,1026937271662518356),(1082,101167217746067),(1083,118211594494054),(1084,11879686302),(1085,118209782374553),(1086,101167352094880),(1087,4462657539038467159283364202258580),(1088,8560118009301034098824),(1089,71334666952927559860641949),(1090,140200081989792),(1091,139104864895004),(1092,855785096082595993),(1093,104465954103465),(1094,120960709206164),(1096,1139528917520195737),(1099,7261909810680061145029287881261091),(1100,1135044003617357896),(1101,107603732989052392986918980),(1102,8707908163813708046537),(1104,2039961),(1105,104466155413667),(1107,9150400301162933714972),(1108,9335119980317432512564),(1109,107599010140683813456879657),(1110,76774906955189633609343124),(1112,120960977641668),(1113,1148554806325256352),(1114,1139531116543770772),(1116,1031445275242807501),(1117,89464347758918368374235141),(1118,102816686710948),(1119,64987511328610068534067346),(1120,104464947290257),(1121,995382389537726610),(1122,12550856858),(1123,89464680084040121072099336),(1124,89464311135655545251635236),(1125,917562),(1126,11437445230550093021225),(1127,1139532215451099248),(1128,7932928714643804045465),(1129,8707786537483153735837),(1131,855785096552456355),(1133,111225344864159679268397065),(1134,959367887847719060),(1135,7822248249100961259604),(1136,990878239953158284),(1137,16711983305),(1138,7932955736791659724953),(1139,139103053717532),(1140,954862638147510356),(1141,120960910532812),(1142,139650191532151),(1143,139650460254333),(1144,1031423832416952468),(1145,125906229543081),(1146,16712007861),(1147,11678261405),(1148,206716307046455),(1149,9335169524311380041848),(1153,1031445275242733716),(1154,950359038520238226),(1155,995415928467324956),(1156,11437373172956055117849),(1158,13577312604388730216457),(1159,31133566412665653045903401),(1160,7859195782094451409044),(1161,139652809531549),(1162,959374484917485716),(1163,139646097760297),(1164,11437512780696078565398),(1165,32644797613767974040444964),(1167,2039989),(1168,17047691316),(1170,64986551989824697889136788),(1171,104465954087081),(1174,8412706207741372891336),(1175,139104864895072),(1176,139102919499924),(1177,111225344855148633400934441),(1178,117659824758903),(1180,117107921231941),(1181,12550635548),(1183,140200082014365),(1184,1026915284315185189),(1185,7859263336088862007444),(1186,121510733471942),(1187,101165808410761),(1188,107598382910851810972770345),(1189,125908712857797),(1190,1031441426146566292),(1191,7859141738347287961736),(1192,9298154428528259072029),(1194,11812470847),(1195,139102986543277),(1196,2924855),(1197,119860459094162),(1198,1026915276597567525),(1200,105015911219244),(1201,8449568168489692463253),(1204,139650124816537),(1205,14228635732),(1206,14227767359),(1207,17113669695),(1208,1144040211783000210),(1209,102816686669977),(1210,8449590678241492107427),(1211,842268248879898778),(1213,12282405012),(1214,1031440325292630162),(1215,1139541012483776675),(1216,12282405028),(1217,13134568226422339739683),(1218,7261870238004513334668136271986729),(1219,819754096349077556),(1220,12751994929),(1221,990908476992716921),(1222,140200014946470),(1223,1135023662652399641),(1224,76774906955183586295390348),(1226,8117409660680814149772),(1228,1031424932128849948),(1230,139652204798049),(1231,13577600837514064396392),(1232,12148170864),(1233,1031425481885761709),(1234,12148170810),(1235,116558434082913),(1236,6678482553739794333720),(1238,98964436025403),(1239,136351590015096),(1240,1031425481885515820),(1241,104466155479210),(1242,102816149741721),(1243,107599010100150317097525289),(1244,101167217672339),(1246,4169428086949006385193),(1247,126035128867289459990429732),(1248,102816686645401),(1249,2039991),(1251,212947450041573385342862540804),(1253,139652204797977),(1254,120960574709908),(1255,842268248879898773),(1256,102815679905945),(1257,119860459159610),(1258,1022615545308111231649531183145),(1259,7859150744447635071034),(1260,7010591510957521100953),(1261,16712007849),(1262,107603142170822826023886889),(1263,1144017120562225307),(1264,1139532215987372060),(1265,101166412464273),(1266,101166412439697),(1267,1049464070926041191),(1268,2039977),(1269,16980484301),(1270,16980410540),(1271,111225344864159682825420845),(1272,111225344864155832655675433),(1273,120960709206212),(1274,828761849185280169),(1275,139102449279060),(1276,9335169524312118607992),(1277,89464680070535919931039782),(1278,1711436585126092892),(1279,940942028867007175288410570820),(1281,815249950388797484),(1282,32644797613767974376046633),(1283,74960190033175534646796408),(1284,89464311009550906924777497),(1285,1026919682362613907),(1286,1135023666812846133),(1287,990909029164490905),(1288,13134590746619634556964),(1289,13134644792563942072356),(1290,963872583227981877),(1294,1603340847951945795),(1299,13134590743870720876589),(1300,107598567396306946577735716),(1301,8449626711987856973988),(1302,14020088513050473963612),(1303,102816686727334),(1304,1117008714118381652),(1305,114912388489360),(1306,17047437516),(1307,1135023662652006425),(1308,1031441426750709908),(1309,828761848245624916),(1310,855784546460967062),(1312,1031423832416870548),(1313,1139547059999383672),(1314,119860459274312),(1315,1139532216055283766),(1316,102816686710932),(1317,8117486221324723634324),(1318,2072781),(1319,107599010140684363212816420),(1321,130307430383661),(1323,139654957080733),(1324,102262634881053),(1325,8744788135111843749940),(1326,1144018771507519645),(1327,89464975272481545563455496),(1328,9335083946572611223604),(1330,1117002666804518937),(1331,1026937826451816595),(1333,1139547059998621724),(1334,959369537115160733),(1336,139104865656952),(1337,16980287584),(1339,9298154421375527026716),(1340,10920981453922304860198),(1341,14631403698),(1343,1117002666804420633),(1346,995412627181248556),(1347,8707894651365021622436),(1349,7859141737248580796456),(1350,959369537115160723),(1353,7261835532766731215143489757323300),(1354,1067479020399337619),(1355,107599010176718108034105380),(1356,6899816456628497383448),(1357,2089063),(1358,1148518522240049299),(1359,1031442526463664276),(1361,104465954103469),(1366,8560194570494699405465),(1367,905316444371361940),(1369,12282249362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c243cb83410f49 0x1f8c1ef83eb01ca 0x10742088a34870b 0xe9420887d0870f) (w 0x88c058868a8713 0x23b4126828d11a2 0x2fc14d80f48447 0x1c0c11187a4851b)) (q (w 0x283a111c0250a52 0x14d21fcc3230842 0x245c1c2867d0446 0xe1620986348447) (w 0x1e2221ec43d0aa1 0x153c3ca444187be 0x87e10f8066889f 0xe12231c4e1098d))) (q (q (w 0x23821c2c551149a 0x156a24cc0bb008e 0x1f7451444a18fee 0x152c2878515107e) (w 0x12b626b835b0c2e 0x13260a4815900cd 0x1e5a26cc4130aa1 0xcc44a244e39086)) (q (w 0x156144805489ff 0xdec0a681ff0609 0x13d41a941ff8536 0x101c32885311042) (w 0x262c47b815107fe 0x18e43a082990d6a 0x1c443cb878d093e 0x150c2a583fd00aa)))) (q (q (q (w 0x13d63c884e30e56 0x221449f814110f1 0x184c2c282d709ea 0x180c30487ed0bc2) (w 0x1c4429585350c02 0x127c271872b00aa 0x3943cb878d0f22 0x143e163869289eb)) (q (w 0x13d6271872b09ea 0x221416c82e91545 0x1e5c27a866d0536 0x14e641d85fc89eb) (w 0x138c39588750a1d 0x14fe27a8793053a 0x15960a4865100cd 0x17f22b5ca3b0a1d))) (q (q (w 0x1e4c14e83a10a7e 0xa742b544f589ea 0x14fe0cb84e30e56 0xa6451d456b89ea) (w 0x15ee16386930aef 0xff44c582f912d5 0x1a4c2a581ff1476 0x10ec30182c70c26)) (q (w 0x150c295857b0d6a 0x1e4c0cb84e30e56 0x7fe27a87910ad6 0x65c0ff89810e21) (w 0xe8429c41ff89ea 0x1e4a27ac9a70536 0x154420984f511ea 0x7fc3ca84eb0c6a))))) (q (q (q (q (w 0x14941c584548a73 0x94c13487970aae 0xfd427383a10bfa 0xa7427586350aa2) (w 0x7fc3ca87930a72 0x18d42a8841309ea 0x7fe0ff879509d6 0x64442542698a9e)) (q (w 0x127c24b86b50f1a 0x4cc10f438b8956 0x14d429587108267 0xbd43cb421f8512) (w 0x138c163872a85eb 0x1a4a22ac2690f2a 0x1e32273c45500aa 0x13d60b88197149e))) (q (q (w 0x234c11988f71315 0xe0c24c831709ea 0x213c309854b07fa 0x1cac2a185350c06) (w 0x1c4429580470716 0x138c22a869309ce 0x7fc3c882690f2a 0x115605d88e08707)) (q (w 0x13440a883ff06a5 0x1dfc3c686b5024e 0x220c0b881970322 0xb5c286822b11a6) (w 0x1fb442786130b0a 0x14d430086030c12 0x1c4429584550cda 0x1cac31c874100aa)))) (q (q (q (w 0x1e541b3835f09c6 0x7fc3c8838b04d2 0xe0c1b883750722 0x1e54271872b0a1e) (w 0x5344d3435f84d2 0xc14163869302a2 0xe2c10f84e30e56 0x87e134879503fe)) (q (w 0x21e447c82f50e21 0x87e0ff838b043e 0x262c1bd81fd08a9 0x262a0fec23311ee) (w 0x1e3217ac3050536 0xd9e0b8819709a2 0x81411085590f2d 0x10c036834b06ce))) (q (q (w 0x18d2021c6390e82 0x99c2fe8125020a 0xbe4021820b0316 0x534336815111ee) (w 0x24fc3cb40438d26 0x101c33682d70086 0xbd40a8814d07fe 0xe2c1af82d503fa)) (q (w 0x18043f6860b03fe 0x14ac2a583fd109e 0xb1c34980550e22 0x150c10f86030c26) (w 0x138c39582690f2a 0x81409983048087 0xa64136823713ca 0x1a4c02186b50322)))))) (q (q (q (q (q (w 0x138c39581ff058e 0x10e3c882690f2a 0x1b611988f70a1d 0x22cc036893f0a1d) (w 0x1cac2a78795053a 0x10c3c981ff09c6 0x1fcc17e40438f2e 0x1b60a4815910f2)) (q (w 0x153c3ca853f10e5 0x11ca092c043099e 0x21cc19b8629064e 0x4ce02184cf0416) (w 0x4ce099823b0489 0x4cc0fec19710e5 0x10a099c0430f2e 0x148447941fd83fa))) (q (q (w 0x20e2024c04908e6 0x82c0df804900de 0x1262bb8237040a 0x10ec3cb88190c01) (w 0x1e4443980490d6a 0x1cac1238043099e 0x4943c9852b09c6 0x12638881fd0266)) (q (w 0x21ca037c1970c51 0x12412682891346 0x10c267844f0086 0xb144f687948087) (w 0x4a2024c0430dae 0x14344868013067e 0x5ec11781cb08ca 0x17cc2c3884f09b6)))) (q (q (q (w 0x14d41c0860d0c06 0x4c2cd4125893e 0x135423283950726 0x143428381cb0426) (w 0x180c2f98587109e 0x23e41c081250c1a 0x5ec295849f09b6 0x2142009c9bd045e)) (q (w 0x93c17e82ff00be 0x138c39541298532 0x72024c0490267 0x7f622181bf86e2) (w 0x1e4a102c3610569 0x16943c9421f851e 0x12f402442218092 0x20ac02442458f26))) (q (q (w 0x9d2133c793053a 0x28242c987ed12da 0x1e3c12382670ec2 0x69402186d7045e) (w 0x1243c9829d0046 0x1c4412286b50f22 0x1dc3cb4023843e 0x93c13585fd0116)) (q (w 0xa7411080230e56 0x237c33640238f26 0x1e4c14e82210046 0x12642388de8047) (w 0x14cc27f83cf0f11 0x22e1f6876080ef 0x1544526863500ee 0xb1409940238046))))) (q (q (q (q (w 0x10c36b80230f2a 0x10c16786d68047 0x1e54011838480ef 0x10f203bc69300ee) (w 0x210c39541338222 0x1e5402186d7058a 0x1e5c01180770266 0x11e2011c7971536)) (q (w 0x121a021c63701a6 0xea203bc1c3033e 0x2bc2f34133928a 0x2c406987ae843f) (w 0x7ee0fd85508443 0xa641f5853b0f99 0x179a122c9690cfa 0x1e5c14c85ad0ac2))) (q (q (w 0xac4634245848a 0x99e01289188057 0x9a641e83a10bcd 0x1c8213ac1811175) (w 0xafc39d88c5005e 0xf843b688a10cfa 0x20dc3dd865302fe 0x293451a83f70826)) (q (w 0x1f3c2a88a570d46 0x13044ed402f9242 0xbc3cb428f8d8a 0x1f3c19c828f0d7a) (w 0x8bc5028702805f 0x270c3e4829d0e42 0x238c30d87bb0a76 0xbc3728339051e)))) (q (q (q (w 0xbe3e7854f099e 0xc02147c0c513bd 0x1e9208bc1f9022e 0x167c3f68909078e) (w 0x23c044867d10ca 0x2d438185e7015e 0x114390811d0136 0x45c169836105b6)) (q (w 0xa3c4bb80c502e2 0x16041b08a5c811f 0xf9433e408f811e 0x244c3cb80c5043e) (w 0x23c1be8a35082a 0x1f5c053811c815f 0xdf451a83f5015e 0x23e1478977011e))) (q (q (w 0x31445689df12ed 0x11c4c840a7811e 0x1ab412140af818a 0x28d40838995008a) (w 0x23c05389cf015e 0xbe017876c811f 0xad415d82df1185 0x2be1f5867c814f)) (q (w 0xd4205ac2d901f5 0x145422f831d0636 0x45e26989830a96 0x7e642388750bcd) (w 0x15c0cd85c1112d 0x142210fc0cf019a 0x28c4324243863e 0x23c35140a382fa))))))) (q (q (q (q (q (q (w 0xb04166816b0e76 0xac4342416b8a8a 0x16b42fa417d8dce 0x1b60368884851f) (w 0x11ba147c3a1051d 0xa6432c42b1866e 0x8d416c42bb8536 0xb7e14d888885af)) (q (w 0x1aac33f81bb0d69 0x195c54c85908377 0xed42fa42f58cc2 0xc7614d883d0cfe) (w 0xc9e21184130ef5 0x10e40cf80c904cd 0xe9c189433f8676 0xd7e208877a8697))) (q (q (w 0xd9e3c8881b0d39 0x19a1bac3cd0ab5 0xd7a0aac15510da 0xa4c071435f883a) (w 0x3ec07987ff111a 0xf04519805b00f2 0x7740d782dc80b7 0xef41ea40e3852e)) (q (w 0xa5c181815701d6 0x51c06d851303ca 0x148c12c8257061e 0x23040a3c6330f32) (w 0x794173850083cb 0x51c02e81b3071a 0x42e291810b0a42 0x79618a85010719)))) (q (q (q (w 0x79218ac3d10f25 0xa0c069814700ba 0x42c468845d05ce 0x672141c1b3052e) (w 0xa0c0c284590a02 0x42c22e88d105ce 0x17402181b3052e 0xb9c0f24043828e)) (q (w 0xa2c110818711a2 0x51c02e8043049a 0x18ca021c1b3052e 0x10c01981db0fea) (w 0x10e0d9851301c6 0xa5c181821110a1 0xc16b81ae81c7 0xcc3cc82848217))) (q (q (w 0x51e0858297039e 0x3e20c3c7830f99 0x67642e82d9028e 0x62406341af852e) (w 0xd7421b88ea8367 0x1e6407141cf86c6 0xc3c1de831481c7 0x34c14b87a111ae)) (q (w 0x1e640d780eb096e 0x3ae4e1800302a6 0xa5c07580db0339 0x964069818681b7) (w 0xbb43e640eb852e 0x954085829702ba 0x217416c80f0830f 0x61c30840f1852e))))) (q (q (q (q (w 0x1bfc34f8a5901d6 0x70408580eb0082 0x61e17387cc81d7 0x3c406b88510c0e) (w 0x3ac06d87690072 0x144414b88d6833b 0x3ae0c380eb033a 0x1db20c3c2971065)) (q (w 0x61c06d8259153a 0xb9c260419d81d6 0x6742db88d70356 0x61c06d82970382) (w 0x14cc06340db81d6 0x3c2075c0db0086 0x3aa078c0d30166 0x3ea075c10b0312))) (q (q (w 0x3ac559418782ae 0x1e0c3cb40eb81e2 0xa5c0cec25901a6 0x10c0d985fc8357) (w 0x6ac08580db0a66 0x20043cb40eb81d6 0x13425380e28357 0x13614b8287017a)) (q (w 0xb643cc847f0451 0x136021804d02a6 0x61402682e711ad 0xc3c1a3832102be) (w 0x253c08581d103ae 0xe7c071404d852e 0xa4419a834d02ae 0xf5c3d240438086)))) (q (q (q (w 0x10c40080db01c7 0x3ac14881ab009a 0x1360788ab28087 0x2144075c2e513b1) (w 0x42c14b815d1102 0x17f2026c04d01e3 0x10c078804d033a 0x55c0014043852e)) (q (w 0xe06d804307c6 0xa5c0a380ed05b9 0xe085800303aa 0x1b92021c6010a69) (w 0xcdc1b6404d84d2 0x3b615e873681b7 0x1972078c05307f5 0xa2432d867b0596))) (q (q (w 0x24e42a5410b8526 0x57629b86e0828f 0x57e32d88a10dc1 0x119c36a84171161) (w 0x67629d86e0830b 0x1b5a0d5c3dd0db1 0xfa436b41af94e6 0x1b640af88030367)) (q (w 0x24b41b7844883a3 0x10d40a8842113e6 0xfa436b81ab0d8e 0x85c25741ab8672) (w 0x6ac1ee86d90672 0x1b840af829d02ba 0x175a0d5c15f0366 0x113445586e513aa)))))) (q (q (q (q (q (w 0x1b4425d84b50dba 0x1b7c0ae848d0356 0x1b1c12082a70d4a 0x1b8414a86c9053a) (w 0x8340d7415d833a 0x1b8c0af86230672 0xa74363817f02ba 0x6ae37082a70d4a)) (q (w 0x1b4403083dd03a1 0x6120d5c15f0356 0x1b440d9854d09ca 0x14ec0d586dd0976) (w 0x270c364815f0a6e 0x616370815d0dc6 0x1b440af83e9035d 0x57437181850c36))) (q (q (w 0xfbc368415d8dc2 0x1b84471815f02ba 0x105c36a418593da 0x99a0d5c551149a) (w 0xfbc0ae41af834a 0x2564133415d82be 0x186c36e81a51156 0x1b440c286e311c6)) (q (w 0x1b2415386a502ba 0x67414e86c7052a 0x28c10f41b38dc2 0x8c42f088050366) (w 0x246c2eb85df045a 0x123c0d288ab09ae 0x238c30d86dd1282 0x1a9436486c7004a)))) (q (q (q (w 0x6741538295053a 0x1b34311815d0da2 0x614371815f0dc2 0xb840f840a38dbe) (w 0x1b7a0aec6e5049e 0x1a417e415f895a 0x14ac24d880a80d3 0x3c00a81c6830b)) (q (w 0x561f380a2801f 0x110c20e84110da9 0x1842ab84c302aa 0x196c1f683391006) (w 0x28c1ed86d907e6 0x5637280150dae 0x117c344844d063d 0x16e02d844882ab))) (q (q (w 0x1c620cec2511405 0xf0408f86d10642 0x1d4454280bd002a 0x2f407a80fb0aba) (w 0xd141e2411f829a 0x3ec00a83c10da2 0x47c1d1814d017a 0x57c371411f950a)) (q (w 0x213c23284cf101e 0x1b2429585350c06 0x257405184a50aba 0x1b4418b83230dba) (w 0x2f454280150782 0xa6c36382a50d4a 0x203c371415f823e 0x213c23284cf0a92))))) (q (q (q (q (w 0x257425285350c06 0x1b4418b83230dba 0x57c1fe80150782 0xa9414d86a50d8e) (w 0x1b2429580bd023e 0x29b208fc0a30aba 0x2a5a0aec6c702ba 0x180c4278613028e)) (q (w 0x150c36f84d7107e 0x28c2ae86c90a56 0x1b740b8815d0d96 0x1b5c36380c1129a) (w 0x292c097887e828f 0xf041dd8379074e 0x1b8c21689310aaa 0x57436380c1028e))) (q (q (w 0x216c52f412f8dae 0x576279899e828f 0x110a0afc3e30145 0xd405a41b38992) (w 0x1fea01ac29b017e 0x1b1c0ce83b1025e 0x196c1f880a2816b 0x1fca097c19d0ae6)) (q (w 0x16e20cec55b00a2 0x9742ea41d18362 0x67437241d584b6 0x1b8a097c12f03af) (w 0x1b1a0d5c2cd0356 0x4be34081ab025e 0x75440d884d0d95 0x1b2a0d5c0b504c2)))) (q (q (q (w 0x2d4130884d12c2 0x147415b41d5825e 0x1b2c1d181ab03aa 0x47c05a8261109a) (w 0x4bc40d812f0aba 0x26d416b89d0816b 0x1b5c0af81d6823f 0x94c2f140b5816a)) (q (w 0x70414c85cd04d6 0x1b641eb81d6825f 0x1b42051c0a3016a 0x19e200ac0a3002a) (w 0x1122051c3ef07da 0x57418040b580e6 0x57e40d89f682bb 0xe9c1d2897d150d))) (q (q (w 0xafc31041ab8a3e 0x249c411830483ab 0x1a0c15e8015046e 0x75e0e082a5063a) (w 0x1a4a0edc8e70aa1 0x75c32b81db07d6 0xbac42841d78d46 0x1a8a0f2c2ff060a)) (q (w 0xa3c34983e300da 0x111c14c82c5002a 0x1542036c1d70d42 0x2a6c35141d78d2a) (w 0x1b434f832d03e3 0xb64174888a80db 0x2272108c2a503ca 0x45a10bc7d104fa)))))))) (q (q (q (q (q (q (q (w 0x15a08bc54b0a82 0xbbc15a421f8b82 0xdd42ab87028443 0x55428342298e06) (w 0x1bbc114861a82ab 0xeac06f83ca8453 0x1841ee86f7078a 0xa5411483390cba)) (q (w 0x99e1ee822881bf 0x37c24081330de5 0x155c07285370a76 0x1fc03e837105ce) (w 0x156c3f98159003a 0x8a41f782670dee 0x74450865c803b 0x21f400a401d8e06))) (q (q (w 0xfc40ce870281bf 0x7437f83f30dde 0xc5c1fe89fe8267 0x23e2114c3bd0776) (w 0x137c28342678c02 0x1dc4213869084fb 0xa0c2118a768507 0xdf41bf82088507)) (q (w 0x73c0f78109086e 0x64c00a4109951a 0x826297832a839f 0x261412382e10e6d) (w 0x11343f685330ab2 0x14c427987a50946 0x141a142c0cf0bc2 0x260c0cd822d09ee)))) (q (q (q (w 0x128c13a802b09ae 0x15b439b428b834a 0x1bdc0b8857105aa 0x69c4fd81c30bca) (w 0x14bc2518533045a 0xa142c981a5089a 0xb4c32341a7819e 0xcbc42a890f0dee)) (q (w 0x71c002822b01ce 0x9242e081751192 0x69c0dc80570336 0x164c2cf802b04ea) (w 0x33400d81a5050a 0x1625180cf0e8a 0x20f40da887104e1 0xc420cdc29b108e))) (q (q (w 0x256a0d3c00b0012 0x148c1d383a506fa 0x520daca391206 0x1bc00a418d831a) (w 0x6e653887ca80df 0xa0a0e1ca490e6d 0x23412f4249882a 0x97e1e98790811b)) (q (w 0x2ab213ac4131019 0x19820c9c4bf0326 0xe8400a4285917a 0x3740b986148523) (w 0x197433e85290cde 0xf1206ec527004a 0x5ce294866f0a3e 0x149c0b984830aad))))) (q (q (q (q (w 0xf9c33641738cfa 0x934294866f10a6 0x37433380250cba 0x65c00a40dd82e6) (w 0x133c26f847302e7 0x104c21187be832f 0x8bc4f742978aa2 0xb7641b801485af)) (q (w 0x11f41e188070cdd 0x18043f685e10ff2 0x126c29586770876 0x94452042e5834a) (w 0x282400889c685db 0x200c0ce80608023 0xc562f0826685df 0xc763da849b0a62))) (q (q (w 0x15c2e083f3065d 0x33c0668011045a 0x11f401584530c8a 0xc240c285310ff2) (w 0x1fb42f085870496 0xc7421d86010c1a 0xb940d2849b0a56 0xc7e2f0880680af)) (q (w 0xcbc066822d043d 0x1fe4229801f0022 0x92c184818508fa 0xac29587ed0bc2) (w 0x161c1f9849b034a 0x14ac21d86010c1a 0xae1f587908023 0x1b3a066c3890ef5)))) (q (q (q (w 0x28ac066421f9022 0x54015821f0646 0x16fc0b8800102f2 0xfcc074832f038e) (w 0x6c064844b08a6 0x1fe4184818508fa 0x1fb42f085870496 0x126c29586010c1a)) (q (w 0xb940088057034a 0xfc424d852b0a6a 0x4f2000c2e507be 0x461bd82df02e2) (w 0xe5c2e18579028d 0x6e4f8850b065e 0x9c28284cf08dd 0x170c1978339072a))) (q (q (w 0x6c107823103d6 0x6e24d81c10a66 0x126c29587ed0085 0x126c18a8732804f) (w 0x2fc54f402b804e 0x15e24d82668087 0x2fc488897d0779 0x6c3cf40cd8536)) (q (w 0x33437b886502e2 0x1e6c3c487630646 0x7c225853107c6 0x161c402802b025a) (w 0x23e430485850c1a 0x163c06880850106 0xfb423e832f0b86 0x146c295800101ca)))))) (q (q (q (q (q (w 0x17843fc83d7030a 0x9c0d2849b00ae 0x3464ba80148037 0x15c2f088070035) (w 0x3c1aa401b804e 0x15e01186f4801f 0x3a600d83270aa1 0x15c42c3800f10a9)) (q (w 0x14c40bf85e5100a 0x3a43e3400f834a 0xfe4166869c81d3 0x3c3da801b0ece) (w 0x407283db0c92 0x3a43cf825f0936 0x28e41d38476801f 0xa6c12f80bf11ba))) (q (q (w 0x41ed87670dfa 0x3e3cf800f063a 0xaa074c23111b5 0x6c0ab822b12aa) (w 0x15bc1ab402b8002 0x23e2096c49b0a56 0x174c1b5413d8936 0x3a4285833d028e)) (q (w 0x18242f0858508fa 0x14ac015813d0c02 0x407281a50936 0x6096800f0036) (w 0x694000802b0391 0x2212000c12d0936 0x22407d400f8536 0xc7c300401b81f2)))) (q (q (q (w 0x424d802711f2 0x4416087028003 0x161c24d80118d46 0x233416981a50c1a) (w 0xb1c30082470fda 0x1fb446682d30abe 0x427982470c02 0x9c2af80ae804f)) (q (w 0x2334169800109e6 0x9e30082470fda 0x91c3f6896f1199 0xdcc376402b8c02) (w 0x10843e4828b0f76 0x1e5c47780cf0f4a 0xabc000802b0cfa 0x180c427860d0b0e))) (q (q (w 0x69413c86090b0a 0x180418582470fda 0x9c29582730a86 0xd2403c803e8057) (w 0x2f422483c101e6 0xa34341403f8842 0xb0402b8157007e 0x1fb413c80c90382)) (q (w 0xac16382470c02 0x9e29581a5004e 0x2334169866b0001 0xae12386010fda) (w 0x9c2af81fb0f9d 0x2334169800109e6 0x612386010fda 0x401583f10cf9))))) (q (q (q (q (w 0x161c1638010804f 0x126c0d282d30c1a 0x18043f688cd004e 0x22440714011848e) (w 0x9c00083e30f2e 0x52000c0110f9e 0x1c0c14d82690586 0x9c00086a3057e)) (q (w 0x20ec30c40018056 0xc3c066401186b2 0xa6c024883b108e 0xfe099865c8057) (w 0x52024c0bd155d 0xc3c1de40799382 0x33610180148113 0x33e16082cd10dd))) (q (q (w 0xf5c38983ed06d1 0x1c4a071c3e30e22 0xf8c38883d71006 0x38c29980f681d3) (w 0x33c38f40f38382 0x1a14164801505e6 0xd0c0798a39017a 0x1c2c1f8865f01d2)) (q (w 0xf5c38983a307da 0x3da067c3e30e22 0x33c30780b31472 0x1c2c1f8865f0a66) (w 0xf5c38983a307da 0x70407183e30e22 0x213c455871a819f 0x5c428b40e98c06)))) (q (q (q (w 0x28e42f782170136 0x184c07487170236 0x1f8c3068603100a 0xfb438583f10cbe) (w 0x1c441eb87130746 0x1c7a074c0e307c6 0x1c4406780e9148e 0x3a438f855107c6)) (q (w 0x213c44d40cf819e 0x124422685350c06 0xdcc4f98717062e 0xfb43858a47004a) (w 0xf8c38883d70e26 0x12434240e381c6 0x1aa4071871f059a 0x1c441f8865f019e))) (q (q (w 0x1261f6870b07c6 0x7740ef8039018d 0x33e0f68014818f 0xa9403181451249) (w 0x38e45087c480c7 0x1f22074c2cb0f8d 0x8422440f38422 0xa644d64021816a)) (q (w 0x233a05ac5a70e6a 0x2d43e38551085e 0x1f141f88150816b 0x794079867713d2) (w 0x1bf205ac7c9016a 0xb0c15f801513ea 0x1cd44d080b50d3a 0x1a7415f86fd0532))))))) (q (q (q (q (q (q (w 0x1f244218735016a 0x3ce0ce87c8816b 0x25cc094823d06c1 0xb6c29640f7853e) (w 0x15602a801481f7 0xa6c41d83a10019 0x3cc3b3400d802a 0x3ce3c883e307ce)) (q (w 0x3cc08dc91f0f89 0x4f611d8014825b 0x520a2c1910029 0x82c00a41478316) (w 0x616275801482f3 0x520c5c4e90029 0x7d411f4047808e 0x12e0fa804a8323))) (q (q (w 0x520ccc1f50331 0x7bc00a41c7846e 0x7760fa84f08393 0x520f2c2330029) (w 0x11400a41eb8402 0x7b641c8014808b 0x520f7c4f90029 0x1d1c00a405980b2)) (q (w 0x80e43c80148403 0x52105c7430029 0x228c00a420f9346 0x87e1948014842f) (w 0x52116c7b30029 0x23c400a423192fe 0x8de3c380148467 0x52062c0c50029)))) (q (q (q (w 0x23ec00a423b940e 0x92e54a8014847f 0x5212fc4690029 0x1fa400a426792c6) (w 0x9b6136801484d3 0x52086c10d0029 0x7fc00a427986b2 0xa2e147801483ff)) (q (w 0x2132146c9570029 0x23c00a428f83ea 0x42e0fa810a811f 0x520fac1f509dd) (w 0x42400a42af94b6 0x64e0c980148213 0x52007c00f0029 0x8b423740118022))) (q (q (w 0x8b61638736802b 0xb7e30d83ef0ed5 0x1492172c0bf08b5 0x7bc1a542f38696) (w 0xc2e086834a8613 0x27fa18ac309077d 0x20f42f4431d89ae 0xf8c308431f83de)) (q (w 0xf8c2fe4321923e 0xc9e48f8611017e 0xc9c1de83210bf9 0x1afa190c313061e) (w 0x5fc1064327816a 0x7e052847b003e 0x72052c34b026d 0xa0a09bc2c1123e))))) (q (q (q (q (w 0x90438d420d8826 0x2e414885e68507 0x94c05c82328653 0x3460c680d08657) (w 0xcb610082550f81 0x1b4197c93b0d0d 0xfa430d868c80db 0x16d219ac1f10cae)) (q (w 0x29cc19ec6a11086 0x1a34351801d07de 0x7c419a86930c36 0x15420f8c91f0cae) (w 0x7c219ac545041a 0xbf20f8c53b0552 0x37c16c82e303ca 0x107c34842e38526))) (q (q (w 0xd161f586568687 0x1a7c2a88a4d0685 0x16cc103434383e2 0x1514106434785a2) (w 0x7c41f1869e841b 0x8060ab82008693 0x213c4db84e113f9 0x210c343434d8c26)) (q (w 0x1a8c1a1833c86ab 0x1a841628354867b 0x3a1a1c6a30686 0xd241a2800f82ae) (w 0xcf434181f10d3e 0x64a19ec6a30686 0xde40ee4193838e 0x180c42781548687)))) (q (q (q (w 0x1a4a0aac6090b0a 0x75a032c33d00ca 0xfc432b41d7867a 0xd26128881c868b) (w 0xd2185c3a50615 0xe9c4be403580ba 0x1a4c05c85f480bb 0xedc1a44357867a)) (q (w 0xcdc23985f503de 0xcf4349832b02e6 0xe941a485f486b3 0xcac1ac818b0d22) (w 0xcf43498687058a 0x1a8c42185b50d06 0xcbe162832e86b3 0x1a1414c80010cfd))) (q (q (w 0x1a1c22389990516 0x1a6c19e86931276 0xd642a281f10d3e 0x111a000c065065e) (w 0x98419e869303b6 0xa2a032c6a306aa 0xa244c6819f14f2 0x18342c3833d0d26)) (q (w 0x1a640f8869f0d36 0x194341869d0002 0xa6c1a2432f8d46 0x1a1400986930516) (w 0x1a7c34e833d065e 0x1a0c000869903e2 0x13244c4434580ca 0x157c27984c30a0e)))))) (q (q (q (q (q (w 0xd5417c844286ab 0x150c013854b07fa 0x3c14588430d0e 0xcbc1a286850026) (w 0x1a8426b806d0cfe 0x19434186a303ae 0x434c869d093e 0x180c30486130b0a)) (q (w 0x1a7c19e86930d36 0xa6c353400183e2 0xa643744027854a 0x45a032c6210d56) (w 0x6a2036c4d7081a 0x84c26a8983075e 0x180c2c3884f14f2 0x45e26d817b0c1a))) (q (q (w 0x131c2f985070446 0x129426d822f0702 0x24341cc41a982f6 0x67c115850d038a) (w 0x28bc17d85cf0f92 0x1cec0a8822505b6 0x102c20080010632 0xb3c23282c5080a)) (q (w 0x5ec27084d5069a 0x213c30685870eb2 0x71630485850c06 0xf8c1f582010cf9) (w 0x15400082c70e76 0xa2411184a5038a 0xb3c1ab40558f9e 0x83c423897b03f2)))) (q (q (q (w 0xa2412680550f76 0x247c3e640558f9e 0x1b1400987c8838b 0x7c635e87ce83af) (w 0x1f22100c4230519 0x23c39d8543145a 0x1b1411186030c26 0x179a047c1c5048a)) (q (w 0x1b404180a70392 0x213c25287590ca6 0x1b1411186030c26 0x93c00081c5048a) (w 0x179c208810c80db 0x1b43cb8109151a 0x12b44778171049e 0x1b143e7808f0f92))) (q (q (w 0x1b61fe81c5048a 0x1543cb832912f5 0x71412286c50512 0xc5c52787c880ab) (w 0x94c137831502e2 0x213c25285e70172 0x1b143e782230c06 0x23e03681c5048a)) (q (w 0x14641a880cb0af9 0x103c20181130a36 0x27fc22f86890302 0xc2c1dc8317152e) (w 0x26c3e484d711de 0x9e40f780010cfa 0x194c0ad821f04a2 0x184c42784a50eb2))))) (q (q (q (q (w 0x91436282230c06 0x1b43e7808f038a 0x202ac0550e42 0x2bc0e2406d82a2) (w 0xa6c026408f8f2e 0x15602a808f009b 0x152053c6bd0f2d 0x19f40e289cb0d7a)) (q (w 0xfac0e2404d809a 0x3d202ac67d014e 0x2ec05cc187128e 0xf8c05781510536) (w 0x9140eb40af838a 0x13439080af038a 0x6a43e440af8f76 0x91436280af04e6))) (q (q (w 0x2be3dd804d038a 0x416785690f9d 0x1363dd804d015e 0x13414d883b12e1) (w 0x19f202ac055015f 0x1e5c3b687a50086 0xf8c1f683d707e2 0x272a021c04d038a)) (q (w 0x71433e80010182 0xfcc3e8876c8197 0x23c210834b0213 0x10c02680cb05da) (w 0x23e0e2867d0002 0x4047829b03f1 0xe1c084408f809a 0xb3c021824f0616)))) (q (q (q (w 0x1f3c04780af0cfa 0x23bc0e2804d00aa 0x1543e7808f0222 0x714057867d1396) (w 0xbe1f4802e8087 0x13611784df1265 0x1c0a02ac16b0f9d 0x2047c04302d6)) (q (w 0x15438140af8842 0x1e439d40558086 0x32e04781f080f3 0x426164815f0001) (w 0x2065c0cb1339 0x21a439e40c5818a 0x29c02a410d8646 0x15406581fa814f))) (q (q (w 0x1f34047802e80ab 0xafc03c402f80aa 0xaa40f980010592 0x1543e680430e06) (w 0x5ac017867d0f9e 0xbe05380430e06 0xf04021c0bd0001 0x19a02ac3fd0812)) (q (w 0x9d42a84079842a 0xe24068408f8402 0xfc432c40a78646 0x32e3fd8000817b) (w 0x261a068c0c10001 0x8242c94113804a 0x56e250802e82a3 0xba0afc559005d))))))))) (q (q (q (q (q (q (q (q (w 0x444124416b8ab6 0x7600e86fe830f 0x6a620984230bed 0x3820e2c7e711d5) (w 0x386098874d111a 0xbfa098c3eb0881 0x29c39f41c98536 0x2452053c6cf0656)) (q (w 0x5c418b80010182 0x131c226845f058e 0xb14053879b09ae 0x1cb44188603109e) (w 0xf7c1f880e51086 0xfc402b82ef092e 0xbc072803f07d6 0x10742fb40a784c2))) (q (q (w 0xf7c1f881310822 0x1944053879e8183 0x15443d183f10366 0x2852053c0c107be) (w 0x29c01f83df1086 0x29cc3d140a781ca 0xfc41ef8131014e 0x3061f8819c814f)) (q (w 0x4c603e85650885 0x4c4208841d1489 0x304245880300c2 0x1861f983f1014e) (w 0xba053c41d1171 0x130c017406180c2 0x153427281c48183 0x71c3fe80cc8263)))) (q (q (q (w 0x106400040cd83da 0x61e0c38000833b 0x1cda0d9c41b0001 0x58429241c5858a) (w 0x115c0c7886683af 0x49e093800083db 0x8ea007c00f005d 0x10441dd41f1935e)) (q (w 0xa6c0f841f3874a 0x7e618483ba83e3 0xba0fdc631005d 0x84401742019086) (w 0x8462ab802e841f 0xba109c0cf0441 0x1042e642159002 0x1a414040418d82))) (q (q (w 0x1a6144824d04fe 0x19c109c213005d 0x886214828c843f 0x57a111c4110ee1) (w 0x916283823b89e6 0x17ea111c41d0445 0x247c0f842498696 0x3be05a80ee83e3)) (q (w 0xc2a075c29301d5 0x133c0ff4275849e 0xb605a802c83ff 0xb5a00ac18d0029) (w 0xfa400f42798946 0xa061838364803f 0xba145c4ab08e9 0xb84017428d85ce))))) (q (q (q (q (w 0xb6e174802e85af 0xba170c2eb005d 0x40c000402f85e2 0x41608280008207) (w 0x207fc0ff0001 0x46400041018202 0x41e08380008233 0x2173c42f0001)) (q (w 0x11c00042e98856 0x2ee05d8000808f 0x205bc0b70001 0x52c000414d829a) (w 0x53e0a780008297 0x208ac1150001 0x5040004045808a 0x4fe09f80008283))) (q (q (w 0x2175c4150001 0x50c00042ef884a 0x48609080008287 0x2091c1230001) (w 0x4440614001823a 0x47608884368187 0x842088c1110865 0x19a178c50509e6)) (q (w 0x50e221807d0286 0x84610883cd02d5 0x25e2928097056d 0x210211dc23b0a09) (w 0x1140934307833a 0xc2e02281228613 0x43a173c2e70aa5 0x600081791416)))) (q (q (q (w 0x43e152814d0609 0x7218ac1b30aa5 0x1f2a18cc737057a 0x32c2184329838a) (w 0xb6c03340cb823a 0x1b4182411d85c2 0x1f2c1f3876a865f 0x122c1f38666867b)) (q (w 0x1adc1ed86ae868b 0x299c1bb83a3120a 0x7460e882d886a3 0x1e521aac3f10cf5) (w 0xd54086835787c6 0x12ac361849f0f72 0x19ea1acc4a90ed6 0x1dac19d87a307be))) (q (q (w 0x1ee419b848d0952 0x186219dc497093e 0x18620f1c1e30312 0x55c00d81e3035a) (w 0x125c1ac8039054a 0x127c3dc84ab0d86 0xc4a0f1c4a90ed6 0x1e8c19883c50756)) (q (w 0x19ec19d81ad07be 0x12a4361876b03c6 0x1ce20f1c4970956 0x1c0416482bf065a) (w 0xd66060815e8677 0xd860a6829301bd 0x57c18180c10321 0x1e64001829306c2)))))) (q (q (q (q (q (w 0x93419d40c1829a 0x1862060c0c10c66 0x9fc51e81b701a6 0x9e2069c28d049a) (w 0x20fc1c081170be6 0x6460ee82b0822f 0x6de12e825b0bfd 0x96e38f82c50e09)) (q (w 0x94c188852310d5 0x2ec138427f84a2 0xcee146815e8563 0xada1b2c04500cd) (w 0x6cc40640ff81fe 0x3fa1b4c551149a 0x7d4406402f805e 0x44207fc54f149a))) (q (q (w 0x153c0fa8551149a 0x7d611e811c8223 0x1cc20e1c2c50385 0x278a1b5c2d7058a) (w 0xdbe08e836d82b2 0xbf417f81e50991 0xdce09e811c86e3 0x5040a7820305ed)) (q (w 0xa3403440df81be 0xb1c3d4873080d3 0x79410185890282 0xc1217bc2fd05fe) (w 0x1cc409e82c7029e 0xbde17b82d7023a 0x93c02f80790409 0xbfc03d82c50e62)))) (q (q (q (w 0x17e17b836b05fa 0x11e1748047024d 0x84a03cc35900cd 0xfc43db407b849e) (w 0xfac3c64205923e 0x1fb413b80c91022 0xa6435d843b0c02 0x91c1ef879b0a56)) (q (w 0x5ac16982d70e62 0xa2438b891f0f6e 0x2e202fc7b500be 0x2e605d829b02ae) (w 0x1cc213bc05f0ce6 0xa6c13b82c71492 0xa42144c05f0ce6 0x2c42f4829b059e))) (q (q (w 0x9dc02f86730512 0x17c107867284ef 0x6661288198841f 0x83c138826b063e) (w 0xa6c1f1878d017e 0x247c3db805f0ce6 0xfc4339405f84ee 0x83e48f87b70536)) (q (w 0x2fc29182510111 0x16b410286730ae6 0xf8c3c64205841e 0x81648f87b7040a) (w 0x3fe02f80ff0f71 0x17c3dc8205011d 0xafc398405f81fe 0xc54047c16b05ae))))) (q (q (q (q (w 0x1bea07fc05f0df6 0x2034173805f011e 0x80439b408f81fe 0x1bec1b480ff857e) (w 0x4740b5420580be 0x9de08e8300841f 0xf8c144c4130271 0x2034266878d0ce6)) (q (w 0x1e341f5808f030a 0x23c0c2880d099a 0x13cc19d408f840a 0x23c15e8844840b) (w 0x158a047c05f0df6 0xa3417f4291845e 0x81428442e78526 0x17c16086fa840b))) (q (q (w 0x110a02fc08f0f72 0x17c398408f815e 0xdcc17f405f8402 0x534154830505ef) (w 0x4541878642862b 0x84c15c825d0232 0x37a067c217019e 0xb5c15a40df852a)) (q (w 0x146028820e822b 0xc6c2a08543068d 0x213c4ff854b09a6 0xd9409341198c26) (w 0x1bca12ec02f0426 0x17fa14ac2eb05de 0x110a15ac0c50206 0x33c03342b9830e)))) (q (q (q (w 0xa5e14b867a819f 0x64027806b0485 0x9c200cc5750bd6 0x3ba027c0bb0536) (w 0xa7c158406b893e 0xbc10f40ef828a 0x87e1008862805f 0x90e00e83150f96)) (q (w 0x19e410081370e6d 0x19e209bc2430cf6 0x4dc0f8c91f03e2 0x90e10f801c826f) (w 0x1e5400f8a371131 0x7412186c30f96 0x8a14fc13700be 0xa7c48f813714fe))) (q (q (w 0x37c38f405180a2 0x1a438e40df8f96 0x14406f8243123e 0x23e036808e80a3) (w 0x14209bc06d0885 0x741658051811e 0xca214fc06d0572 0x14414f891f0402)) (q (w 0x5f414e871c80a3 0x147c242826e82fb 0xccc10e83bf0c86 0xe6c025421d8996) (w 0x1aa2025c449073e 0xfa444c429f842a 0x85438f401f803e 0x72616b81c88573))))))) (q (q (q (q (q (q (w 0x110a18dc2010459 0x72070c81101c2 0x14448f80ff81fe 0x1074208875a863f) (w 0xc6c028434781c2 0x1bd2028c31f0f96 0xff40a1431f941a 0x80c18f80590232)) (q (w 0x1b416b82e105b6 0x10ec301884f143a 0x16626b84a50a56 0xc04122c22b0489) (w 0x135c304858500b2 0x1294036852b0876 0xb6c0a1405981e6 0x1a9c01b813685b7))) (q (q (w 0x14402f80590d6a 0xff408c4059811e 0x10ec26b898b0c06 0xa6c33180f3094a) (w 0xb84101832f0233 0x8c130806d0a56 0xc7c08c8370863f 0x8c130806d0a56)) (q (w 0xaec17b832e8233 0x1b404780590232 0x1ba202cc05100be 0xc7e0ea8119858e) (w 0x4f40ad436585ae 0xdc415681570602 0xd941398533063e 0x1ba20adc05100b2)))) (q (q (q (w 0xd7c221431f83aa 0x3c163866086bf 0x16602c815b0402 0x56e0b5818705b5) (w 0x3c38082d703a9 0x88c22142db852e 0x56c16d816a8447 0xb14374405980b2)) (q (w 0x56e16b82cb0172 0xb5c0ad82c50cc1 0x17cc0b4823882b7 0x1294256835b07fa) (w 0x17c16586fd02f6 0x620b4c0510172 0x89c0e584d503a6 0x10042f98587109e))) (q (q (w 0x12b41ad860d0c06 0x5ec25284e10876 0xc04115891b0cee 0x1384295866d07ce) (w 0x66331806d02f6 0x8ac025891b0439 0x344180888d024e 0x6405782cb0cba)) (q (w 0x14cc036815b02d2 0x5ec02884e104e6 0x3ca00cc05f00b2 0xb2c02b840d095a) (w 0xd7a025c05f02f6 0x12c1d8812502ae 0x12e028805f0a56 0x5ec20684ad0ced))))) (q (q (q (q (w 0x15c092867680af 0x14429580190096 0x1a9a00cc05f00b2 0xb3c05c404b8596) (w 0x16400c86590096 0x12e0c381388033 0x1e8c27f81bf12a1 0x1e5419e83d30272)) (q (w 0xa5c02581570a66 0x1b0c02f8059137a 0x55c11180510032 0x643e38019052e) (w 0x1c1416086e68033 0x50a025c2d7051a 0x1b9c0478711006e 0xdc4180829303ca))) (q (q (w 0x3c0ab80510096 0xb3410a86e680af 0x111202bc057001e 0x19dc0af84d706b6) (w 0xc0202cc4a50456 0x5fc02c82cd00da 0x197c14680690cba 0x64028805f00ae)) (q (w 0x6f412b8a3c80af 0x79406080d701d6 0xa4c181813d0406 0xa5c38f8157051a) (w 0x15e00c829f00ae 0x6416b828d04b5 0x2e4373405980ae 0x23c08582fe811f)))) (q (q (q (w 0x15c0ab80190596 0x16602b82cf00b2 0x197c16580690cb9 0xae402b801900b2) (w 0x18402840198032 0xb0400e40198032 0xdb416b87370532 0x1460b58019023a)) (q (w 0xbfc17e81490435 0xb1416586e880af 0x23e1c882f080b3 0xbbc0ec84ed02f1) (w 0x23c02284490102 0x135c41f86090b0a 0x214402f80b5093e 0xdb414c811302b2))) (q (q (w 0x14414682e1023a 0xa6402c40518032 0x6416b805106da 0xb1c0324051823a) (w 0xb5c00c836d0382 0x1460b58051023a 0x19ec03089e90f95 0x1460288019054a)) (q (w 0x6202cc2bd0e71 0x660b5805106de 0x14616b84d90f39 0x136448f823f0a9d) (w 0x14600c856900a2 0x1ae299806b00bd 0xb5c14481fd08a1 0x20614d801905f2)))))) (q (q (q (q (q (w 0x22fa047c2c3063d 0x69c0d480090626 0x29341e98a530462 0x13642a785510046) (w 0x1442998081055a 0x5ac00c82e114e6 0x206164801c80a3 0x1bca028c21500a1)) (q (w 0x104c2118065057e 0xb5c14c81c1041a 0x5ac08e807d02d6 0x57a028c01900a2) (w 0x294c09e405780ae 0x5642a78305149a 0x14400c8057023a 0x13cc13c812c8033))) (q (q (w 0x15e0a5802e80a3 0x272032c0bf03f1 0x15c12e407d923e 0x26004832080af) (w 0x154204ec91f14e1 0x15a05ac54f0d66 0x1d6a02bc043139a 0x37432f40b9833a)) (q (w 0x35e1f180188183 0x4fc06ec1010241 0x26005800881d7 0x2e45a864314f5) (w 0xa9417f81f5021d 0x10c1434101829a 0x49616481008217 0x1d7a096c2cf0f95)))) (q (q (q (w 0x70415580e5024a 0x31c0b181d6824b 0xc0c169827b033e 0x17fc06480d910a2) (w 0x1b9c152801b01f2 0x54c107401b8006 0x1fb437b83a30036 0xe450885d707ae)) (q (w 0x1bd429384db0556 0xc373824707c6 0xe3c080811f063e 0x640e08327024a) (w 0x8f4107401b80be 0x17fc06a88348193 0xe8c06480c702ce 0x31e1558039054a))) (q (q (w 0x5c406383d70ded 0xe3c1f186f50036 0x640e08327024a 0x264044401b80be) (w 0x209c05f894301aa 0xf5c16787950f46 0x15a41f18039054a 0x6408081250036)) (q (w 0xe616b83188037 0x175c46481f71291 0x6941d182090b26 0xb2c36187950f46) (w 0xa0c1f183d70092 0x126248844d0306 0x1c6c024802d06cd 0x38c37e802d85ce))))) (q (q (q (q (w 0x53400d801900be 0xaa44de86c08093 0xe60a6803905fe 0x85401c88a10e39) (w 0x2260bd84c68073 0xe404cc38f0d4e 0x6c02f804909b6 0xe416486fc8073)) (q (w 0x12426d80988093 0x6c02f80390102 0x3cc0cc85728073 0xa6c05d87c504e2) (w 0x46c01c4049923e 0xbf401a811c8103 0x246c1f1822b0046 0x1c6c2a784cf0536))) (q (q (w 0xb3c3e3403580d2 0x204193817b006a 0x6c00c805f0092 0x13cc0fd40358072) (w 0x17cc16282790e6e 0x15a43e58a130bb6 0x247c00d86c102f6 0x20602f80350072)) (q (w 0xa6c1f182c50375 0x1b0c01c80190102 0x1b0c167801b0ad2 0x204044801b0ad2) (w 0x6e02f803509b6 0x1b0401ac9e70a79 0x20600d81010073 0x20408f82bd063d)))) (q (q (q (w 0xe600d8039003a 0x176c38e85f30409 0x289c11789bd072a 0xd43e2876909b6) (w 0x70400e801b0032 0xd602f8039092a 0x6402f814d0059 0xc9c37e82c90382)) (q (w 0xfb4377402d806a 0x64016838f0073 0xb601a805f0036 0x53417f81f50609) (w 0x15a407b88490536 0x247c3604035805a 0xd601680350103 0x13c1f183510ec1))) (q (q (w 0x1dac16780190176 0xd42b4802d0036 0xd601a801907da 0x176c2f9804d0f89) (w 0x1363b487cb0e1e 0xfb40bd84630ed5 0x15a401a82a3009a 0x17c00c801b005a)) (q (w 0x7410080ec8037 0xe3c00d8676805b 0xfac084403580be 0xb400d803f006a) (w 0xfc1c780e8806b 0x6c02f802d006a 0x136130817c806b 0xbf4182814f0239)))))))) (q (q (q (q (q (q (q (w 0x26616b81288113 0x50417f40c78e6e 0x8f442880c9823a 0x20406cc2990112) (w 0x20406382c301c7 0x1a44de804c818f 0x17c01a80c70236 0x1a648f87ca809b)) (q (w 0xd42b4804d059e 0x16b44d485cc809b 0xaec1f1866d01a2 0x6c01a83f10cb2) (w 0xd5201ac019009a 0x6401a80c7859e 0xd602685690036 0xd40bd846306a9))) (q (q (w 0x17c00d8569009a 0xaa4360401b8032 0x5740fd4035854a 0x1ce2026c6ab05ae) (w 0xb2c14786c313a2 0xd52074c14d0ad2 0x15a401680190596 0x161c14840e981d2)) (q (w 0x18342f980a9013e 0x20fc1c087db0026 0x3943e384db022e 0x1d543278183004a) (w 0xb2c1aa84a50596 0xb400d801901d2 0x27e164856900be 0x1ba416b824505f5)))) (q (q (q (w 0x20fc3048585058a 0x53401380030226 0xe01f86a709c2 0xfb437a810b0ddd) (w 0xa054c14d07c6 0x1c0402f86fd00d6 0xe016809f0ad2 0x12b42f9843f0ea5)) (q (w 0x3a6252817b0702 0x15a438080030dfa 0x27c016801900be 0x1a9c08f808e8007) (w 0xe04f8003007e 0xcec37383e30025 0xe042f9828b09e6 0x6400186fd09b6))) (q (q (w 0xe04f805f005a 0xa84096402d81c6 0xc00d802d0102 0x364001402d8ad2) (w 0xb6411a81d08103 0x1daa047c4b9050e 0x2fc047809f87da 0xb3c14c83e311d2)) (q (w 0xc01685690032 0x6406380810036 0x2062b4802d0102 0x2fc52482c50d55) (w 0x1b0c14d83e30d6a 0x6400180810ad2 0xb404080bd005a 0x15a43e3402d8032))))) (q (q (q (q (w 0x23e08d80028103 0xb40e082cf0091 0x19da024c0030102 0x23c00c804907e2) (w 0x9ac0cc82708093 0x62040c29b0176 0x15a4034408f8222 0x7ec0e240698006)) (q (w 0x10141a685f100a2 0xb425180030046 0x12400c806900be 0xffc203828080a3) (w 0xd3401484d108ca 0x17c42c3884f0c26 0x128c26d817b0bf2 0x7ec1944029845e))) (q (q (w 0x19e4014827909e6 0xec419c854509ba 0x19e42cb87688053 0x2f414e81c2817b) (w 0x14406880810052 0x5ec0e080030036 0xb411784a309b6 0x124034801900be)) (q (w 0xa014c069059e 0x269c01681c10102 0x1c7a028c0190052 0x344009897b03b6) (w 0xc02f80510762 0x1460248029005a 0x64014808f06ad 0x34c1aa405180a2)))) (q (q (q (w 0xec400985690e3e 0x17c001801b00a2 0x640248029005a 0xa4016804901d2) (w 0x222001c05f0032 0x71c5358013854e 0x4a00dc0b50aa2 0x6c36187cb038e)) (q (w 0xc5444340138006 0xf9431a401b8006 0x6142a881b30f7e 0xc00c801b0a9e) (w 0xc5400f867a8037 0x6c3e5879501be 0xc02f801d0026 0x269c08080b48027))) (q (q (w 0x114000401b8032 0xb5c170811d0406 0xf8c3c840018006 0x7ac13b401f8032) (w 0x27842a98127008a 0x1bd438888550136 0x20fc306880501ae 0x5341718113003e)) (q (w 0x7e00d800300be 0x22409e80c90405 0xa410a82ac8053 0xc00d81c1003e) (w 0x71c087401b8a66 0x4c00d8356803f 0x6e07f80138032 0x1bd2016c20103a9)))))) (q (q (q (q (q (w 0x6c016804987c6 0x76a009c0130032 0x133411086f3005a 0x27a4361401b8006) (w 0x140c51440518f96 0x168c2f085dd0a62 0x5fc42a85990b3e 0x69422682410946)) (q (w 0x160c5498a2880d3 0x16a42d5884f0ade 0xe8c0a84081889a 0x6bc07380050b5e) (w 0x11340d280690102 0xb7c12084a302fe 0xc02887c701be 0x228433d805f0032))) (q (q (w 0x4c00d87010f96 0x1a44e1871e800b 0x1405082df00be 0x1f1c450867b00a2) (w 0x6c38080190f96 0x37410140058026 0x11c18083c90ee2 0x2028c043029a)) (q (w 0x2ac483801713ba 0x1140d08085024e 0xb4c08e88610c76 0x180c3f6884f00a2) (w 0x1f1c41f87db0c02 0x193c1d883610e3e 0x53407280250eaa 0x7c361817f094a)))) (q (q (q (w 0x1c0400180050086 0x602f80130036 0x1400083550031 0x1c02000c0130036) (w 0x3ec1964005805a 0x6c0028000803f 0xf8c0ff40018026 0x7c41f281fe800b)) (q (w 0xc2a78019013a 0x16002854e8027 0x64266800902dd 0x4c00c8005149a) (w 0x6400983f10006 0x1c403a80cc800b 0x9b418282d7023a 0x260a281c70532))) (q (q (w 0x4e044814d05ed 0x1f2c33d801106ad 0x40028019123e 0x4002807d0006) (w 0xa9c33c40018032 0x1962002c0350cb2 0x460098089038e 0xf8c0018005800a)) (q (w 0xb04026401b8032 0x18242c283270c96 0x9c0a680250a6a 0xbd2013c001054a) (w 0x53c067402d8582 0x8a201ac2d70282 0x1efa026c7d30746 0x132028c2b7020e))))) (q (q (q (q (w 0x184c016832709ae 0x9429a8603109e 0x1ac013866d0cba 0xc00d800500be) (w 0x82a002c0190002 0x6e35a872b05ae 0x9e16b803505f5 0x1600180050021)) (q (w 0x2008c2cd0cb9 0x6dc109402d858e 0xc7c16b820b05b2 0xc16686a7005a) (w 0x400280110002 0x4610f8000800b 0xb04465402d803a 0xfb401840358002))) (q (q (w 0x68c13185bd002e 0x11841ff84070a36 0x2a5c25684d1061a 0x5fc01a83e309ae) (w 0x184c427860d100a 0xa4c08985350c06 0x1401684a50032 0x1bd200bc05f0002)) (q (w 0xff420281270086 0xc5c02a86f48063 0x213c4df8a97080a 0x129429a860309ae) (w 0x159c04185fe806b 0x1ba416880c50b62 0x1bac313854b0a86 0x14d4301861309ae)))) (q (q (q (w 0xd4c0958086809b 0x16740aa80ad03d2 0x68c10385eb0b16 0x1a2428c834f044a) (w 0x260c30082b308be 0x152034c603109e 0x91c16a8069062e 0x3f415a86e90a86)) (q (w 0x101c37a80430242 0x60402683fd080a 0x135c4c183ff006a 0x189c37586e70dfa) (w 0x1fb4001814d002e 0x180c309884f0c02 0x6414981130a6a 0x4002802d094a))) (q (q (w 0xb640ae401780be 0xd616b835903f6 0x8ea02ac0b30bfd 0xe419c82810726) (w 0xffc0c0806987c6 0x1bf426b84ad063a 0x134c18f82d7059a 0x161400b8409058e)) (q (w 0x180c304884f0c26 0x414981130a6a 0x17c01684a50032 0x40c1ae4017800a) (w 0x31412a88c500a2 0xb3414682c10cc2 0xc00b865d055a 0xb400085330382))))))) (q (q (w 0x4f40174017800a 0xc5c01382f50c86 0x12b454b866d07fa 0x4c330867707c6) (w 0x14d41608603109e 0xb340bf84a5004a 0x12c43d88e48027 0x13429589350226)) (q (w 0x1294256818102ea 0x4d407a40258dfa 0x47409082fb0406 0xc437a80450086) (w 0x940a683fd080a 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867900),(1,1867821),(2,125356405489688),(4,12148088876),(5,9335043410326734798996),(6,99516070887468),(7,99516070756396),(8,15301804085),(9,3732272888655461425598744748171288),(10,8560320698775344799788),(11,125356742180888),(12,1867872),(13,64078972086775859684671528),(14,12080578612),(15,6899911046515397959724),(16,990901879922860128),(17,14228562004),(18,250477732787234060658443689184467913875484),(20,12348391452),(21,125906229338196),(22,15302295672),(26,111228075175942324088537190),(27,995364245246484533),(28,900818889641566260),(29,1031441426146566246),(30,109961364504713),(31,12080840756),(32,9150400293466150993960),(33,117108257234972),(34,79724055724060),(35,7859236301294742634524),(36,954862085170012212),(39,99516809420828),(41,124259512238235),(42,7859123712403906404404),(43,8117526761967437840412),(44,1135009369000681517),(45,66498779292587901551018080),(46,1031441426817654949),(47,1867876),(48,991257),(49,968366839288766612),(50,990909028157825068),(51,11678236816),(52,33616656474428038576574849893413777978158200815620),(54,10805313564),(55,8707894637618642337836),(59,6004182572265630220899486775189540),(60,104464209018982),(61,102816485335084),(69,954873080286290004),(70,6863008549520194945173),(75,8338892208197959377074),(76,12550840489),(79,1135017065582633057),(81,136349643186249),(82,1017930626324775059),(83,1031441426750742624),(84,455616342354591213659519090716),(87,121510329843740),(91,117107988783132),(92,9150580473189266030620),(93,99516071190556),(96,684613671800193048),(97,954846693886672925),(98,102815276302364),(101,623988580995064616790158245985),(104,117110136283164),(109,1031439775671165030),(112,8117535783462290784352),(117,8117553768172040126492),(119,815244451554623516),(120,1017934476763349170),(130,120406926319644),(132,139093858492461),(134,1031441426146467993),(137,100067638714487),(138,12550815914),(140,837768495126446109),(142,1564816),(144,990879889287708700),(145,990879889287643164),(147,990879888884989980),(151,99517144924204),(152,1139536614437593184),(153,12080021529),(155,14764736540),(160,10805829660),(162,99517145063468),(163,99516876611628),(166,10805780508),(167,10805714972),(171,10805780576),(178,100067035119783),(181,190),(182,125359560679527),(185,125906229436460),(195,121504357154844),(197,130307497500716),(198,125905155678252),(200,76170886956408315099004973),(201,1031434826929086508),(203,69219341984063878125723757),(205,1117018613817221240),(206,121510733455388),(211,14631403719),(213,1062975420436734133),(214,92919941062758),(216,96218610196582),(217,139103053766684),(218,1067479020064022676),(219,102816418258996),(220,136353737048184),(227,11879653420),(228,102816485212313),(231,125905424130092),(238,138554371571757),(241,1134975283939385449),(246,8560320691627378516131),(247,99516742271020),(248,99513855737880),(249,120410818642016),(252,990909028157784108),(256,187),(263,144),(264,103),(266,183),(267,104466155331628),(268,1116976278525452373),(273,1135024214824157280),(278,102262970974237),(281,1031423832416747564),(283,1031427131152957484),(289,12080619640),(292,959374483642327187),(293,1067479020399124524),(303,842266049990410284),(307,8449568168489088360492),(308,1031432078149599276),(314,959382731657486380),(318,111225787599531549472981037),(319,99517816045689),(322,6789217060827823554584),(330,995394480138256412),(343,8744788135111842758700),(344,828761848245592092),(349,101716972601368),(363,1564859),(364,11678261401),(366,16980418604),(370,959366237305085976),(372,121510330736668),(373,121510732496924),(374,125906229420180),(375,121509792972828),(377,124259109585058),(387,120410818641948),(388,8117288049746173591580),(389,8117288053044708474908),(391,13221773458),(392,13355991186),(397,8389591069),(398,940942028867029693286547423300),(404,1135043458022441005),(405,1031441424804110380),(407,101166881701916),(408,118210990497894),(409,14362935495),(410,16979329052),(411,15369789542),(415,767592950393370124673956110389),(416,118211795820646),(417,138554371514413),(418,954873082366861397),(419,74961333875425490328551520),(420,125908175724707),(421,14295916706),(433,14698168466),(462,114912723607648),(470,124259512262803),(473,115461003173990),(487,136353669718103),(511,1711436585126076507),(520,121510733455456),(541,1693419988264558633),(545,14765260896),(548,120960239009888),(578,70126036357782601903415398),(580,1044959371652808806),(585,139104060285024),(590,1062975420436652134),(598,37783396483985288825479204),(600,128108474212454),(601,128108473950310),(610,16711983206),(617,1711436585059000412),(620,16980336736),(637,1031442525658071142),(638,1031441426146426982),(675,125908175700070),(688,101167217844387),(697,117110136520857),(706,3481969),(707,3547433),(748,115460667629670),(766,116559105376340),(767,98966919331892),(776,136350314676344),(777,3416445),(778,89070643593240),(780,138549337931900),(786,990909026882715794),(788,1062975419631042662),(794,119860996178004),(799,70126036357782601903390822),(806,69218936178212807294337126),(810,1031433177661751398),(889,119860459110452),(913,117657945710677),(923,12483231802),(941,136354073247864),(952,138553096503420),(974,1139530564975902900),(1001,117657945710689),(1004,69217792367483099657945190),(1014,3383607),(1015,124259512311955),(1026,3547445),(1042,69218862391245859177250918),(1046,102265454215226),(1053,12147957907),(1059,125906430894243),(1061,1062975417483559014),(1063,3416421),(1064,11879653534),(1067,954863184681639990),(1073,102262970974261),(1074,1387138925356941332),(1083,118211594494054),(1107,9150400301162933714972),(1108,9335119980317432512564),(1114,1139531116543770772),(1153,1031445275242733716),(1167,2039989),(1170,64986551989824697889136788),(1175,139104864895072),(1189,125908712857797),(1214,1031440325292630162),(1223,1135023662652399641),(1234,12148170810),(1235,116558434082913),(1239,136351590015096),(1240,1031425481885515820),(1241,104466155479210),(1244,101167217672339),(1257,119860459159610),(1259,7859150744447635071034),(1269,16980484301),(1276,9335169524312118607992),(1304,1117008714118381652),(1308,1031441426750709908),(1313,1139547059999383672),(1314,119860459274312),(1328,9335083946572611223604),(1330,1117002666804518937),(1333,1139547059998621724),(1337,16980287584),(1341,14631403698),(1347,8707894651365021622436),(1349,7859141737248580796456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xffc26980690639 0x182442786130b0a 0x135c08985350c06 0x129420484ad0302) (w 0xb1c37482d7003e 0x197437e80250382 0x1401680170026 0x4001801900be)) (q (w 0x641f88010800b 0x14072803f000a 0x13c54586b4800b 0x344097401181de) (w 0xaec00886590cda 0xc00281f107c6 0x3433b40118032 0x4e0018005001b))) (q (q (w 0x19409080910bf9 0x51c07a84ad07fa 0x2ec158814d02e2 0x1402f80010536) (w 0x5e00c83e30006 0x9fc06581710959 0x7e418383fd05d2 0x6400b89a701a2)) (q (w 0x7c402f80010a8a 0x4c0088003000a 0x1cac03d82d88023 0xb1c4d285730036) (w 0x14ac060401387c6 0x5141638284802f 0x7c415d80130cb2 0x640088003000a)))) (q (q (q (w 0xb5c10b40138002 0x15cc058872b0bfa 0xb1c0b889a504e2 0xa6c20483e3095a) (w 0xb9200dc1f1001a 0x198413782d7042e 0x102425682c702e2 0x7c433b89a704fe)) (q (w 0x6400880130036 0xc002805f0002 0x47417c83088023 0x4c02380b88027) (w 0xbe41f2879301a2 0x440b5891f0052 0x4e00c8003000a 0x26cc127816d0a49))) (q (q (w 0xb1c39b827505ae 0x4400983e50f26 0xc48f80190002 0x28c443b4001800a) (w 0xfbc3b483d90f42 0x1448f83e50002 0x441f880190022 0x26e402040018032)) (q (w 0x1b0414c8561114e 0x1605b86108007 0x462a881b30f39 0x4e16382010dd1) (w 0x6623883250321 0x8dc19582ed1059 0x152a00dc00101a2 0x189418783fd032e))))) (q (q (q (q (w 0xbb4195801b0a86 0x149200dc00101a2 0x4127826f00ba 0x49c01d8020803f) (w 0x405780d100da 0x2694119402187e2 0x1762012c2c70002 0x5cc13389d7134a)) (q (w 0xb3c01282c70002 0x8609980210402 0x344176832b0c21 0x7c19440258002) (w 0x419b80d1004a 0x5cc27e8a64803f 0x1e82012c2cf0002 0xec3b4834707ba))) (q (q (w 0x7c00080e5004a 0x6200fc021003a 0x3c200cc001066e 0x1daa010c411074a) (w 0x1c043e5803b07e6 0x16a00fc001003e 0x960ab8043015e 0x13f40c680550369)) (q (w 0x72013c001093a 0xb601386ef07da 0xbe0008337150d 0xabc017818d05e5) (w 0x8600083370042 0x9401081b70231 0x1f62010c027005a 0x249442880d50362)))) (q (q (q (w 0x10c0a6806301ea 0x72013c001054a 0xb616782a50152 0x9f40b884f300ed) (w 0x161c2c284fd0962 0xfb430686090dde 0x1bf4117843b0956 0x44c19b802d0d4e)) (q (w 0x1bca016c001003a 0x1541a581f3014e 0x425980190312 0x1ba42c280348033) (w 0x10ec25582c50c12 0x6435386fd09be 0x740898021005a 0x185200cc01f0cba))) (q (q (w 0x41958299108e 0x93c13a85248043 0xae1d8802a805b 0xb1c00d40318002) (w 0x196421d86030c26 0xb4010800d0cc2 0x360008017066e 0x3416282010cc1)) (q (w 0x26c4000400d8cf2 0x15cc16289a4802f 0x3405f829b002e 0x1c02006c019003e) (w 0x3433d80010056 0x2006c215003e 0x65400040178646 0x6e23680008033)))))) (q (q (q (q (q (w 0x200fc46b0001 0x62c0004021864a 0xb60c780008057 0x201ac4710001) (w 0x27e4000403b9152 0x1064238000807f 0x2025c94b0001 0x2094000404d94c2)) (q (w 0x1461258000809f 0x202ac97d0001 0x240c000405b89f6 0x17e326800080bb) (w 0x2031c4fd0001 0x195400040658962 0x1ae314800080d3 0x2038c3370001))) (q (q (w 0x12cc00040759096 0x1ee262800080ef 0x2037c06f0001 0x6ac000407d85ba) (w 0x20e24e80008103 0x2042c5470001 0x28e4000408784d2 0x23e0da80008113)) (q (w 0x2048c18d0001 0x66c0004015802a 0x2860b98000813b 0x2053c1930001) (w 0xd2400040a9839e 0x2b608680008157 0x2058c1ed0001 0x64400040b58262)))) (q (q (q (w 0x606d80008173 0x32010c02103b9 0x6c40f0400d80f6 0x5040a7803d00ce) (w 0x71c0ce81050242 0x2dc04380770096 0x2de0318611007b 0x9205dc04b0069)) (q (w 0x9602180af00ba 0x1c403a80210069 0x28c333402180ee 0x1763e9834100c2) (w 0x6741b1810507f5 0x12c00d40a38696 0x1c4242831100a2 0xa200dc0910152))) (q (q (w 0x1cdc06280b7055a 0xb2c13082cd0582 0x1d6a028c05d001a 0x6c00f83c105d2) (w 0xb2c16680910146 0x24416680048147 0x17402880a30596 0x6b41874005801a)) (q (w 0x1dc043803d0912 0xa407082ad0666 0xb340318071015e 0xb2c006800504c2) (w 0xb340144005801a 0x340548261055a 0x151400682cb000a 0xa6165800c800b))))) (q (q (q (q (w 0xf600280610cf5 0x232028c2010e71 0x22d40428161036e 0x20c00b803b074a) (w 0x94c027401780c6 0x641a58485010a 0x19403180170162 0x174539401780e2)) (q (w 0x1600281b9007a 0x12000c0810001 0x27ac53d4005842a 0x1603d80048077) (w 0xd8c04a80930275 0x149408e806705b2 0xe9401981b1035a 0x71c05d81e703be))) (q (q (w 0x1c415280770152 0x2cc0444033800a 0x121404883a50622 0x1c403280630036) (w 0x1c431f403d800a 0x6741f68a44809f 0x11c019803d00ae 0x15e0028043029a)) (q (w 0xb3402b83ed0e49 0xce019803d0582 0x9202bc4110885 0x960028033059a) (w 0x97c05d87ef061d 0x1c403b80a9010e 0x96012800c8067 0x94019803d013d)))) (q (q (q (w 0x11408e80788067 0x10c0ce80eb024e 0x11c3b88005029a 0x1ce415f8043029a) (w 0x3401280050066 0xf601587708067 0x24400f82490c31 0x15c01e802f0036)) (q (w 0x14012803302ae 0x85c05286108037 0x218c00d807105ae 0x6e00d87cb001a) (w 0xccc03481cd0041 0x2b40a6802705f6 0x6a00fc005054a 0xb2400f40218052))) (q (q (w 0x23c041401f801a 0x5dc432809b013e 0x201416b801f0d86 0x1f1c0f185350c1a) (w 0x3402c800d0a56 0x7e00d80210e3e 0x6c00f80290f95 0x55c1658222803f)) (q (w 0x7c006801b000a 0x6e03e800d842a 0x3401880170071 0xec40068109000a) (w 0x15c05a40178036 0x34002801702ae 0xec4084804c802f 0xeb40558362803f))))))) (q (q (q (q (q (w 0xba010c071074a 0x2c1d3805513d6 0x8402580bf077e 0x9641b14005800a) (w 0x2e1d283b3010a 0x8641682bd0bfd 0x6c006800b003d 0x2c53d401f802e)) (q (w 0x82012c00d0852 0x9412b825904aa 0x7e00b801b003e 0x2c126803b0001) (w 0x600b801f001a 0x6c1d881090019 0x12005c001003a 0x2c000800d1486))) (q (q (w 0x1214035400180f6 0x1603880650662 0x269a005c01900e9 0x40458001014e) (w 0x1e5400086f50596 0x122006c3e30002 0xcfc3c440178002 0x1fb40388065079e)) (q (w 0x5c3c8843b0c02 0x3400086b50226 0x215c1f180010116 0x804008400d8002) (w 0x3400b807d0592 0x460008022801b 0x4200bc3430069 0x1f2006c00d07c6)))) (q (q (q (w 0x3412140118592 0xa00dc00d0f96 0x70400d8099045a 0x7c2001c00d0f96) (w 0x34000879307ca 0x25c0b2805a803f 0x403882d7022a 0x1401680168043)) (q (w 0x16032807100be 0x7c4d780210651 0xe00680030036 0x1da400083e10f25) (w 0x1552001c00d0006 0x5e001800d14d6 0x5c01f81b30aa1 0x74008800d0006))) (q (q (w 0x862001c003001a 0xc0008793013a 0xa542214003801a 0x18d2006c00300da) (w 0xbac1778187006e 0x340018001026e 0x463808013001b 0x3416682bf00a1)) (q (w 0x2e4004400d8022 0x1c400c803506f2 0x26006800b00ee 0x13c18783ad034d) (w 0x19403880a1006a 0x83a005c06f0056 0x5402982eb0616 0x1b4038800b04a2))))) (q (q (q (q (w 0x14391401180ca 0xd1400080230022 0x7ba002c0010046 0x400580070186) (w 0xb3c0008023068a 0x240068003000a 0x104162882c800b 0x3c0e4829b1076)) (q (w 0xc006800502ae 0x6000898e800b 0xa6c41d80410c31 0x3400280010cf6) (w 0x164f584928003 0x1410082c313a5 0x403e833509b2 0xbbc3ad40018006))) (q (q (w 0x4741ce875a800b 0x1124001800102d6 0x260008242800f 0x1f2a003c003000d) (w 0x14a004c0010012 0x48c093832f04ca 0x112408e807300fe 0x2e03682eb02d6)) (q (w 0xc005806d000d 0x1c4005800500e2 0x1600080030012 0x14000831b0f95) (w 0x8540018001125e 0x21100f6 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h63 h64 h66 h96 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1118,Z2335,Z3858⟩,⟨Z386,(R Z1390 u123 123),Z2626,Z3961⟩,⟨Z629,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z2856 u117 117) u120 120),Z4032⟩,⟨Z880,(R u101 Z1941 101),Z3390,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),Z2368,Z3900⟩,⟨Z452,Z1435,Z2659,Z3978⟩,⟨(R Z701 u94 94),Z1749,(R u121 Z2943 121),(R Z4049 u63 63)⟩,⟨Z919,(R Z2060 u120 120),Z3564,Z4144⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1239 57),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3925⟩,⟨Z485,(R u30 Z1507 30),Z2693,Z3996⟩,⟨(R u96 Z787 96),Z1841,(R u57 Z3111 57),Z4085⟩,⟨Z970,(R (R Z2169 u108 108) u122 122),Z3645,Z4160⟩⟩,⟨⟨(R u71 Z328 71),Z1288,(R Z2563 u58 58),Z3944⟩,⟨Z544,(R u96 Z1583 96),Z2771,Z4014⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4105⟩,⟨Z1019,(R u44 Z2234 44),Z3784,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1127 u94 94),Z2345,Z3862⟩,⟨(R u65 Z415 65),(R u96 Z1421 96),(R Z2644 u123 123),Z3966⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),Z2882,Z4037⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),Z3412,Z4132⟩⟩,⟨⟨Z155,Z1177,Z2372,Z3904⟩,⟨Z460,(R u96 Z1439 96),Z2664,Z3982⟩,⟨Z705,(R Z1761 u66 66),(R u57 Z3002 57),Z4055⟩,⟨Z943,(R u121 Z2102 121),Z3574,Z4148⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u57 Z1250 57),(R (R Z2487 u108 108) u128 128),(R Z3931 u120 120)⟩,⟨Z493,(R u30 Z1517 30),(R Z2698 u120 120),Z4000⟩,⟨(R u96 Z794 96),Z1857,(R u30 Z3178 30),Z4089⟩,⟨(R Z995 u28 28),(R (R Z2220 u108 108) u123 123),Z3663,(R (R Z4164 u63 63) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1336 u94 94) u122 122),Z2580,Z3949⟩,⟨(R u44 Z555 44),(R u96 Z1588 96),Z2798,Z4018⟩,⟨(R u65 Z853 65),(R u37 Z1906 37),Z3322,Z4111⟩,⟨(R Z1046 u5 5),(R u44 Z2238 44),Z3818,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2356,Z3868⟩,⟨(R u65 Z424 65),(R u96 Z1425 96),Z2649,Z3970⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57),Z4041⟩,⟨Z901,Z2011,Z3506,(R Z4136 u120 120)⟩⟩,⟨⟨Z163,Z1201,Z2376,Z3914⟩,⟨Z469,Z1473,Z2676,Z3988⟩,⟨(R u71 Z736 71),Z1799,(R u57 Z3015 57),Z4059⟩,⟨Z950,Z2117,Z3601,(R Z4152 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1270 121),(R u57 Z2497 57),Z3936⟩,⟨Z515,(R (R u30 Z1521 30) u32 32),Z2754,Z4005⟩,⟨(R u96 Z800 96),(R Z1869 u108 108),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4096 u120 120)⟩,⟨Z1000,(R u44 Z2225 44),Z3691,Z1000⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1340 u94 94) u122 122),(R Z2591 u122 122),Z3953⟩,⟨Z593,Z1595,(R (R Z2803 u117 117) u120 120),Z4023⟩,⟨Z864,(R u101 Z1933 101),Z3339,Z4115⟩,⟨(R (R Z1072 u69 69) u117 117),(R u44 Z2242 44),Z3827,(R (R Z1072 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),Z2362,Z3881⟩,⟨Z436,(R u96 Z1431 96),Z2654,Z3974⟩,⟨Z682,Z1726,(R u57 Z2926 57),Z4045⟩,⟨(R Z913 u66 66),Z2033,Z3512,Z4140⟩⟩,⟨⟨Z187,Z1220,Z2380,Z3921⟩,⟨Z476,(R (R Z1497 u94 94) u125 125),Z2683,Z3992⟩,⟨(R u71 Z748 71),Z1818,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4063⟩,⟨Z961,(R (R Z2164 u108 108) u122 122),Z3620,Z4156⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1277 121),(R u121 Z2529 121),Z3940⟩,⟨Z526,(R (R Z1577 u32 32) u63 63),Z2765,Z4009⟩,⟨(R u96 Z804 96),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4101 u63 63)⟩,⟨Z1010,(R u44 Z2230 44),Z3776,Z1010⟩⟩,⟨⟨(R u71 Z367 71),(R Z1365 u28 28),Z2616,Z3957⟩,⟨(R Z597 u108 108),(R u96 Z1638 96),(R Z2832 u63 63),Z4027⟩,⟨Z876,(R u101 Z1937 101),Z3359,(R Z4124 u120 120)⟩,⟨Z1103,(R u101 Z2320 101),Z3832,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1123 u94 94),Z2339,Z3859⟩,⟨Z387,(R Z1391 u123 123),Z2632,Z3962⟩,⟨Z631,(R (R u96 Z1657 96) u128 128),Z2863,(R Z4033 u63 63)⟩,⟨Z882,Z1957,Z3397,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),Z2369,Z3901⟩,⟨Z454,Z1436,Z2660,(R Z3979 u63 63)⟩,⟨(R Z702 u94 94),Z1752,(R u121 Z2944 121),Z4052⟩,⟨Z922,(R u121 Z2093 121),Z3568,Z4145⟩⟩,⟨⟨Z247,(R u57 Z1242 57),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3926⟩,⟨(R Z488 u66 66),(R u30 Z1508 30),(R Z2694 u120 120),Z3997⟩,⟨Z788,Z1847,(R u57 Z3112 57),Z4086⟩,⟨(R Z992 u28 28),(R u44 Z2179 44),Z3651,(R Z4161 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3946⟩,⟨Z545,(R u96 Z1584 96),Z2777,Z4015⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),Z3317,Z4106⟩,⟨Z1020,(R u44 Z2235 44),Z3789,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1128 u94 94),Z2346,Z3863⟩,⟨(R u65 Z418 65),Z1422,(R Z2646 u123 123),Z3967⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2884 u64 64),Z4038⟩,⟨Z895,(R u101 (R u71 Z1988 71) 101),Z3415,Z4133⟩⟩,⟨⟨Z158,Z1182,Z2373,Z3906⟩,⟨Z462,Z1440,Z2665,Z3983⟩,⟨(R u7 Z716 7),Z1765,(R u57 Z3003 57),Z4056⟩,⟨Z945,(R u121 Z2106 121),Z3577,(R Z4149 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u57 Z1251 57),Z2488,(R Z3932 u120 120)⟩,⟨Z496,(R u30 Z1518 30),(R Z2699 u120 120),Z4001⟩,⟨Z795,(R Z1865 u108 108),(R (R Z3179 u58 58) u64 64),Z4090⟩,⟨(R Z996 u28 28),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3665,Z4165⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1337 u94 94) u122 122),Z2583,Z3950⟩,⟨Z573,(R u96 Z1589 96),Z2799,Z4020⟩,⟨(R u65 Z854 65),(R u37 Z1908 37),Z3328,Z4112⟩,⟨Z1050,(R u44 Z2239 44),Z3820,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1148 7),Z2358,Z3874⟩,⟨(R u65 Z427 65),(R u96 Z1426 96),Z2650,Z3971⟩,⟨(R u30 Z662 30),(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),Z4042⟩,⟨Z903,Z2025,Z3508,Z4137⟩⟩,⟨⟨Z184,(R u96 Z1210 96),Z2377,Z3916⟩,⟨Z470,Z1487,Z2677,Z3989⟩,⟨(R u71 Z739 71),Z1813,Z3052,Z4060⟩,⟨Z952,Z2126,Z3604,Z4153⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1271 121),(R u57 Z2503 57),(R Z3937 u63 63)⟩,⟨Z522,Z1553,Z2758,Z4006⟩,⟨(R u96 Z801 96),(R u37 Z1873 37),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4098⟩,⟨Z1001,(R u44 Z2226 44),Z3696,Z1001⟩⟩,⟨⟨(R u71 Z364 71),Z1341,(R Z2592 u122 122),Z3954⟩,⟨(R Z594 u108 108),Z1597,Z2806,Z4024⟩,⟨Z865,(R u101 Z1934 101),Z3351,Z4116⟩,⟨(R (R Z1075 u69 69) u117 117),(R u44 Z2243 44),Z3828,(R (R Z1075 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),Z2365,Z3896⟩,⟨Z440,(R u96 Z1432 96),Z2656,Z3975⟩,⟨Z689,Z1729,(R u57 Z2927 57),(R Z4046 u120 120)⟩,⟨(R Z914 u66 66),Z2048,Z3515,Z4141⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1222 96),Z2381,Z3922⟩,⟨Z478,(R (R Z1498 u94 94) u125 125),Z2687,Z3993⟩,⟨(R Z754 u111 111),Z1822,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R Z4064 u63 63)⟩,⟨Z964,(R (R Z2166 u108 108) u122 122),Z3632,(R Z4157 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1279 121),(R Z2537 u117 117),Z3941⟩,⟨Z529,(R u96 Z1580 96),Z2766,Z4010⟩,⟨Z811,(R u101 Z1889 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4102 u63 63)⟩,⟨Z1012,(R u44 Z2231 44),Z3778,Z1012⟩⟩,⟨⟨(R u71 Z368 71),Z1367,Z2618,Z3958⟩,⟨(R Z598 u108 108),(R u96 (R Z1653 u94 94) 96),Z2850,Z4028⟩,⟨Z877,(R u101 Z1938 101),Z3384,(R Z4125 u120 120)⟩,⟨Z1105,(R (R Z2325 u111 111) u125 125),Z3833,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1124 u94 94),Z2341,Z3860⟩,⟨(R u1 Z389 1),(R Z1392 u123 123),(R Z2641 u123 123),Z3963⟩,⟨Z632,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2880 u64 64),Z4034⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),Z3401,(R Z4130 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),Z2370,Z3902⟩,⟨Z456,(R u96 Z1437 96),Z2662,Z3980⟩,⟨(R Z703 u94 94),Z1755,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4053⟩,⟨Z926,(R u121 Z2096 121),Z3570,(R Z4146 u63 63)⟩⟩,⟨⟨Z287,(R u57 Z1245 57),(R (R Z2485 u111 111) u128 128),Z3927⟩,⟨(R Z490 u66 66),(R u30 Z1509 30),(R Z2695 u120 120),(R Z3998 u63 63)⟩,⟨(R u96 Z790 96),Z1848,Z3158,Z4087⟩,⟨Z993,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3653,(R Z4162 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1317,(R Z2567 u58 58),Z3947⟩,⟨Z546,(R u96 Z1585 96),Z2796,(R Z4016 u63 63)⟩,⟨(R u65 Z849 65),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3319,Z4107⟩,⟨Z1021,(R u44 Z2236 44),Z3792,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u7 Z1135 7),Z2348,Z3864⟩,⟨(R u65 Z421 65),Z1423,Z2647,Z3968⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z2885 u64 64),Z4039⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),Z3427,Z4134⟩⟩,⟨⟨Z160,Z1189,Z2374,Z3907⟩,⟨Z466,Z1444,Z2666,Z3986⟩,⟨(R u7 Z722 7),Z1773,(R u57 Z3013 57),Z4057⟩,⟨Z947,(R u121 Z2109 121),Z3579,Z4150⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u121 Z1265 121),(R u57 Z2490 57),Z3934⟩,⟨Z499,(R u30 Z1519 30),(R u37 Z2703 37),Z4003⟩,⟨(R u96 Z796 96),(R Z1866 u108 108),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4091⟩,⟨Z997,(R (R Z2222 u111 111) u123 123),Z3670,(R Z4166 u63 63)⟩⟩,⟨⟨Z360,(R Z1338 u122 122),(R Z2588 u122 122),Z3951⟩,⟨Z577,Z1592,(R (R Z2800 u117 117) u120 120),Z4021⟩,⟨(R u65 Z856 65),(R u37 Z1911 37),Z3331,(R Z4113 u63 63)⟩,⟨Z1051,(R u44 Z2240 44),Z3823,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1158 71),Z2359,Z3875⟩,⟨(R u65 Z430 65),(R u96 Z1427 96),Z2651,Z3972⟩,⟨Z679,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z4043⟩,⟨Z905,Z2028,Z3509,Z4138⟩⟩,⟨⟨Z185,(R u96 Z1213 96),Z2378,Z3919⟩,⟨Z472,(R (R Z1495 u94 94) u125 125),Z2681,Z3990⟩,⟨(R u71 Z742 71),Z1814,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4061 u120 120)⟩,⟨Z956,Z2148,Z3610,(R Z4154 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1274 121),(R u121 Z2516 121),(R Z3938 u63 63)⟩,⟨Z523,Z1564,Z2760,Z4007⟩,⟨Z802,(R u37 Z1879 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4099⟩,⟨Z1008,(R u44 Z2228 44),Z3763,Z1008⟩⟩,⟨⟨(R u71 Z365 71),(R Z1363 u28 28),Z2594,Z3955⟩,⟨(R Z595 u108 108),Z1598,Z2807,Z4025⟩,⟨Z868,(R u101 Z1935 101),Z3352,Z4118⟩,⟨Z1076,(R u101 Z2307 101),Z3829,Z1076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),Z2366,Z3897⟩,⟨Z443,(R u96 Z1433 96),Z2657,(R Z3976 u120 120)⟩,⟨(R Z699 u94 94),Z1732,(R (R u57 Z2929 57) u58 58),Z4047⟩,⟨(R Z916 u66 66),Z2052,Z3525,Z4142⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1225 96),Z2435,Z3923⟩,⟨Z479,(R u30 Z1505 30),Z2688,Z3994⟩,⟨Z776,Z1825,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4080⟩,⟨Z966,(R (R Z2167 u108 108) u122 122),Z3635,(R Z4158 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1280 121),Z2541,Z3942⟩,⟨Z535,(R u96 Z1581 96),Z2767,Z4011⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R (R (R Z3261 u111 111) u125 125) u128 128),Z4103⟩,⟨Z1017,(R u44 Z2232 44),Z3780,Z1017⟩⟩,⟨⟨(R u71 Z369 71),Z1373,Z2619,(R Z3959 u63 63)⟩,⟨Z599,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z2853 u117 117) u120 120),(R Z4030 u120 120)⟩,⟨Z878,(R u101 Z1939 101),Z3385,Z4126⟩,⟨Z1114,Z2329,Z3835,Z1114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1126 u94 94),Z2343,Z3861⟩,⟨Z410,(R Z1393 u123 123),(R Z2642 u123 123),Z3964⟩,⟨Z635,(R u37 (R u1 Z1666 1) 37),(R Z2881 u64 64),Z4036⟩,⟨Z892,(R u37 (R u7 Z1971 7) 37),Z3403,(R Z4131 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),Z2371,Z3903⟩,⟨Z459,(R u96 Z1438 96),Z2663,Z3981⟩,⟨(R Z704 u94 94),(R Z1760 u66 66),(R u57 Z3001 57),Z4054⟩,⟨Z935,(R u121 Z2100 121),Z3572,Z4147⟩⟩,⟨⟨Z293,(R u57 Z1248 57),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3928⟩,⟨(R Z491 u66 66),(R u30 Z1510 30),(R Z2696 u120 120),Z3999⟩,⟨Z791,Z1856,(R u30 Z3167 30),Z4088⟩,⟨(R Z994 u28 28),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3660,(R Z4163 u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1328,Z2579,Z3948⟩,⟨Z548,(R u96 Z1586 96),Z2797,Z4017⟩,⟨(R u65 Z851 65),Z1905,Z3321,(R Z4110 u120 120)⟩,⟨Z1022,(R u44 Z2237 44),Z3811,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),Z2349,Z3866⟩,⟨(R u65 Z422 65),Z1424,Z2648,Z3969⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1692 65) 101),(R u57 Z2919 57),Z4040⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),Z3430,Z4135⟩⟩,⟨⟨Z161,Z1195,Z2375,Z3908⟩,⟨Z467,Z1447,Z2675,Z3987⟩,⟨(R u71 Z733 71),Z1787,(R u57 Z3014 57),Z4058⟩,⟨Z948,Z2112,Z3589,Z4151⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1268 121),(R u57 Z2493 57),Z3935⟩,⟨Z503,(R u30 Z1520 30),Z2753,Z4004⟩,⟨(R u96 Z798 96),(R Z1868 u108 108),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4092⟩,⟨Z999,(R u44 Z2224 44),Z3690,(R Z4167 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1339 u94 94) u122 122),(R Z2589 u122 122),Z3952⟩,⟨Z586,Z1594,(R (R Z2802 u117 117) u120 120),Z4022⟩,⟨Z859,(R u101 Z1932 101),Z3335,Z4114⟩,⟨Z1054,(R u44 Z2241 44),Z3825,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1161 71),Z2361,Z3876⟩,⟨(R u65 Z431 65),Z1428,Z2652,Z3973⟩,⟨Z680,Z1712,(R u57 Z2925 57),Z4044⟩,⟨Z908,Z2031,Z3510,(R Z4139 u63 63)⟩⟩,⟨⟨Z186,(R u96 Z1219 96),Z2379,Z3920⟩,⟨Z473,(R (R Z1496 u94 94) u125 125),Z2682,Z3991⟩,⟨(R u71 Z745 71),Z1817,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4062⟩,⟨Z958,Z2152,Z3613,Z4155⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1276 121),(R u121 Z2523 121),Z3939⟩,⟨Z525,Z1565,Z2764,Z4008⟩,⟨(R u96 Z803 96),(R u37 Z1880 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4100⟩,⟨Z1009,(R u44 Z2229 44),Z3775,Z1009⟩⟩,⟨⟨(R u71 Z366 71),(R Z1364 u28 28),Z2615,(R Z3956 u120 120)⟩,⟨(R Z596 u108 108),(R u96 Z1637 96),Z2813,Z4026⟩,⟨Z875,(R u101 Z1936 101),Z3353,Z4120⟩,⟨(R u30 Z1091 30),(R u101 Z2311 101),Z3830,(R u30 Z1091 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2367,Z3898⟩,⟨Z450,Z1434,Z2658,Z3977⟩,⟨Z700,Z1734,(R u121 Z2942 121),Z4048⟩,⟨Z917,Z2055,Z3563,(R Z4143 u120 120)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1231 u120 120),(R u44 Z2446 44),Z3924⟩,⟨Z482,(R u30 Z1506 30),Z2689,(R Z3995 u120 120)⟩,⟨Z785,Z1831,(R u57 Z3110 57),Z4083⟩,⟨Z969,(R Z2168 u122 122),Z3644,Z4159⟩⟩,⟨⟨(R u71 Z327 71),Z1282,(R Z2562 u58 58),Z3943⟩,⟨Z540,(R u96 Z1582 96),Z2768,(R Z4013 u120 120)⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4104⟩,⟨Z1018,(R u44 Z2233 44),Z3783,Z1018⟩⟩,⟨⟨(R u71 Z370 71),(R Z1389 u123 123),Z2621,Z3960⟩,⟨Z628,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z2855 u117 117) u120 120),Z4031⟩,⟨Z879,(R u101 Z1940 101),Z3386,Z4127⟩,⟨Z1115,Z2332,Z3854,Z1115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
