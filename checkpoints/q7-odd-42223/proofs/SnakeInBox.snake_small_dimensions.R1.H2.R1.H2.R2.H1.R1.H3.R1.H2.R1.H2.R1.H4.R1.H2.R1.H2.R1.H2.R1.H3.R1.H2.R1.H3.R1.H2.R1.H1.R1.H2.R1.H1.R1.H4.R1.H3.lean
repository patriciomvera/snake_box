import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1062946280693907596) (lf 14967087323) (lf 116560447045686)) (node (lf 117108257235091) (lf 855785096552431766) (lf 1071984270166769830) (lf 117108257235091)) (node (lf 120957017735316) (lf 140200551833775) (lf 974899) (lf 120957017735316)) (node (lf 125905692565637) (lf 13758931085) (lf 3178833) (lf 125905692565637))) (node (node (lf 40133852274697) (lf 12819226791) (lf 1576312652513853470) (lf 109964048269376)) (node (lf 100615985504407) (lf 864792845495992488) (lf 128108608659625) (lf 100615985504407)) (node (lf 14966579355) (lf 141300197695649) (lf 7986667575) (lf 14966579355)) (node (lf 1035923583082487970) (lf 51133264076821) (lf 1245208) (lf 1035923583082487970))) (node (node (lf 95117487743109) (lf 97318390276241) (lf 436900847076180048) (lf 123158724870216)) (node (lf 119307817394327) (lf 4094124085) (lf 15906726061) (lf 119307817394327)) (node (lf 123705863954585) (lf 1026937276964864197) (lf 140203773386943) (lf 123705863954585)) (node (lf 101716168335497) (lf 999917878962077846) (lf 117659019165736) (lf 101716168335497))) (node (node (lf 9731940489) (lf 32988906012708) (lf 1876069) (lf 126459138850916)) (node (lf 12550627475) (lf 69823216705591) (lf 1144045712696983726) (lf 12550627475)) (node (lf 1351717) (lf 128107668906183) (lf 3162383) (lf 1351717)) (node (lf 1053937981860438178) (lf 6510288969) (lf 139649520484396) (lf 1053937981860438178)))) (node (node (node (lf 9463472261) (lf 3288719403) (lf 1810525) (lf 126456051843126)) (node (lf 12147957909) (lf 855785096552431766) (lf 7047274597) (lf 12147957909)) (node (lf 2214846491) (lf 9371806279240076607646) (lf 1876149) (lf 2214846491)) (node (lf 8412526040113556504708) (lf 1712209) (lf 3285391) (lf 8412526040113556504708))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 140202833862875) (lf 125357211287616)) (node (lf 118209782145171) (lf 4501284810151336230954) (lf 15638241481) (lf 118209782145171)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 8255283293) (lf 35736342749209)) (node (lf 26940786663461) (lf 50583441154068) (lf 123155503644696) (lf 26940786663461))) (node (node (lf 13758734477) (lf 11879686289) (lf 123710025212121) (lf 117661971955796)) (node (lf 119309428007061) (lf 4362575917) (lf 15906480301) (lf 119309428007061)) (node (lf 15100813465) (lf 1026937276964839556) (lf 1153061708313116862) (lf 15100813465)) (node (lf 8560081976655523119240) (lf 48934106603593) (lf 139649252048936) (lf 8560081976655523119240))) (node (node (lf 11879456905) (lf 12416622757) (lf 6980149284) (lf 11879456905)) (node (lf 120407194820755) (lf 106115691405471) (lf 16040730801) (lf 120407194820755)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 3293455) (lf 55528894341157)) (node (lf 33538393350181) (lf 119311441764553) (lf 1474612) (lf 33538393350181)))) (node (node (node (lf 10000375941) (lf 4228243495) (lf 14832853205) (lf 109963645616186)) (node (lf 12147925125) (lf 101717107974297) (lf 7047274537) (lf 12147925125)) (node (lf 4228112407) (lf 35738289143856) (lf 974951) (lf 4228112407)) (node (lf 100616656707747) (lf 15101206733) (lf 3187075) (lf 100616656707747))) (node (node (lf 92919001391241) (lf 11215841098488869093392) (lf 140202833862815) (lf 1736788)) (node (lf 1253401) (lf 12752216234) (lf 1049465172316979368) (lf 1253401)) (node (lf 53330676293649) (lf 125907840344261) (lf 8188035132) (lf 53330676293649)) (node (lf 216195324652584968) (lf 64877494992983) (lf 94569274638376) (lf 216195324652584968))) (node (node (lf 1433745) (lf 12953460881) (lf 123709890961617) (lf 139652204838996)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 201219084509230) (lf 7969714099905612644488)) (node (lf 106113677861009) (lf 15436792007) (lf 17249067201) (lf 106113677861009)) (node (lf 1400875) (lf 53332287348761) (lf 105564659515436) (lf 1400875))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 1892455) (lf 7674638256168252833928)) (node (lf 14832378011) (lf 140200686117047) (lf 17248886993) (lf 14832378011)) (node (lf 99517413499043) (lf 1794253) (lf 3309863) (lf 99517413499043)) (node (lf 2213825486369090469900) (lf 119311441666201) (lf 123157382692916) (lf 2213825486369090469900)))) (node (node (node (lf 13221666949) (lf 12819243183) (lf 14832804045) (lf 125356808634426)) (node (lf 47832447000599) (lf 106115288703145) (lf 57731139051561) (lf 47832447000599)) (node (lf 12819112095) (lf 106115691389105) (lf 8523800663) (lf 12819112095)) (node (lf 127005875314855) (lf 14027399313) (lf 98966247473176) (lf 127005875314855))) (node (node (lf 900803498022609028) (lf 106114751783081) (lf 1144036915530088606) (lf 1884262)) (node (lf 396334361072533512) (lf 35738222026805) (lf 130857723322538) (lf 396334361072533512)) (node (lf 10805829785) (lf 125907571875973) (lf 69826438225983) (lf 10805829785)) (node (lf 468400752277356552) (lf 122610110881991) (lf 105564391079976) (lf 468400752277356552))) (node (node (lf 2214731785) (lf 3959873587) (lf 9445746397716005191840) (lf 139652339056726)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 16040911023) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 468422745127460872) (lf 3350935) (lf 11208532131)) (node (lf 102815948431523) (lf 6510288981) (lf 117659287601196) (lf 102815948431523))) (node (node (lf 1220629) (lf 531454995955236886) (lf 531485236149411878) (lf 1220629)) (node (lf 14832377997) (lf 105015911309471) (lf 1153052362329948336) (lf 14832377997)) (node (lf 125905692598437) (lf 14027432133) (lf 3260721) (lf 125905692598437)) (node (lf 97318390243469) (lf 123709622395033) (lf 102266795671606) (lf 97318390243469))))) (node (node (node (node (lf 1335429) (lf 1062944631225090188) (lf 14832853147) (lf 117659958689846)) (node (lf 12147925139) (lf 104465954168998) (lf 127558852591782) (lf 12147925139)) (node (lf 120957017735308) (lf 140200551833759) (lf 1007667) (lf 120957017735308)) (node (lf 125906229436549) (lf 15906611405) (lf 3277151) (lf 125906229436549))) (node (node (lf 40134926082057) (lf 16040583343) (lf 1576329145255452702) (lf 116561118134336)) (node (lf 118208171548823) (lf 833265998702641304) (lf 15638257865) (lf 118208171548823)) (node (lf 12819095703) (lf 869299194036617376) (lf 1040507) (lf 12819095703)) (node (lf 1035927981531660455) (lf 6174736469) (lf 109961363914776) (lf 1035927981531660455))) (node (node (lf 11611021453) (lf 11879686313) (lf 436900847076180000) (lf 125357748158536)) (node (lf 119307280507017) (lf 4094124077) (lf 130307900350637) (lf 119307280507017)) (node (lf 123708011454623) (lf 954875284611965060) (lf 140754603065566) (lf 123708011454623)) (node (lf 97318121808009) (lf 122060220711062) (lf 123156577386536) (lf 97318121808009))) (node (node (lf 10805715085) (lf 32988906012692) (lf 59930430971941) (lf 139653278580836)) (node (lf 14698111123) (lf 96114251522628260181950494) (lf 16040960233) (lf 14698111123)) (node (lf 29140078370853) (lf 114912455598217) (lf 3211535) (lf 29140078370853)) (node (lf 1053944579064422562) (lf 6510288921) (lf 100067638165556) (lf 1053944579064422562)))) (node (node (node (lf 10000343173) (lf 3288719399) (lf 6510321749) (lf 139650191573046)) (node (lf 14295441557) (lf 104465886920854) (lf 57731273498697) (lf 14295441557)) (node (lf 2214846487) (lf 1581121) (lf 1745077) (lf 2214846487)) (node (lf 1368103) (lf 53331750363153) (lf 3309935) (lf 1368103))) (node (node (lf 92919001325701) (lf 35737416605737) (lf 123710025195679) (lf 126456722931776)) (node (lf 819742003801809042) (lf 4501284810151336230938) (lf 15638241449) (lf 819742003801809042)) (node (lf 53330676293663) (lf 9445602264933327044768) (lf 7315628093) (lf 53330676293663)) (node (lf 26940786663433) (lf 14832836821) (lf 125354526933016) (lf 26940786663433))) (node (node (lf 918828891648401540) (lf 106114751733905) (lf 123710025212113) (lf 123159530176596)) (node (lf 119309428072601) (lf 4094074925) (lf 130307497500845) (lf 119309428072601)) (node (lf 12953329809) (lf 127008023060679) (lf 1153061708313116862) (lf 12953329809)) (node (lf 8560118005452542083208) (lf 5973401685) (lf 98967589650476) (lf 8560118005452542083208))) (node (node (lf 14026940553) (lf 12416622741) (lf 7248584740) (lf 14026940553)) (node (lf 120409073868947) (lf 140200686117051) (lf 15906709681) (lf 120409073868947)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 3326223) (lf 95119098552483)) (node (lf 59926672416805) (lf 119311441764505) (lf 109963242962996) (lf 59926672416805)))) (node (node (node (lf 11074117765) (lf 7449468967) (lf 123709890928845) (lf 116560715481146)) (node (lf 14295408773) (lf 106115288719529) (lf 57731273269289) (lf 14295408773)) (node (lf 6375596055) (lf 35738289143840) (lf 974935) (lf 6375596055)) (node (lf 127004935774371) (lf 14027432081) (lf 3219847) (lf 127004935774371))) (node (node (lf 110511187435657) (lf 97318524526761) (lf 140202699612375) (lf 1753174)) (node (lf 18143619768341) (lf 12752216218) (lf 16040960235) (lf 18143619768341)) (node (lf 10625612834976808763408) (lf 112713432342661) (lf 67077457805372) (lf 10625612834976808763408)) (node (lf 468400752277372964) (lf 531476438982516758) (lf 98967321215016) (lf 468400752277372964))) (node (node (lf 1433759) (lf 7084346957107568115856) (lf 141302345441489) (lf 123159664394326)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 16040943847) (lf 7969822190145161576596)) (node (lf 123705863905425) (lf 1646665) (lf 141304358772929) (lf 123705863905425)) (node (lf 163831125229611) (lf 5973401673) (lf 1409068) (lf 163831125229611))) (node (node (lf 10403094675) (lf 279253416822489110) (lf 61029942616103) (lf 10403094675)) (node (lf 14832328853) (lf 140200686117039) (lf 1153052362330144976) (lf 14832328853)) (node (lf 125905692565667) (lf 1925325) (lf 3326247) (lf 125905692565667)) (node (lf 97318390292621) (lf 123709622493385) (lf 125356405981236) (lf 97318390292621)))) (node (node (node (lf 13221798021) (lf 11745452199) (lf 1008927827197329612) (lf 126456320278586)) (node (lf 87421443301523) (lf 106115288703129) (lf 7047028777) (lf 87421443301523)) (node (lf 14966595743) (lf 106115691389089) (lf 8523800631) (lf 14966595743)) (node (lf 127005875298467) (lf 15101206673) (lf 100065759117336) (lf 127005875298467))) (node (node (lf 900812294115631236) (lf 11879702697) (lf 1843297) (lf 2080894)) (node (lf 84122774184073) (lf 35738222026797) (lf 1941613) (lf 84122774184073)) (node (lf 12953329823) (lf 117111747289221) (lf 572024230805094494) (lf 12953329823)) (node (lf 97318121824421) (lf 122060287959238) (lf 1376296) (lf 97318121824421))) (node (node (lf 5435957257) (lf 1378133375436881971) (lf 9445746397716005126304) (lf 125359358771296)) (node (lf 1269787) (lf 69823350956087) (lf 17114718383) (lf 1269787)) (node (lf 11476967587) (lf 119310502125765) (lf 3227913) (lf 11476967587)) (node (lf 129205167038635) (lf 53332287332377) (lf 123156845821996) (lf 129205167038635))) (node (node (lf 46732801155093) (lf 531458844581478422) (lf 64878568857638) (lf 46732801155093)) (node (lf 14832279693) (lf 140200551866551) (lf 1153052362061512880) (lf 14832279693)) (node (lf 99517145063557) (lf 14832771277) (lf 3195187) (lf 99517145063557)) (node (lf 130303739076749) (lf 1008925627905638600) (lf 105565330604086) (lf 130303739076749))))) (node (node (node (node (lf 1335443) (lf 1062946280693858444) (lf 14967070875) (lf 123157516910646)) (node (lf 14295408787) (lf 104465954168982) (lf 130857387475110) (lf 14295408787)) (node (lf 120956615032972) (lf 9371810785588751483038) (lf 8188248114) (lf 120956615032972)) (node (lf 8412490009117514285188) (lf 14832738445) (lf 3318163) (lf 8412490009117514285188))) (node (node (lf 1188972293469110281) (lf 1450033) (lf 1576329145188270110) (lf 117660629778496)) (node (lf 118209782161559) (lf 864792845495894168) (lf 15638257833) (lf 118209782161559)) (node (lf 14966841503) (lf 1153027620231119024) (lf 1007675) (lf 14966841503)) (node (lf 1035927981531652258) (lf 50583441154068) (lf 116558433779736) (lf 1035927981531652258))) (node (node (lf 13758505101) (lf 106114751766673) (lf 436900846807679008) (lf 126457259802696)) (node (lf 119309428007063) (lf 35738221977645) (lf 15906676941) (lf 119309428007063)) (node (lf 10805780625) (lf 1026932878649892996) (lf 140754603065534) (lf 10805780625)) (node (lf 6789194545579406164104) (lf 1777753) (lf 125355600674856) (lf 6789194545579406164104))) (node (node (lf 14026940557) (lf 29140413874196) (lf 7248609381) (lf 139653412798566)) (node (lf 14698373275) (lf 106115691405495) (lf 16040960209) (lf 14698373275)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 3244303) (lf 55528357437477)) (node (lf 1417261) (lf 5973286937) (lf 102266661453876) (lf 1417261)))) (node (node (node (lf 11074084997) (lf 4228259887) (lf 123709890978005) (lf 105565599039546)) (node (lf 99516071190661) (lf 106115288719541) (lf 57731273498665) (lf 99516071190661)) (node (lf 4228128799) (lf 35738356260913) (lf 15302557876) (lf 4228128799)) (node (lf 56628540153895) (lf 184724396580880) (lf 3342703) (lf 56628540153895))) (node (node (lf 110511187370117) (lf 35737416605713) (lf 140202833862871) (lf 139650862661696)) (node (lf 963857191877664914) (lf 105015911211163) (lf 128108474212521) (lf 963857191877664914)) (node (lf 35736342700049) (lf 1153027619828400288) (lf 8188166236) (lf 35736342700049)) (node (lf 26940786647049) (lf 990910679573102740) (lf 126454038577176) (lf 26940786647049))) (node (node (lf 148437157003280) (lf 12953460905) (lf 141302345490653) (lf 125358553464916)) (node (lf 119309428007049) (lf 1564735) (lf 1957999) (lf 119309428007049)) (node (lf 15100813457) (lf 14362935495) (lf 140203706269886) (lf 15100813457)) (node (lf 8560118009301034123400) (lf 48934106603545) (lf 100067101294636) (lf 8560118009301034123400))) (node (node (lf 11879587985) (lf 12148056213) (lf 59380608049188) (lf 11879587985)) (node (lf 981886983952621714) (lf 106115691372719) (lf 17248919761) (lf 981886983952621714)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 3178785) (lf 99517145063587)) (node (lf 59927477755949) (lf 123709622509769) (lf 116560312827956) (lf 59927477755949)))) (node (node (node (lf 13221601413) (lf 7449600047) (lf 15101305045) (lf 117660227125306)) (node (lf 7822230218758660702340) (lf 106115288719513) (lf 7047258185) (lf 7822230218758660702340)) (node (lf 6375858207) (lf 35738289045536) (lf 974903) (lf 6375858207)) (node (lf 100617059377319) (lf 15101206729) (lf 92369177608216) (lf 100617059377319))) (node (node (lf 110512261177481) (lf 106114751783085) (lf 140202699579551) (lf 1835104)) (node (lf 396334361072549908) (lf 104466155389082) (lf 15906726059) (lf 396334361072549908)) (node (lf 10625756950164884619280) (lf 125908377215173) (lf 7248511036) (lf 10625756950164884619280)) (node (lf 468396903785332744) (lf 64877092331542) (lf 100066832859176) (lf 468396903785332744))) (node (node (lf 11678236816) (lf 3691421747) (lf 9445746397716005191888) (lf 125358687682646)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 17114718443) (lf 7969822186296669536392)) (node (lf 123708011454617) (lf 57180510879817) (lf 17248821441) (lf 123708011454617)) (node (lf 102816082665643) (lf 5973401625) (lf 109962706092076) (lf 102816082665643))) (node (node (lf 10403111059) (lf 531458844581576742) (lf 64878568865895) (lf 10403111059)) (node (lf 14832328845) (lf 140200686117023) (lf 1153052362330144944) (lf 14832328845)) (node (lf 99517413531813) (lf 1925339) (lf 3309867) (lf 99517413531813)) (node (lf 95119232770189) (lf 123709622493337) (lf 126455917625396) (lf 95119232770189)))) (node (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 1826911) (lf 139650460008506)) (node (lf 100615582834835) (lf 101716973658265) (lf 15638257893) (lf 100615582834835)) (node (lf 10671579287) (lf 141300197744817) (lf 7986798679) (lf 10671579287)) (node (lf 127005875364007) (lf 1008921229187940496) (lf 102264782405656) (lf 127005875364007))) (node (node (lf 1155085) (lf 12953460911) (lf 53332690051153) (lf 116561655005256)) (node (lf 119307280507029) (lf 4362575931) (lf 7315693613) (lf 119307280507029)) (node (lf 15100813471) (lf 125907840311429) (lf 572024230805094462) (lf 15100813471)) (node (lf 92919941079177) (lf 122060287959190) (lf 109962437656616) (lf 92919941079177))) (node (node (lf 3288604689) (lf 1482805) (lf 9445746397715736690848) (lf 126458870415456)) (node (lf 10671579283) (lf 69823350956079) (lf 140203773485287) (lf 10671579283)) (node (lf 11476983971) (lf 110514274869385) (lf 3293449) (lf 11476983971)) (node (lf 102816082649251) (lf 5973385289) (lf 125355869110316) (lf 102816082649251))) (node (node (lf 10268876947) (lf 105015777091751) (lf 130857454854342) (lf 10268876947)) (node (lf 87971266199692) (lf 140200551866543) (lf 1153051262549885104) (lf 87971266199692)) (node (lf 125905424130181) (lf 15906513101) (lf 3277119) (lf 125905424130181)) (node (lf 792728653582860428) (lf 977398781112287384) (lf 1490998) (lf 792728653582860428))))) (node (node (node (node (lf 10872832132) (lf 1433647) (lf 122060556427418) (lf 125356540198966)) (node (lf 10268876933) (lf 101167352037526) (lf 1908841) (lf 10268876933)) (node (lf 120957017686156) (lf 9371810785588483047582) (lf 1876181) (lf 120957017686156)) (node (lf 8412526037914533249156) (lf 8707854109071898083468) (lf 3342687) (lf 8412526037914533249156))) (node (node (lf 84122371432581) (lf 35737416622125) (lf 123710025195735) (lf 123158187999296)) (node (lf 100615985488019) (lf 1531963) (lf 128108608430249) (lf 100615985488019)) (node (lf 1318945) (lf 1153027620231119008) (lf 8523833403) (lf 1318945)) (node (lf 1384489) (lf 5906276372) (lf 117657945423896) (lf 1384489))) (node (node (lf 11610988677) (lf 12953460909) (lf 436899747296051232) (lf 139651399532616)) (node (lf 119307280490633) (lf 4362575925) (lf 15906676909) (lf 119307280490633)) (node (lf 12953329817) (lf 1026937276696404100) (lf 140754602934462) (lf 12953329817)) (node (lf 8560118009301034123428) (lf 53332287348821) (lf 126455112319016) (lf 8560118009301034123428))) (node (node (lf 10805715081) (lf 32988905898004) (lf 59380608049188) (lf 10805715081)) (node (lf 102815008776339) (lf 106115691405487) (lf 16040960177) (lf 102815008776339)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 3260687) (lf 55528894308389)) (node (lf 59926672416811) (lf 123709622509781) (lf 105565196386356) (lf 59926672416811)))) (node (node (node (lf 13221568645) (lf 7449485359) (lf 15101305051) (lf 1523770)) (node (lf 117108257235077) (lf 101717107974313) (lf 7047274569) (lf 117108257235077)) (node (lf 6375612447) (lf 35738356260897) (lf 1040503) (lf 6375612447)) (node (lf 1324087980348211239) (lf 14027432137) (lf 3252619) (lf 1324087980348211239))) (node (node (lf 110512261111941) (lf 35737416572945) (lf 123710025162911) (lf 1638472)) (node (lf 963870386419851410) (lf 104466155389082) (lf 15638012073) (lf 963870386419851410)) (node (lf 53330676293657) (lf 117111747322053) (lf 8188166204) (lf 53330676293657)) (node (lf 57727649128457) (lf 1761367) (lf 139648178307096) (lf 57727649128457))) (node (node (lf 1302673) (lf 11879653521) (lf 123710025212065) (lf 126458065109076)) (node (lf 6789122479188201341064) (lf 35738356244535) (lf 69826438291503) (lf 6789122479188201341064)) (node (lf 15101075617) (lf 15436677319) (lf 17249067233) (lf 15101075617)) (node (lf 8560118009301034107016) (lf 6510288983) (lf 102266124582956) (lf 8560118009301034107016))) (node (node (lf 14027071633) (lf 101167217803412) (lf 1062977070777794724) (lf 14027071633)) (node (lf 10805797005) (lf 106115691372703) (lf 15906513073) (lf 10805797005)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 3277089) (lf 125905424130211)) (node (lf 59927477723173) (lf 123709622509721) (lf 117659824472116) (lf 59927477723173)))) (node (node (node (lf 11074183301) (lf 11879702695) (lf 15101305037) (lf 123157785346106)) (node (lf 1237015) (lf 101717107875993) (lf 7047258153) (lf 1237015)) (node (lf 10805829783) (lf 35738154827808) (lf 8523800679) (lf 10805829783)) (node (lf 127005338443943) (lf 123709085524113) (lf 94568200896536) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 11879702701) (lf 1144037465621479582) (lf 1867876)) (node (lf 396334361072549896) (lf 12550750362) (lf 16040943787) (lf 396334361072549896)) (node (lf 10625756967207516225552) (lf 117111478853765) (lf 2089087) (lf 10625756967207516225552)) (node (lf 468400752277372936) (lf 531476438982516758) (lf 102265856147496) (lf 468400752277372936))) (node (node (lf 1187857) (lf 3959857203) (lf 8302034753247350751392) (lf 126458199326806)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 17114718439) (lf 7969822190145161576584)) (node (lf 123708011454609) (lf 57180510822408) (lf 141304291655872) (lf 123708011454609)) (node (lf 129204361732267) (lf 53332287332425) (lf 116559775957036) (lf 129204361732267))) (node (node (lf 84672462880915) (lf 531458844581576726) (lf 64878166204454) (lf 84672462880915)) (node (lf 14832378005) (lf 105015911309487) (lf 1071986469257216176) (lf 14832378005)) (node (lf 95119098552453) (lf 15705260236) (lf 3178801) (lf 95119098552453)) (node (lf 130303739125901) (lf 119311307448473) (lf 139650057355316) (lf 130303739125901)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 69825498701911) (lf 1572928)) (node (lf 118207768879251) (lf 106115288604825) (lf 128108608659657) (lf 118207768879251)) (node (lf 12819095707) (lf 141300197695665) (lf 7986798647) (lf 12819095707)) (node (lf 819750800968704162) (lf 1744981) (lf 105563317338136) (lf 819750800968704162))) (node (node (lf 9731940485) (lf 106114751766697) (lf 53332690051105) (lf 117661166649416)) (node (lf 88520954929289) (lf 33539064504365) (lf 15906726117) (lf 88520954929289)) (node (lf 106113677910169) (lf 125908377182341) (lf 572024230804963390) (lf 106113677910169)) (node (lf 128104447402149) (lf 118761685827734) (lf 116559507521576) (lf 128104447402149))) (node (node (lf 5436088337) (lf 29140480991253) (lf 9445746396616225063072) (lf 139653010145376)) (node (lf 12550660251) (lf 69823350956063) (lf 131407411994799) (lf 12550660251)) (node (lf 93469629776035) (lf 114912455614601) (lf 3326217) (lf 93469629776035)) (node (lf 129205167022243) (lf 5973385241) (lf 126455380754476) (lf 129205167022243))) (node (node (lf 99516071190675) (lf 105015642742935) (lf 130857454854310) (lf 99516071190675)) (node (lf 990879889287708812) (lf 140200551866527) (lf 1007735) (lf 990879889287708812)) (node (lf 99517413499013) (lf 14832738501) (lf 3350935) (lf 99517413499013)) (node (lf 1062946280693907620) (lf 1008925627771322520) (lf 109963377180726) (lf 1062946280693907620))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199e32483cf0c95 0x19a632983d30c81 0x19a41e783e10c7d 0x2641e883b48cd3) (w 0xe8c30943d18a42 0x12940cc81cc8cd7 0x5b40bd80068cdb 0x19c626d85448cdf)) (q (w 0x152339c14f0651 0x151a33ac14d027a 0xab410046778a9e 0x15842c885768cf3) (w 0x14ba2bbc04d0462 0xcb233dc525057a 0x1494297467d853e 0x400281848cff))) (q (q (w 0x1a0e0b284668d03 0x93c342c0430409 0x1a261cd845a8d0f 0x78a345c12f0625) (w 0x1a36102820102b6 0x982347c25704c5 0x63413a469182ce 0x50c0ab80548d27)) (q (w 0x1a5e12383288d2b 0x69234cc14b00a9 0x26c03b41a582ba 0x1a760b482608d37) (w 0x10c038469f8596 0x1a8e0b182608d43 0x156602685590ad5 0x19122b5c0df0565)))) (q (q (q (w 0x54c02a46a58922 0x9840b081ce8d4f 0x1aae1ea863e8d53 0x105c356c40f06ed) (w 0x1ac608f84068d5f 0x11fa359c41d0a75 0x36c15546b58942 0x1ae616d83108d6f)) (q (w 0x16e235dc24d09f5 0x170a35ec29b053a 0xdb235fc5b902aa 0xa7c2f346c1872a) (w 0x90c2e546c3853a 0x1b160e581c9053a 0x1b1e1fb808101a9 0x1b26121824d0ba1))) (q (q (w 0x91c1ca855509f9 0xf2c1d346cb898e 0xdac1bc83488d9b 0x5640c446cf86da) (w 0x1520c4c1cf039a 0x6540e646d18472 0xbb414046d38472 0x1b5e08c80548dab)) (q (w 0x64414046d98432 0x1b760ca86d48db7 0x99236fc2e900a9 0xbc42a246e184aa) (w 0x1b9624484688dc7 0x14c2373c191050d 0x64400346e98a4a 0x148c25e852e8dd7))))) (q (q (q (q (w 0x1bbe1a583be8ddb 0x73a378c4d70a89 0x13da379c1750486 0x5bc0e546f58976) (w 0x1be610e80548def 0x1bee1218179039d 0x15237ec1d903fd 0xb9414246ff832a)) (q (w 0x7340ac81ce8e03 0xbcc17a80548e07 0xb1415c85ce8e0b 0xe541fc845e8e0f) (w 0x74e0e981f08e13 0x7c60ca82f70501 0x152385c2fb0509 0x46437c470d8466))) (q (q (w 0x14fa37cc2b3056e 0xb9c36f470f883e 0x1c4617c82848dbf 0x342389c0e506ed) (w 0x76415b47158292 0xea620583a88e2f 0x151a38cc0df00a9 0xe5422b471b885a)) (q (w 0x1c7e12683228e3b 0x1c8617e82ff00a9 0xac2391c2c90bb5 0xb3c155472585ee) (w 0x764157472784b2 0x1cae07080768e53 0x8e419182210399 0x1c660ea87188e5b)))) (q (q (q (w 0xaca392c1d50e49 0x154397c0df05f2 0x152399c7250e63 0x140c2984735885e) (w 0x1c561fc87148e6f 0x1ce628d82e104ed 0x1cee0a381490c4d 0xaa239ec0430e65)) (q (w 0x16c1aa473f8a4e 0x101421b405b86ae 0x148c29744378242 0xd44253834c8e83) (w 0x95c15c82608e87 0x1d1e05286ee8e8b 0x1d26128823d00a9 0x1d2e016833706d5))) (q (q (w 0xc4a3a6c23b00a9 0x28402a474f824e 0x1d4e21383ba8ea3 0x1d2417a84310a95) (w 0x1d5e26b84fb0eab 0xd323acc0a30779 0x135c23e8543085a 0x6040b980068eb7)) (q (w 0x1d7e03680548ebb 0xb8c2b385890af9 0xa7c1954761809a 0xdda3b1c1510496) (w 0x9823b2c383096a 0xb9415947678596 0x1dae03d82668ed3 0x1db6246818d0365)))))) (q (q (q (q (q (w 0xc9419682f50d31 0x1a4e28f86928edf 0x1dc61a5849f0905 0x1a9a3b9c0a5050d) (w 0x95c35146a78282 0x47407642bf857e 0x1dde02482048eeb 0xa0a3bcc18b08ed)) (q (w 0x2fc0e2477b8322 0x1dfe12684fc8efb 0x41a3c0c07b074d 0xa5c142478380f2) (w 0x14443324785814a 0x1e1e01180b88ccb 0xa123c4c2cd0505 0x1d43ba478b814a))) (q (q (w 0x1e3605283be8eeb 0xa123c7c5150c15 0x6641414791859a 0x48609080ec8f27) (w 0xc5a3cac07301d9 0x1e413147978456 0x158e2b1804c8f33 0x1523cdc4cd09f1)) (q (w 0xaba3cec245046a 0x148413b479f81be 0x59c33147a18132 0x1e9620e83c28f47) (w 0x1d9a347c2c10d1d 0xd2c23e47a784aa 0x1eae01b836a8f53 0x1a3d6c5030a65)))) (q (q (q (w 0x1ec604387af80fa 0x1b5a374c2c10dd1 0x1b5e14382850442 0x198a3d9c18b0515) (w 0xb1c31647b58a12 0x1b7614986dc8f6f 0x156a3dcc4d708f9 0x25c1da455b8b1e)) (q (w 0x1eee01b81cc8b1f 0x1cf43dec145020d 0x10c3de47bf8e66 0x1f06291853e8f7b) (w 0x7323e1c73704c5 0x11fa3e2c24f006a 0x4020cbc19709b2 0x1c03c87c781c2))) (q (q (w 0x5840b581770dc2 0x5ac0ec81fc8f93 0x1f360ed83768f97 0xef23e7c4b703c1) (w 0xe923e8c097083a 0x1f561ef87d380f6 0x93419547d78812 0x1f6e29185308fb3)) (q (w 0x1f7614f81470fb1 0x1543efc24b0659 0xa7c3ee82f305ea 0x185a3eec1470aa2) (w 0xc9a3f0c2eb057e 0x170c3f081470aa2 0x1e9c30247e18fba 0x170c0b187e1052a))))) (q (q (q (q (w 0x1f5c31385a90fba 0xb2c39b86a28fbb 0x1f8e1ba841a8fc3 0x1f743f2c3d90745) (w 0x112c2a147dd8812 0x18a425584bf09e6 0x135412a854f0d3e 0x1f7420b840f06ee)) (q (w 0x135435647e78bf6 0x112c38285490d5b 0x15262a7839b0722 0x12ac13081690b55) (w 0x1fae26a83768fd3 0xe0c35647ed8706 0x9543f484fd09f6 0x9342a782cb0b36))) (q (q (w 0xc403845498a92 0x15240aa867c8fd3 0x1f5c2a787e7049a 0x28c02a45498fba) (w 0x10b405283bc8fcf 0xf141e586250fdf 0x1fce03c83a48fe3 0xc0c02a47f581b2)) (q (w 0x27437547f78602 0xac3fb82850506 0x151a375c2970062 0x1ab42a147f98fee) (w 0x1fe412787e9070a 0x10243fa84510892 0x1fe2228c6eb052e 0x1fc4228844f02a6)))) (q (q (q (w 0x55417887d888a3 0x1b42228c29708a2 0x10c419586ad8496 0xbc41498547089e) (w 0x15242a784510b3e 0xca2228c7dd0fae 0x113c2a4c4310e92 0x154c17885470aa6)) (q (w 0x1b463ee87d70b3e 0x55414a82f1064d 0xafc30646eb8aa6 0x1fd620b83768fe3) (w 0x151c2a2840109aa 0xbec3f847f98fba 0x1b4437585b90ff2 0x1f742a784510fba))) (q (q (w 0x58c12a82608da3 0x114416585b90bf6 0x10c43a446eb8da2 0x5542a983f908ba) (w 0x1fe6382854a8fe3 0x171a352c6a50b79 0x1a96352849b091e 0x1fee15980e50fe9)) (q (w 0x1fe23fec4d50d5d 0x12fc279839b0896 0x1a8c34f86af0b8a 0x152a3fcc5530596) (w 0x12ec17584f30896 0x95412b85330bf2 0xb2c20487f90a06 0x37c3a447f98aa6))))))) (q (q (q (q (q (q (w 0x200615983290fff 0xafc2fc880385d6 0x13e2402c5530b6a 0x154c22584310e92) (w 0x16dc29282a8900f 0x201c2a582cd05d6 0x1abc25f84b903a2 0x7462a982cb0d46)) (q (w 0x9542cd81551009 0x1ff43fc84b103a2 0x154c24e875a83a3 0x5a40b185c48eb7) (w 0x12f43d682608ff3 0x1d6c3fc87a70c0e 0x746165840903a2 0x1fb23d6c2cd0d25))) (q (q (w 0x117427d84fd0802 0x1afc25483f90fe2 0x10ec0b187f90b2a 0x117235fc3950aa6) (w 0x5541fc82eb0a92 0x95412b859b0bf2 0x7441ca86bf0ece 0x154c36884510fae)) (q (w 0x1520e8c7dd0dd6 0x1aca228c2ef05da 0x11f41e08549899a 0xdec1b246b38696) (w 0x1f9c1e046bf86fe 0xddc225839709be 0x1d4c35f836d0f52 0xeca26fc3f90696)))) (q (q (q (w 0x143c33246d1812e 0x106c20083ba8ccb 0x1afe1f8834b0d7e 0x14f2375c12300a9) (w 0xdda3eec2cd099a 0x13ec27e83830966 0xdc12686a88fcf 0x12a435185c9053e)) (q (w 0x148c25e85af0cc6 0x102439b85310a6a 0x67439a46a98596 0xa543b983c10066) (w 0x1afc1a580a509be 0x196430584a307e2 0x144c28a86650b5e 0xf741d144df8a1e))) (q (q (w 0xa0c05086fe8c17 0x182c32346ff850a 0x10243ed86a90812 0x1f6c31646a98596) (w 0xb2c3eb81d10d52 0x5e423741d18812 0x1cd620483a28d53 0xada3ebc4bb08c9)) (q (w 0x76c15840f581ea 0x1fc61e583a28fdb 0xdb23fec34b0775 0x9543484805803e) (w 0x135426084f89013 0x202e12383950d5e 0x16c42ee816708cd 0x121c25784a90976))))) (q (q (q (q (w 0x13543aa87e709f2 0x1d561ca840f0d5e 0x203625184d709f5 0x15543aa85551015) (w 0x202e16683288eab 0xe7c25786cb0a19 0x1b7c30e480f84ba 0xca4408c2cd0f82)) (q (w 0x107435088138dd2 0x51c1fc84df08ba 0xe542aa84090162 0x132427c4815848e) (w 0x91c2aa832c902f 0x206612e82a3029e 0x1174019841d1025 0x51c1fc881509be))) (q (q (w 0x91c40788190162 0x15541ca87550ba6 0x3f23aac409073e 0x48c03a80550086) (w 0x5dc003807d019e 0x204e12a8274901f 0xb3426f880f0b9a 0xcb439683230aa2)) (q (w 0x7340e787030316 0x2c412684af053e 0xe64350472d828e 0x187420f8614901f) (w 0x204436f88158c2e 0x180a26fc70509be 0xaca40cc5130a2a 0x1c64100481b8806)))) (q (q (q (w 0x206c20d838501fa 0x207e3f28616903b 0x137e20486e909bd 0x20861ec83cb0ca5) (w 0x1a4a26fc39f09bd 0x16dc30d882384aa 0x209620486e90bf2 0x137c41284a30d7d)) (q (w 0x2c41cf82cd0dbe 0x1afe1c1841a89bf 0x1a40ec81b103a 0x1f407980870e52) (w 0x1ba440f4729903a 0x203c26f87290812 0x1cb41cf8147048e 0x1cb62e9839f0eaa))) (q (q (w 0x1ca440fc6e90c1d 0xe7c0a38409048e 0x1cb4019803709be 0x59c2ee44df8eaa) (w 0x1cb62b587488e53 0x16a226fc4df0ba5 0x1e3a412c3d907be 0x52c407478f8a1e)) (q (w 0x1b7c40f480f848e 0x20a620487f2904f 0x4ec02a81d50569 0x167240ec81d01e2) (w 0x20a440e882b8fa6 0xe7c41284090dd2 0x203c413882d848e 0x203e3aa84df0812)))))) (q (q (q (q (q (w 0x1f4e41287d30b2d 0x3f420186bf0cf1 0x52c021881f1052 0x1f4c1cf8247104a) (w 0x209c204875509be 0xa8c191481f8812 0x207c416814b006a 0x137c3e98247101e)) (q (w 0x137e204825d0eaa 0x3f22b3c5890acd 0xad40ec81f30f62 0x3423aac05501be) (w 0x19e434647d3803e 0x100c20d83730706 0x914021882901fa 0x203e1cf80510296))) (q (q (w 0x187a1e0c34b0781 0x3f226fc1d109be 0x131c354481f8cf2 0x814070875c904f) (w 0x133423f475d81fa 0x15842c8856c905b 0x4ce02681330adb 0x20be1ee83d90c81)) (q (w 0x13d22b6c56d0099 0x11ba418c55109ae 0x20bc39a4833898e 0x3dc40e483589be) (w 0x1a3c30b40f78296 0x10243058620906f 0x1304357460b89be 0x1b7c02180fd0cf2)))) (q (q (q (w 0x20a412385550652 0x3d41004679828e 0x19aa07ac6af03b6 0x102433c86e9073e) (w 0x3d233cc60b106a 0x1d5241cc6af0982 0x20e411a82450dbe 0x1ba43084755828e)) (q (w 0x102433c83dd0eaa 0x182e305883509be 0x168a33cc3dd0e69 0x1d5620486790faa) (w 0x20e603d82c10f85 0x1d5241dc2a30659 0x19aa305c60b09be 0x1e6a3aac5330a4a))) (q (q (w 0xb3436f853d0736 0x15aa3cdc5550652 0x12ec3cd874905d2 0x200c2f085230a5a) (w 0x53c2e685150812 0x182c2e888350aaa 0x12ec3aa479b83a2 0x9441cd84f88eab)) (q (w 0x1d54403854b0e0a 0xb043ed85e109aa 0xe7c2aa879b0b9e 0x17541ee85d10812) (w 0x74430586af09be 0x3435044df906a 0x814003837b0c17 0x1d9407880e10836))))) (q (q (q (q (w 0x206c124804303b2 0xbec39982b10566 0x1d56374860c8d43 0xe7c26f84090d42) (w 0x13e4037881e8d43 0x14f402a84cd0086 0x1d9616682f705f2 0x804251821f09c1)) (q (w 0xdec1c287e709f2 0x1d9440d841b06e6 0x143c291839f1052 0x1384124873289c3) (w 0x14b425d86790c42 0x155c31383d90812 0x137c350862d0a46 0x812270c4090eaa))) (q (q (w 0x20743ae81870c16 0x8043bb815b06f6 0x3dc20d83850706 0xa4c14a88250fe6) (w 0x102412e80f70646 0x91c1cf82e51036 0x155e407845081ef 0x182e1bd838309f1)) (q (w 0xc8a33cc4091055 0x19e4350c147052a 0x3dc20485570dd2 0x35c019845081ef) (w 0x29439d82950646 0xf644108825105e 0x137c27080f7078a 0x16aa07bc4e1048e)))) (q (q (q (w 0x1d52270c59502ce 0x1abc260840901ea 0xdc06c40f581ee 0x15417c87548aaf) (w 0x86412484df0812 0x102437440f581ea 0x1abc07a87ed0c1a 0x12dc10040f581ee)) (q (w 0x1304021839b09f2 0x16ae35784510aaa 0x91c2d585550ce5 0x3d626f80f701ea) (w 0x173a07bc07b0d1d 0x19ce17285ab8dd2 0x51c33cc295064d 0x173a39dc4090ce6))) (q (q (w 0x3c43e182c10ed2 0x1cec2cb807b0652 0x165a078c4090ce6 0x1da23aac4090faa) (w 0x1f0c16085cf0ffe 0x102439d859700f6 0x19cc35040f181e2 0x10741dd46738812)) (q (w 0x19ce33987548d43 0x1d2405087110b55 0x102433980f1063e 0x137c07a85d10eaa) (w 0x13041bb40f183a2 0x15e42c4856e81eb 0x40c15681fc83a3 0x137e1fc871c863f)))))))) (q (q (q (q (q (q (q (w 0xe6c22f80c700e1 0x1ba2063c0430f7a 0x1c640fe456f8816 0x7dc15845798206) (w 0x16ae0ec82b08b13 0x8de124823700a9 0x10c422d84e90a95 0x1c4607082b28ce7)) (q (w 0x764023871d800e 0x1c239dc1ff040a 0x2541bb800b06fa 0x7f407280e1096a) (w 0x12d62bc81070206 0xef22bcc0df046d 0x1d5605283ef085a 0x2523aec3f901a5))) (q (q (w 0x40c3b2c01701c2 0x10c18f879b820e 0x1cec2c484b48f87 0xddc07282ae896b) (w 0x12d43cd804903ea 0x102c3ea41f58fda 0x1626291852c855f 0x1c2239dc4c90401)) (q (w 0x1ec131479b8a9e 0x1b603686d88fab 0xe9620583d90749 0x1b660b086e10c09) (w 0xe9436c8555018d 0x10c3de831f00f2 0x32422c40c78dbe 0xe9441b8553065a)))) (q (q (q (w 0x1e403e80ed080a 0x10c3de83090206 0xc260638051009e 0x18d218fc40b0fc9) (w 0x1b6618f83a58aaa 0x18d2370c29f065a 0x125c23647f3863e 0x16dc30c81670fff)) (q (w 0x1494160852e9007 0x203e1c48354900f 0x126c408841d08b6 0x1e3c2db861107ba) (w 0x402384c5550e12 0xb0434780790d6e 0xb3438482570a4a 0xc2438286e10fe6))) (q (q (w 0x31e30f80f1018e 0xca2184c40b0a59 0x31e30f80c70db2 0x131c3f488071005) (w 0x1a3425d832d09da 0x1ef403e80ed06ea 0xb94078810305de 0xc8c228804305da)) (q (w 0x31e30f80c7052a 0x12d2276c7c30dbd 0x12d61cf825d0f92 0x1ade2cd82af0c09) (w 0xc8c35b84b50545 0x12d61cf825d09da 0x1ade2ce82af0c2d 0x15be35b856f0c69))))) (q (q (q (q (w 0x15ba0f1c1e303f9 0x31c30f80f1096a 0x13b42aa8328896b 0x187c078839f04ba) (w 0x168225ac4b5018e 0x31c307868f00f6 0xb940fa44b5896a 0x187c078839f04ba)) (q (w 0x15ba0fac4b5018e 0x1e52063c1f5018e 0x1a240818107080a 0xca417784510086) (w 0xdd40f144ed8aaa 0x2540768003002e 0x10c081810700e6 0x25617682ef08a2))) (q (q (w 0x3c40fa84ed018d 0x132063c4b50c3e 0xd2c3d541e38ace 0x12d604c83b283eb) (w 0x13b62a9842d08b1 0x199a2b3c21f0f9d 0x86c0d2456f9042 0x199e17d854c834b)) (q (w 0x1b2a0cbc4a5032d 0xa4c369468f8952 0x1b2e25586fa8d6f 0x119a369c2590e71) (w 0xfdc3a546d98912 0x1aa625086a88dc3 0x12d237dc4af0f89 0x123434144b5879a)))) (q (q (q (w 0x1ce62a987568e13 0x1aca37fc2970dfd 0x159402646b3893e 0x15862b0804c8acb) (w 0x96a026c5690099 0x16442b0425b8af6 0x96e2c9825a8ac3 0x1322aec5850ab9)) (q (w 0x15fc2af404d8b0a 0x15a62bf85728abf 0x1a25ac5210969 0x95413b40eb81d6) (w 0x1b7c3cf80548ae7 0x26c07380768af7 0x8d4122857a8137 0x15ee014807081cf))) (q (q (w 0xad22bfc2fb0561 0x1a2c2c0df05f2 0x1da22c8c6650336 0xe64038459381ca) (w 0xf942d3474b8066 0x1aac2d1475787a6 0x1fb41bb46ab8eae 0x1e7405082848eaf)) (q (w 0x1e5617282950646 0x1c323cfc03100a9 0x15642c3470d8482 0xc44087842100ba) (w 0x34a210c7c10626 0x9e404b80d10382 0x153c22f41c18316 0x10c0fe42798736)))))) (q (q (q (q (q (w 0x47403a80ae8f57 0x1f1626e847c8f87 0x3b23e4c51b04e9 0x1f3e08381030106) (w 0x11da3f9c091020d 0x200e28f818d091a 0x149c387c5190e1d 0x149c16a870e900f)) (q (w 0x1ca60b187289023 0xcb419382ef0f39 0x207617787489037 0x14fa09bc56d026d) (w 0xc4240fc10d021e 0x17f2168c22905a2 0x6d2410c50504b2 0x24400348258046))) (q (q (w 0xb343d948298106 0x2d608880b48f67 0x1f52415c5150bc5 0x894194483584ae) (w 0x20f61ca845a906f 0x13b241fc5130765 0x1241c344ed87da 0x1a243fb854a9083)) (q (w 0x10c3e74843885a 0x1f3e218842900aa 0x2116178828d064d 0x19ce19486730e91) (w 0x2076196881d064d 0x13b42ff4847851a 0x145440c878f0c0a 0x9bc0fc832289db)))) (q (q (q (w 0x21261f2863c83f3 0x10c146845103f1 0x196c2a7866283f3 0x8bc09683169097) (w 0x2cc1da8420909b 0x18ec28782d50626 0xe9c31a854f0167 0xaf416885310816)) (q (w 0x108630f83df0a4a 0xe92427c3df074d 0x149429688518816 0x21561ef83a290a7) (w 0x21520fcc1f9020d 0x14c2429c8530a56 0x1494210885310a2 0x214616a87c08843))) (q (q (w 0x96434948538a1e 0x1086210863090af 0x216615e82c10bcd 0x168242dc8350bd1) (w 0x66c23f44218842 0x1c023810690bb 0x1086210860e90bf 0x8a611482dd0621)) (q (w 0x31a430c40b0fb5 0xaf430f4863848e 0x18d2432c5250a5e 0x142431b48678816) (w 0x151426d87ce90d3 0x9bc15287f70a8e 0x11a40b081070086 0x213c03c85090c6e))))) (q (q (q (q (w 0x1f3e21085d310ce 0xb4420580b3074d 0x1f3c30f852b07be 0x62c14140b390ca) (w 0x12f443447cf8366 0x150a059c8650166 0x2cc42a486589aa 0x215628a85fc8167)) (q (w 0x7e62e981f91042 0x181430483530eb5 0x1444276878f0c0e 0x1e40fc44ed8a2a) (w 0x14bc161884f03f3 0x424155475b8a4a 0x1d6c25e81f88213 0x1ed20fcc84f0a4a))) (q (q (w 0x1d6e28784ed108a 0x102c3ad88471041 0x2cc0fc83a30a4a 0x2ce318842107be) (w 0x42616981090625 0x216a059c0b30b41 0xb4e31881f990b2 0xca419680950545)) (q (w 0xb0c16085cb048e 0x216c21080b305a6 0x2562d086310166 0x183a059c2a504dd) (w 0x9143424095812a 0x108620583a285a7 0x21a23adc54f1085 0xd2c3dc47b5892e)))) (q (q (q (w 0x194c320865d1087 0x211e2058530908b 0x1524279485b8a4a 0x1ed404a45498a1e) (w 0x21ae16187da8f6b 0xd94269833106ed 0xfb41a5847d0ea6 0x19943238659072a)) (q (w 0x17ca3a9c50f0a26 0x1d4c32f486d906a 0x17a4205883890df 0x17cc160886c9073) (w 0x17ac34785f090db 0x1a3e16182c10b96 0x211417885510ce5 0x144c276886f090e))) (q (q (w 0x17da276c4870a1e 0x1ce4266841d0a76 0xe542aa84f308b6 0x17ac2fa85f10976) (w 0x1a3c27688350a5e 0x121c0fc883910da 0x1494248849b092e 0x2543da86310b42)) (q (w 0x7e625f8376812b 0xea204ac0950c1d 0x1e41d444ed87b6 0x19ce25e86828753) (w 0xec2341c2470659 0x146c29f468f8a32 0x1ed6291873985b6 0x205a41ac42d0775))))))) (q (q (q (q (q (q (w 0xa1a1c9c2490726 0x6743a848178522 0xa542288283050a 0x21161ca836e9073) (w 0x1d32436c16708d1 0xe3c1c3424f849e 0xb1c15e85e4870f 0xb6409583128e9b)) (q (w 0x18441e4866a90df 0xb24188466b873e 0x21ce204853090e3 0x98223dc18b08f5) (w 0x95418882750352 0xb6c28d88128353 0x21de04c83b490eb 0x21e61ed840b0885))) (q (q (w 0x2e243dc24309e9 0x153c2a1487d824e 0x1ee2440c42d10ff 0x51c33e47b9893a) (w 0x141c1c083429107 0x5e43548205002a 0x14242f246a9898e 0xe1402548858596)) (q (w 0xeea025c10101fa 0x4ec02a438587d2 0x22261218776910f 0x221a3d4c4d30f51) (w 0xa5c14148878296 0x45c127488b8332 0x6640e680d901aa 0x45c06a488d852e)))) (q (q (q (w 0xb6c3e0488f81b2 0x20d61a588349123 0x12f43b385030a5d 0xfac1df489382d2) (w 0x2743634895814a 0xa260508288912f 0x92c11c845100aa 0x119a44cc29f0497)) (q (w 0x16d244dc4bd02d2 0x8840af489d82c6 0x1a40e5489f843a 0x140c341cb838e) (w 0xae418941878002 0x126624c886c9143 0x228e069800b01ad 0xa1a452c03b01ad))) (q (q (w 0x10a42a348a78336 0x11fc1b084849153 0x47608e80ac86c3 0x73a455c035039d) (w 0xbcc33848ad806e 0x22be16486ec8ce3 0x73a458c5670a99 0x133c29e48b382fa)) (q (w 0x472267c51705ba 0xb0c2e5407580ea 0x664143411d8582 0xc941798886916b) (w 0xbec2a248b7865a 0xdf4037839c9173 0x14ea45dc4f509f6 0xb1c2cf48bd8a46))))) (q (q (q (q (w 0xf0a460c599117f 0x48c14148c3824a 0x107c1d848c5850e 0x23262458476918f) (w 0x111a465c0e10209 0xa0a1c5c38b0262 0x1a223c19505ee 0xa0a042c093010a)) (q (w 0x122c23348cd85ca 0x15642c38422919f 0x234e209837691a3 0x11a246ac1db056d) (w 0x5740d048d78916 0x236e1fc884491b3 0x40402380e1000d 0x20404d48dd820e))) (q (q (w 0x1ea625187a88137 0x20fa2c8c5910f1d 0x1544338483f8796 0x122e24584648ce3) (w 0x2212444c4c91111 0xfc43a348858586 0x237e26480f48e8f 0x231a470c51d0769)) (q (w 0x129444648e38a32 0x1aa612186a8911b 0x101a1edc3db0841 0x134c25c48e581ca) (w 0x20b2473c1db0982 0x1234436482d8316 0x15b62b6813491d3 0x19ca475c2950509)))) (q (q (q (w 0x5243e3448d891a 0x1a437547c780fe 0x1bae19683270432 0xaca476c03f020d) (w 0x7540fe48ef81ca 0x23c60b8800683fb 0x14b22c5c04d0b15 0x5fc30385cd097a)) (q (w 0x85429d41838306 0x11c10248f38a7e 0x14ce161853291eb 0x1cb247bc4970ce5) (w 0xf741d3472d8dbe 0x23ee0ef82b691f3 0x1f0247ec5070c01 0x12f418448ff859a))) (q (q (w 0x240e43086009203 0x1d0246fc8df0401 0xb2c37649058596 0x13ec1be84f4920f) (w 0x24261bc83ac86fb 0x1c5a173c2e70569 0xdcc3f1471781ca 0x1f2617087c88fc7)) (q (w 0x124c0c6852108ed 0x86407383068927 0x132e26583768433 0x227c11181fb0971) (w 0xadc08f8733060e 0x10c1bb86df0e42 0x7ee0ec87170092 0x132a44fc2c70621)))))) (q (q (q (q (q (w 0x148c38744cb8986 0x1c5c11b88de8e1f 0xac415b811f03f6 0x1db42fa490b83b2) (w 0x227c2f985e30b66 0x5cc2658202921b 0x1f2e38687ca8997 0x17ea0fdc1fb0b55)) (q (w 0x15e415a490f858e 0x244e1c181029223 0x237a48ac5190bdd 0x125c326491783f6) (w 0x1c5c48b49198b7e 0xb1c430491783b2 0x161411b89169237 0x1404139491d83b2))) (q (q (w 0x59c2fa427384f6 0x224137427b8cc2 0x3d638b80f4923f 0x37c07a82370401) (w 0x3d60ec81fb056e 0x17ea486c1a71219 0x2434314862b0eda 0x7ec265816102e2)) (q (w 0x894166871703b2 0x132c26482028997 0x244407a81d903f6 0x1cea265c1d9122e) (w 0x76439d4717846e 0x5c444f85b28edb 0xb342dc84c90406 0x3d4265876d044a)))) (q (q (q (w 0x132e2d581fb03b2 0x1f2c10180df1225 0x1db403684cb02d6 0x3d40ec81fb0b56) (w 0x132c073873a8997 0x39e07a81d903f6 0x3d407385850e2d 0x14d2073c1d903f6)) (q (w 0x12a07ac2c90816 0x242c001805501be 0x231422380548097 0x7ee12c87c883b3) (w 0xc1a265c1690db1 0x12ec48243078a6e 0x1c5e16387408b0b 0x23d239dc4bd0db1))) (q (q (w 0x153c2a5476d82ee 0x1f2e04e82868f93 0x11c44fc087020d 0x3f4004803a91eb) (w 0x24402381048013 0x24461678310921b 0x2392450c2d51141 0x239c1bb4913881e)) (q (w 0x24c19d83ac922f 0xb1c16585d08127 0x248621b83bc8677 0x18aa491c2cb0bc1) (w 0x1ca42d84925858e 0x135c23f47298ff2 0x249e03a82b28ff3 0x152494c2af0c61))))) (q (q (q (q (w 0x1edc131492b89b6 0x1e8a496c65100f6 0x1edc13087a38a0e 0x1724496850f0a02) (w 0x210a496c50f0a02 0x59c31b48438946 0x24be28082c704c2 0x125c23449318a0e)) (q (w 0x18a449ac1671267 0x24c62dd85071262 0xb1c13149299252 0x192c313893780f6) (w 0x24a628089311252 0x195a498c5070c91 0x22023dcc34d0f72 0x1a4432a493989ae))) (q (q (w 0x144c28089311277 0xfb44398454927b 0x153c1ca893d085a 0x24ea439c2c709fe) (w 0x144c28885010f72 0x141c49c864e927b 0x24e41a7493f8a22 0x250621683e70776)) (q (w 0x2504348c6910c99 0xb1c439893d127e 0x21ce494892d0a02 0x21ca3fec3ed0ff9) (w 0xd5a439c501126e 0x188449bc0230936 0x18ac1f383bb0696 0x144c312842d0a22)))) (q (q (q (w 0x14443fe862a927b 0x1ff62898625085a 0x8c26b887d0eb5 0x1ec07887fd0c42) (w 0x18942fd893d0c46 0x24a449688730c56 0x1d6e28a85130a22 0x18ac31288350c41)) (q (w 0x1d6c1e283e510e6 0x144c2888929125a 0x144449c85c68eb7 0x24b4289875b0b82) (w 0x1064049475b9252 0x1ff6287863a8127 0x20d62a884d70dc5 0xdda439c65d0c0a))) (q (q (w 0x20d440c40938126 0x17f441a875a90fb 0x1a5a494c7fd0a2a 0x177c2a88671110e) (w 0x198417884971136 0x14443ad89290c12 0x19c628387fd0a2a 0x19c432788350c01)) (q (w 0x1ff428a85110eb6 0x24a616082608ce3 0x24b624d84970c85 0x1ec28784ed0cbd) (w 0x14442768872927b 0x19c449e807b0a2a 0x13741bb44ed8eb6 0x195c17886e31152))))))))) (q (q (q (q (q (q (q (q (w 0x154c28985111032 0x1b8e43e86568ce3 0x1cca439c3ed08b9 0x248c194861d048a) (w 0x14040a787d50582 0x19443ad85550f1e 0x248e28784ed0a0e 0x109c26984c506ed)) (q (w 0xe6c34484fb09fa 0x248c228849d04a2 0x141c32880f1029e 0x13b43ad830b0aaa) (w 0x144c32c86650f1e 0x1c6c37145558a1e 0x1b8e28985110aa6 0x248e3ad84ed0aaa))) (q (q (w 0x10b434a868900a9 0xbc417a82f31032 0x15542a989230d2b 0x1922491c75b09da) (w 0x104e28986710826 0x104c38d82f111f9 0x154c185892301e2 0x14543ad84ed0aaa)) (q (w 0x104c49a86628827 0x1d6c37184138a1e 0x104c2a9869509da 0x150a2aac75b09da) (w 0x10b420688d309ba 0xbc440c86090c02 0x144428a80f10dc6 0x13b420985530aaa)))) (q (q (q (w 0x171a206c75b0616 0x14542da8511106a 0x143c20685c90eb6 0x104e17d828a881b) (w 0x664276c4a50ff1 0xd5a206c40d0ffa 0x10342fe4555803e 0x103628886390a2a)) (q (w 0x195e28885130cad 0x184a338c2c70c45 0xb1c30646958582 0x1202371c25d10b2) (w 0x11fa240c4a509ae 0x21223a1c4850e86 0x24e440c475b87be 0xc443d981b08ff3))) (q (q (w 0x1b400b81c48f67 0x1b601588a301aa 0xe8a3fec2971169 0x51406c43d787ae) (w 0x216601980549093 0x1e32019c0331091 0x64437b478d869e 0x1bfe3fb86fe8def)) (q (w 0x19b21ebc40b07ad 0x13fc4234849849e 0x23f60a2805491a7 0x34c06c80a30f3d) (w 0xe7420c89088147 0x150a343c08b0d0e 0x129443d49098866 0x150c1dc847c90f7))))) (q (q (q (q (w 0x248e05287008773 0x24f60a8813f00a9 0x22621bfc37f0835 0x1edc46948998332) (w 0x141c328893f8a1e 0x155406849418a1e 0x14041ee826300f2 0x144c32c878f014a)) (q (w 0x98e287840d0b5e 0x1edc13185070ca1 0x250432f87530936 0x29424e87fd0b92) (w 0x16bc28986590f1e 0x982131c50f081a 0x198c28081670f6e 0x1ff42e445558a1e))) (q (q (w 0x19643c780a50aaa 0x143c20685af0a26 0x1ff2131c2630aab 0x24fc32f4753814a) (w 0x98c1f583ef0ca2 0x144c32c840d0b5e 0x1f42c842638a1e 0x1e3c0528295050e)) (q (w 0x10342d785130cb2 0xa5445180d30a1e 0x144c32c8263014a 0x1e3c287840d0b5e) (w 0x13fc16088468b23 0x19441f7865f127f 0x1c0430e859107d6 0x1e3c0528263052a)))) (q (q (q (w 0x10342d785130cb2 0x250432f42638a1e 0x98c0a485550a1e 0x1556287840d0b5e) (w 0xa5449e819d0da9 0x29413185550b23 0x10342d785130cb2 0x1682131c78f0a1e)) (q (w 0x22fc1304555881a 0x16be270840d0a02 0x13da36ac5131261 0x12ec380c237101e) (w 0x1274351852f0bae 0x10d424d83e109ae 0x19c43a383bd0c7a 0x141c300864b014a))) (q (q (w 0x145427f85010daa 0x1892325c55504c6 0x144c32988d3058e 0x1b560a280d08ca7) (w 0x22fe3998087004e 0x176c25d84350e01 0x1274351852f077a 0x20bc320849b09ae)) (q (w 0x294163874711a6 0x155413184ff0a02 0x234a21ac64b0ca6 0x145421a8605121e) (w 0xea43df44358c96 0xf64371833b01e2 0x211c2aa85150bf6 0x13fc32584350c4e)))))) (q (q (q (q (q (w 0x192e1638260886b 0x24ba348c5010d21 0x22fc0034701886a 0xcec17d890b0e22) (w 0x59c13085fb0dc6 0x18942fd8629014a 0x144c28084350e02 0x10d62aa82630a2a)) (q (w 0x1c52380c5010c95 0xd74003809d00fa 0x130c42e846f0672 0xd7624f84dd0f8a) (w 0xd7435781490f35 0x58c2ec87b91032 0x98c288870102c2 0x1404163893b0a26))) (q (q (w 0x17f413187ef0a26 0xd7628a8555086a 0xd7431287ef0bf5 0x14542898555086a) (w 0xfdc3dc435d84c6 0x169c28886530c92 0x98c1ae8513081a 0x189428082c71276)) (q (w 0x1ee432a44358a26 0x10d41fc863f0932 0x144c288840d0b4e 0x1efa21ac35d04c6) (w 0x10342d7449f8192 0x12643204555834e 0x10342d4865b07e2 0x141c42183fe8933)))) (q (q (q (w 0xffe21a835d04c6 0x10d41f588d30c61 0x18d41ae82c707fe 0x169e469860087ff) (w 0x15541f588d30d21 0xd7416383ff0932 0x127c38543ff886a 0x24fc3f0860d0ba2)) (q (w 0x29431180f10816 0x167c2fd862707d6 0x98c28a840d07fe 0x10d449c843506ba) (w 0x98c43e835d84c6 0x10d6022810687ff 0xd7428a88350b35 0x23aa24cc40d04c6))) (q (q (w 0x98c17883ff014a 0xd7642a849906ba 0xde41bb84330775 0x129c0fa87c506da) (w 0x7d61f8834b006e 0x961ab805b0049 0xd742dd43798ab6 0xffe17888ea8777)) (q (w 0xeec0cc84ed04c5 0x145428385a68777 0x14541dd890f0c0a 0x12ec34384f68933) (w 0x90c130852f02c2 0x17341f584d7094a 0x12541eb889b0c02 0x7d42ff84ff0a02))))) (q (q (q (q (w 0x10342cd835d0b6a 0x243c30282631032 0x181a24fc5150776 0x14541dd849f0932) (w 0xdf448481f88933 0x154426b824d1062 0x16d440c82630942 0x126428a835d0776)) (q (w 0xee400b80a2893f 0x130417981cf0312 0xddc195839d00d6 0xdf445d84fb1212) (w 0x135c12684a51062 0x126414f849f0aa2 0x20642cd85b503ea 0x1454206825d0776))) (q (q (w 0x1fe2035c35d04c6 0x1ae131806b0776 0x141c3278925108d 0x28e035851109fe) (w 0x242c20981d50341 0xb1430d857f0bbe 0x28c13d82610e8a 0x199412e85010b8e)) (q (w 0x182420685ad014a 0x1ac31586570a2a 0x1b9c00340a38a22 0x1b1c06a808f0313) (w 0xfac44a834f006e 0x1e320fac297014a 0xa5c05280d5006e 0x186c15c85010f32)))) (q (q (q (w 0x199405282970e16 0x145430480a30c56 0x144432b840d0b5a 0xf5c322426380d6) (w 0x7d4327826307e2 0x182420685ad0146 0x1ac32b85110a2a 0x16b4052866507fe)) (q (w 0x144428a8609081a 0x1822051c06b0cae 0x16b432b85150eaa 0x28c32e8665081a) (w 0x17da035c06b0a22 0x1da051c06b122a 0x1b5a054c0a91242 0x98e06581f5828a))) (q (q (w 0x95c15c82d50555 0xbdc145427b8a4e 0xd7639882b9833a 0x1a1bec09d0e55) (w 0x3040fa439d810e 0xee643085be83eb 0x30e46280c31091 0xeee0cc84a50905)) (q (w 0x33c01dc00d0075 0x221ebc04f0232 0x26182804f023e 0x9e1be8027000d) (w 0x1c1c2f282bb0b95 0xaee16385b2823f 0x172a1ffc3c50841 0x2184206c2c70592))))))) (q (q (q (q (q (q (w 0x2224cc90b0907 0xa1c14280cf033a 0x127e40885ee8013 0x12862f285ed07d6) (w 0x1efa253c047000d 0x1342ba44ed8116 0x4c4083803d03a6 0x58c18b81270256)) (q (w 0xeac27685d30456 0xb1c11486310116 0x8443b0403d854e 0xc440d9812b0262) (w 0x178411581630f2e 0x1edc24d83ab09da 0x9c401e86470ca2 0x17a41ff85bb054e))) (q (q (w 0x228421f87c0807b 0x1363ed860f05aa 0x194430e87a30e89 0x17da095c04d0b92) (w 0xf43a6812b0942 0x8ac0d9403d87fe 0x4c647186328257 0x18ec0e9c8610c61)) (q (w 0xf41fb83ab858e 0xf630f86350bd2 0xa5c0cc80c3050d 0x12861a683ba87ff) (w 0xf2276c8c5049d 0x148c29e403d87fe 0xffc266836087ff 0x205c052850b07f6)))) (q (q (q (w 0xf41488283059a 0x187415e885a89ff 0x13fc1da86588a03 0x205c0528097078a) (w 0x9c1ae44ff807a 0xa440fa8089019e 0x2941f88009004f 0xf414881f50112)) (q (w 0xfea004c4ff0336 0x2401e835d8a16 0xb240bf85d88aab 0x107c1d9455b800e) (w 0x19242ad88608aeb 0xdf401380970aea 0x22414883c504de 0xaf442340278336))) (q (q (w 0x1f0438788150c92 0x25c41f457f8a46 0x205430a86130b4f 0x15fc16682d5050a) (w 0x15541fb8291004e 0x9e27f803d0012 0xf141f584210ca1 0x125c09585e08aab)) (q (w 0x584003866302fe 0xa44137837d0a12 0xfdc32885010112 0x9c2e4855506ba) (w 0x13fc0cd818b007a 0xf1434740278c6a 0x243138625083e 0x1a004c0270c5a))))) (q (q (q (q (w 0x205a013c07f011a 0xa4400481990186 0x86c0d04009807a 0x81201ec28b0562) (w 0x1141bb408d846e 0xa2c0ae82b08187 0x15b20aec03d0257 0xfac1d5405980b2)) (q (w 0xd7646386328343 0x18ec0d083ab878a 0x1f0418784428343 0x218420587a5061f) (w 0xfac1f885ed069e 0x17ba27fc3c5014a 0x6842fb84ff118e 0x15b20d0c009078a))) (q (q (w 0x8be1888313045e 0x4ca0d0c1a10c69 0x110c220881f00be 0x68430f413391e6) (w 0x11060ed84b88343 0xac4141821b11b1 0x2184205830e89ff 0x49415b83048a03)) (q (w 0x88446c83c3086e 0xfc440b8285069e 0x9ba21bc291014a 0x224073837d0ab6) (w 0xb2418788150bb2 0xf1421b840b057a 0x21840d082910012 0x25c3c8870e81cf)))) (q (q (q (w 0x39c20f8291107e 0x10fc18940e78342 0x684004843686fb 0x10dc2858648886f) (w 0x1efa073c1a101ce 0xebc1d545558112 0x196a073c0e70757 0x9bc284816108d2)) (q (w 0x197424880890522 0x39c2e180090342 0x189420f813281cf 0x2c4291840b086e) (w 0x156e0738627078a 0x6842ad850b0c45 0x102c3f840e781ce 0x39c32f84370cb2))) (q (q (w 0x10dc2858650886f 0x152073c0e70342 0x88406780311186 0xa5c142828703ea) (w 0x21c0c441a1814a 0x10de24f85e4850f 0xe7c1fd88ff0f09 0x21c0d0449f81ce)) (q (w 0x2943d2849e8ab7 0xe7c004834f07f6 0x7d41ce80ce893f 0x23f20fac2970dce) (w 0xdc0fa45a98272 0x98c06741f581ce 0xa5c0fa807d04c7 0x17ba0fac0e7006e)))))) (q (q (q (q (q (w 0x169c0fa45ad9236 0x127c1f885ad083e 0x1b9c3d881a083eb 0x51406741a1852e) (w 0xecc30a449f8062 0xeca2d3c5270767 0xece2d3853f05aa 0xece1d9841f0c65)) (q (w 0xf141a781a106b9 0x18c20d0c0e70012 0x2941ae45a787ee 0x7d41e285a70342) (w 0x127c2ad87ae83eb 0x1e1417c80550dce 0x149c306829703e2 0xfc41a780e70a7e))) (q (q (w 0x4e402a455b8012 0x21c2d3c49f019e 0x1e442ad45af8056 0x169a2adc0e7052e) (w 0x6542d7800700fa 0x1f0416686db0502 0xe7c2ad83fb006e 0x156e0fa80e7052e)) (q (w 0x188c1f583b10c49 0x156e0fa83c50ab6 0x25c05283b70c49 0x156e0fa83c50ab6) (w 0x2941f8834f0785 0x156c20e841f0c4a 0x98a004c00903ea 0x39c01b82970112)))) (q (q (q (w 0x9ba0d0c0090342 0x98e14b81f58cde 0x39c0d0809d017a 0x712004c6350012) (w 0x16bc1198177032a 0x68620f850081cf 0x1e5a004c0090c75 0x1d341894501858a)) (q (w 0x18522adc5e505aa 0x216436a45a785aa 0x172617c82f700aa 0x572303c6e310c1) (w 0x1f4a2e4c78d0b92 0x58c28087b3024e 0x22c31846098456 0x18b604585ec8c3b))) (q (q (w 0x1b5a329c0a50b91 0x29406a80d300ce 0x195e48d863080cf 0x15bc0d085a70afd) (w 0x196624884768b4f 0x344030892101f9 0x172415c8055028a 0x41a2e4c72f014a)) (q (w 0x1c02a80470272 0x19962eb891d0f7a 0x1774394892d08d1 0xefc1a585070f7e) (w 0x246c3ed84090cca 0x194c15c82c70c12 0x18cc00480a50152 0x2a42e485ee8153))))) (q (q (q (q (w 0xf3c1ae40a98012 0x2a41dfc3af0573 0x19242b784208153 0xa4403382b90a16) (w 0x1792054c0090152 0xef420e804d10a2 0x2a400480a50e9a 0x10dc3a6804c8b93)) (q (w 0x184a026c0a90b92 0x10de15e850b0b4e 0x142c2bf82d50c25 0xa44033843710c2) (w 0x16ec0548009009a 0x17b424c8006809b 0x22c043807d0cae 0x1d34430861c810f))) (q (q (w 0x134044804d010e 0x352026c6350c3e 0x19a043c09d00fa 0x2a614b80a5050e) (w 0x93c3708703000d 0x2a2143c037095e 0x2a614b806700fa 0x2a221bc7890625)) (q (w 0x192224cc04d0012 0x169e463857f8b5a 0xa5c069849f0dad 0x111c1d945ad8116) (w 0x3640a283b380aa 0x28404b808b052e 0xc41d945c98b5a 0x16b404b80a10b92)))) (q (q (q (w 0x13414b80090b4e 0x223c14343b38932 0x19a40458037010e 0xa5c00483b30ade) (w 0xa1e24c8351009a 0x15fc3fe80970ae9 0x13343a143b38ade 0x1f6c21b843f117a)) (q (w 0x15d40cc85ef058e 0x111c4508614886f 0xcc06c8055024e 0xf3c33485ef006e) (w 0x16b404b80a1086e 0x1d4c1d982970116 0xce0268009050e 0x2405483bf0c49))) (q (q (w 0xce31a8033009a 0xa5c044808703e9 0x1fc04e80d4810f 0x13404380328153) (w 0xce400340878012 0xdac36782970dee 0x98a054c2970152 0xa5c00386e70176)) (q (w 0x13404380330056 0x27436b80d28177 0xa5c00480bb00fe 0x13404380310066) (w 0x63423b40098c76 0xb6c16a85f88067 0x1fe16d85fc809b 0x174a019c4910065)))))))) (q (q (q (q (q (q (q (w 0x100c1bf40878592 0x11c08380fd003a 0xd5421e83a28177 0x98e485800683eb) (w 0xaf430882878e56 0x21c05d87c103ea 0x2ec003436b925a 0x184c2eb872b1216)) (q (w 0x9a41b582bd0592 0x32c06483c507e2 0x74c31980c5019a 0x74e00482a10a12) (w 0x74a1b5c17f0175 0x16ec1d5800900fe 0xdac003407f8c3e 0xc420e9c72b1216))) (q (q (w 0xd5c0fd82bd0356 0x22bc2ed81d30c2e 0x190424d85090cb6 0x170c31382db078a) (w 0xdfe115887083a7 0x62c0fd82870c2d 0x176c266836b06c2 0x1974291837f0a7a)) (q (w 0x32415081d30066 0x170c06280cd0196 0x189c004860505b6 0x246c300407f80fe) (w 0x32e48d85e8818b 0x18042f686710351 0x33630f80090196 0x142449681f50f81)))) (q (q (q (w 0xaf415541d38c5e 0x1dc30980db04b2 0x5c4003809f0e56 0xdfc2eb826f02fe) (w 0xfec0e986010a46 0x4c20e9c089078a 0x74e0e983f1078a 0x1caa0fac41f0f69)) (q (w 0x74c066409f813e 0x312066c07f0012 0x1a062c00905b6 0x148c205815b0306) (w 0x22413787110562 0x13430080c50bc6 0x2406682cd05b6 0x1702062c61f00fe))) (q (q (w 0x3361e283f111c6 0x242c0c1c17f000d 0x16dc2d8826f013e 0x16cc15e82c90112) (w 0x3341fd891b10c2 0x1fc06285b90b7e 0x31616381a880ff 0xd1203fc07f0c69)) (q (w 0x3142f740cd802a 0x17f40fa82db07d6 0x7d42e041a98a16 0xfac00481a90b6a) (w 0x14ac23641a980fe 0x18a40e9c80902ce 0x107c29181330a0e 0x7d6310849b0162))))) (q (q (q (q (w 0x7d4143c50b0bcd 0x6a42fd85b90c4a 0xfdc1f583c50012 0x142c2f841a980fe) (w 0x170c31382db018a 0x2403f81a90c0a 0x27e03e809e80ff 0x11c1028759046d)) (q (w 0x27c485800702fe 0x17e42e6841d0353 0xb242f1830f0976 0x246c2058309057a) (w 0x1fc30189030a46 0x684004860107b2 0x686004860107b2 0x140c29e84cd0909))) (q (q (w 0xa8613982770316 0x4c2065c0cb0c61 0x6ac1ac42ab8ade 0x6ae21f843d062a) (w 0xd2c1e080970541 0x6ae0d583a28543 0x6ac13980970779 0x24b4317841d05b6)) (q (w 0xa8431c41ab87b2 0xb6c448841d0356 0x68403f85090066 0x16c20d5c6310196) (w 0x12ec20e85b70352 0xc243e082bd0592 0x6ac2df852310c2 0x32c0d082db00fe)))) (q (q (q (w 0x5c437e40cb8556 0x32e065861e8343 0x6a60c6849108f1 0x6ae07088d506ed) (w 0xaae2fe82db0189 0xb6c3ed837d0e71 0x16d415d830f8a46 0xaae004825d0556)) (q (w 0x17a218ac2bd0b9d 0x1f443e043618a16 0xaac1b0436b84ee 0x142c2d942ab8196) (w 0xeae291850486fb 0xdaa1d9c09f04c5 0x394049436b84aa 0xac415983b303b6))) (q (q (w 0x141c31488090676 0xdac16682e10c1a 0x24e2dc85fb050e 0xcd4314849703a5) (w 0x107c1e7813303ea 0xeb414380b10a46 0x107c1e781330812 0x22c29180930c4a)) (q (w 0x17ec065807f0162 0x18d400482ab0b72 0x24e11981fc80ff 0x120a065c6c90409) (w 0x27c00341d3853a 0x5b443082c9062a 0x224137848302f6 0x247a0e9c48303a6)))))) (q (q (q (q (q (w 0x7f614e81f582ea 0x32a119c17504dd 0x27c003804702ee 0x242c099841f0c4a) (w 0xc2419d82cb0976 0x148c058860710c2 0x24042e840cb8816 0x1424137862902ea)) (q (w 0x32c36185e70112 0x5d41d4826e8197 0x74c48d85e9053a 0x32a098c3d90262) (w 0x1fc098852307b2 0x17b40fe85d68197 0xc3c16381318592 0x2406586010c46))) (q (q (w 0xb1c18740cb80fe 0x142c2f480090bfa 0x242c38e40cb8196 0x32e065861e8267) (w 0x82c02e810b0ad9 0x7220e9c3110626 0x21d2143c16b0326 0xb6c163857303a6)) (q (w 0x8ce119872283a7 0x83c155c81f0ad9 0x8cc35c831300ba 0x74c2f8829d0112) (w 0x148c16d80b10a7a 0x8ce1d087da83a7 0x1fa187c2550a09 0x189c004860503a6)))) (q (q (q (w 0x148c18740098196 0x26004863a80ff 0x32e166830d0f9d 0x74e31887810b41) (w 0xc3639982490d09 0x20a219ac46b0c6d 0xe862d8836b9216 0xea6011849b0371)) (q (w 0x13f21dfc4cd0de9 0x242d043c1898e 0xfc61ed85370616 0xd0a201c8ef06ed) (w 0xfc431a4437802a 0x7ec416853c87e3 0x10f604e828483f7 0x16c421fc17f11e1))) (q (q (w 0x64422446b8cde 0xf241d8400b8016 0x1b940b0891e88f3 0x12bc36044838caa) (w 0x17522b7c3510933 0x15ce32188af03ea 0x29403386e7004d 0x674182402787de)) (q (w 0x22bc0fa85de833b 0x28442c41f58cc2 0xfe435380d301b2 0xfe401b84988aff) (w 0xfc4013864506a2 0x16b635380d68b4f 0x3622e4c03101b1 0xd42303c1490112))))) (q (q (q (q (w 0xdc24c80d5014a 0xfbc25040d587f2 0x93c45580548933 0x37403b44a1895e) (w 0x242c3d840a7814e 0x182620b810681bb 0x8a4189810f045d 0x103c20b81aa8c3b)) (q (w 0x189602186f88c47 0x402313c18b0361 0x2372320c0e10c46 0x19d408146539216) (w 0x15b232bc2b503aa 0x15e407e410f821e 0x1c0ed804711be 0x103c20b862306ee))) (q (q (w 0x242c0a487b10ca6 0xab407e456d8e9a 0x232c02481aa8af3 0x8a412d85628cbb) (w 0x8dc3bb425b909a 0xd1e1a3813d0036 0xf22b1c3c9074d 0x584065403d924e)) (q (w 0x14fa065c291123e 0x10f4235461d8c3a 0xdc3034661923e 0x199628485e28c0f) (w 0x19a63a681fd0629 0x1684343c88b0c71 0x86610c81fe8d1f 0x1a303c3f90c0d)))) (q (q (q (w 0x1c442d5869191ea 0x3361c080cc8d73 0x204a360c29b123d 0xa5449146c380d6) (w 0x1b2628e88c88d8f 0x10f223cc51d08f1 0xa4448f443d8522 0x2560d380948d9f)) (q (w 0x9a1ebc12307ad 0xfe424c40278522 0x31603580c48933 0xa82054c50b0151) (w 0x144c1da42a18a36 0xf1e1e388e28dab 0x224a334c2c90cd1 0x125423646e18596))) (q (q (w 0x2a601b80a88deb 0x43a0d4c51f0351 0x43e189831100ba 0x147e30d85270a7e) (w 0x42c40f850304ed 0x9de42c83668217 0x22d21b3c3ed069d 0xa3c3c946f7851e)) (q (w 0x15a62b4858c8dfb 0x10ec30e82cd09fd 0x143c0d3847107e2 0x5c421e80068e03) (w 0x19cc2e7891f02fe 0x1c1e30e82cd05aa 0x186438ac2d50c39 0xfc421d87010e0e))))))) (q (q (q (q (q (q (w 0x1424291850f0922 0x58446b862e8e03 0x15fe044826f0afe 0x242c383c6410305) (w 0x1774044891f0e47 0x13fc17b86a70afe 0x11c428783f10592 0x2743ae861089ff)) (q (w 0x5c40b0800711ae 0x2240a4891f02fe 0xaf416486190b9e 0x14240d383f109fe) (w 0x15ba27fc7010a1e 0x15fe2e0863f006e 0xbdc17c88590b59 0x294013878b0b7a))) (q (q (w 0xf141e583dd0afe 0x12bc00580a885f3 0x11aa005c0d507f2 0x22bc13785b10c82) (w 0x2a62e280890292 0x5b420487c7000d 0x22413783a302f6 0xfc423882f90152)) (q (w 0x168427f85090a1e 0x43c29c847481ab 0x133c2b9848308f2 0x16ec28783f10876) (w 0x123c244864285f3 0xd4400582f90907 0x11c42dd8669004e 0x13fc28783f10a46)))) (q (q (q (w 0x2e2d080d50a12 0x9e16a82bd0c39 0x1c1a06ac641000d 0x247c48580890292) (w 0x1cd408342f98bbe 0x9bc0a48013099f 0x229c04b86d489ff 0x17641e584ff030a)) (q (w 0x524137872304de 0x22bc04481a707e2 0xfbc03341858a1e 0x22bc17c8089030a) (w 0xa0a0c2c50f07e2 0xb3416f80590c4e 0x8ac1bf87970452 0x58439185dd0592))) (q (q (w 0x614044814904de 0x61628783f10876 0xb5415e82d10a3d 0x1c542e742d18c36) (w 0x67440b42f9862a 0x1c21e809d014e 0xbe448f817102fe 0xc2c45782d10112)) (q (w 0x5c6291850f0a6e 0x6140b880270c31 0x168429183f10876 0x171a013c5090a1e) (w 0x7d20b8c50f0b4e 0x7620c2c5c70a12 0x12640cc888d0062 0x67428480a8833b))))) (q (q (q (q (w 0x1fb420140a98112 0x14e423d8280833b 0xb341da8479012e 0xb419c88da83b3) (w 0x1e4c2b7402d8952 0xfe414b80370f0a 0xb4600d800683eb 0xbe61c884c91081)) (q (w 0x7ea19cc2c90b99 0x96c28241fb8a36 0x15842c0838c84b7 0x10c2bc87aa871b) (w 0x11ee14886608807 0x11ea24cc6fd0b6d 0x11ee148800b004e 0x1b3a27fc2cd0b42))) (q (q (w 0x10f62eb843d087e 0x1bb416684ff0b4a 0x1f1c485885e887f 0x13fe2e681490112) (w 0x147e2cd851b809a 0x10fe16d86ed087e 0xbe42648347020d 0x242c0ce88290092)) (q (w 0xb3423d859d0b2e 0x15542eb434785aa 0xd1c2d285558c26 0xb2428f82c905aa) (w 0x16f21a3c2db087e 0x125c24a86451116 0x1ec4329443f8912 0x147e2e581491216)))) (q (q (q (w 0x59c2dd87850c65 0x2940ae456191ae 0x158431f87850adf 0x21b42dd456188e2) (w 0x158621f85610d1e 0x158c282825f08d1 0x148c28f85610c5e 0x183c28782cd087e)) (q (w 0xd1c37682d50b42 0x52435c443f8c62 0x10fc2cd804d0b9a 0x10fe16d82cd0dda) (w 0x10340f2851f0e99 0x23042b0c2c70a3f 0x18dc1858347087e 0x232c1998006868f))) (q (q (w 0x242c02482f91052 0x195a21fc597033a 0xbe4199800701c2 0x165c0ce890b0092) (w 0xb542ce82cd0dda 0x2304164843e8ac7 0xb34185859d0ac6 0x22bc23d443f85aa)) (q (w 0xdc3794563859a 0x13437684fe8af3 0x193a27fc2db0ac6 0x158e24489190dfa) (w 0x180429784bd0879 0x10fc16d82cd09fe 0x11ea21ec523068e 0xb6c28d447b859a)))))) (q (q (q (q (q (w 0x13fc23d855489ff 0x10fc16a843d0592 0xccc3d7443d868e 0xddc02482f9020e) (w 0x1fb40a4890b11de 0xb5430782cd0ba6 0x15841a3843f0dda 0xcce1a3843f087a)) (q (w 0x9e148800b004d 0x1692199c3330c6d 0x14dc185800907e2 0x6742cb43478a1e) (w 0x10243ed82c9082e 0xccc16682d50b3a 0x2a40c2419d868e 0x10f614880270016))) (q (q (w 0x103221fc347033a 0x102421f87db0ada 0x10fe0ce83470666 0x9c00584990309) (w 0x11ee16a82cd0522 0x148c23d874d0a61 0xd1c1998409087e 0x1d5c2e6443f833a)) (q (w 0x1f6c164840f082e 0x13420482db059a 0x1361a38333087e 0x22bc3ed80cb0cc1) (w 0x102416682910ac6 0x19340ce83470666 0x32e16d804d0c02 0x32c2f686710a61)))) (q (q (q (w 0xccc204804d0a46 0xd1a026c3470616 0x32e2f485a1087a 0x207c11881d10269) (w 0xc44189820f00ba 0xb1c37681358a7a 0x67649a850f0a46 0x1341a3843b0196)) (q (w 0xfe41eb83048197 0x34c14286f70442 0x11ac0a4809d102e 0x22bc0c28089123e) (w 0x2c14885370616 0xd1c2f48291004e 0x746107810e830b 0x10ec065819d0309))) (q (q (w 0x18dc2d0804d068e 0x61625784fa8197 0x8a4189810b045d 0x14ac232410b8a1e) (w 0x41a0cec3dd0746 0x239c00380470d5e 0x524044890b0c82 0x17ac30885d50c8a)) (q (w 0x8a626084408443 0xa8429587f10c65 0x8841fc863908ca 0x1f0415e841d033a) (w 0x10ec085837f018a 0x17f428784971006 0xc42085c5a1068e 0x143c3e0853d03a2))))) (q (q (w 0xe8a0e8c43b0a46 0x8be1ee848b0a56 0x52422b82290d5d 0x16f42db83f9072a) (w 0xa742b942298b62 0x58436242318bd6 0xdc23b86e50316 0x8bc1148231095e)) (w 0x143c16382bd0592 0x22f899a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1144037463540572278),(5,455617249491560678913707876376),(18,9740349293663300681752),(19,453140763917062433024640360472),(22,1031448023216103557),(25,64878098702377),(29,900812295524974729),(30,569517102613229330870981378200),(37,6899865999523471065232),(38,8412670130555909038104),(44,3541982045879048273929),(45,57180510822417),(51,7969961814929762885780),(53,974901),(54,534847829968333896031388483717),(58,117658147291287),(63,69826907660341),(66,14295515285),(67,11543257149),(70,1062944630822387852),(73,6899870508621260685452),(74,8117522257818525302825),(77,959369535638675603),(79,118210050597011),(81,139652339499127),(83,100615985463443),(84,38386022383495459488700879382856081448),(89,58035154771588933200576660),(90,3246910701343672049684),(93,554661217051602066314324148357),(97,128657491370125),(98,292768064330965033),(99,6494033124647932264501),(101,68916593961749672310087704),(102,125357748953229),(106,68008977214818265165103236),(110,102815948284053),(115,455617249196601952410857963653),(117,986391133604241540),(120,121501739647029),(122,486442091774746669),(123,46733204037657),(132,4501298320950218342431),(133,4300321484535575406205952795680792),(135,29017724844893169674207256),(142,98967589724219),(143,837768498280669245),(144,1004422576154566802),(149,855786745819848854),(152,64079304128169186926501940),(153,104466155413636),(154,21103969179240050875516140370434261016),(155,3542063117819367899152),(174,8486358060652213633174),(184,313090353523295577459956954309657897738280),(193,815246651384152210),(194,9445804936813304217769),(195,1026919682362613907),(196,6789226070775723868292),(203,15503581353),(206,468429892288585789),(208,8707705475438841536675),(210,126456052408487),(212,60480052191273),(213,981896881503576211),(224,4381418948600595886251992049705010),(229,8560118005452542083217),(232,8301606826060263424024),(233,116558433812533),(236,30575955898482970423066009904301547583),(241,220455168622608),(248,6899911046515867852950),(250,8301940161160286642329),(252,130307497607372),(253,70126220505434772992385079),(254,99517413531801),(268,5152316404759174775804716024889502),(272,557133469614564948466767134764),(276,4827770625788357765734165316468776),(279,20828907467996367166859547494413935112371694968872),(281,572006086648234005),(283,11879686302),(293,58337460022481032725184665),(295,11879653534),(301,172883715516257742978487652849477925191705),(305,102815948226692),(313,34088551759894),(315,534852968530387177594783252633),(316,9408852908468805566609),(317,571992890763812890),(323,70126220726139199461548168),(324,7010591510957521100953),(341,314473646569848808264870068240),(343,53332018634777),(348,963840147165290583),(349,810740296265998376),(351,32439150157865),(360,108312969625746),(361,1062955626542694545),(371,869297544165146778),(380,1013430876196339885),(387,7084410011900531949695),(388,67077457846357),(390,1062952328678973604),(391,67078128590901),(394,837764093053476908),(399,794709),(410,15301705764),(412,819749694543994934),(413,105564659490869),(419,1008922873286893592),(430,963840147165290584),(432,1744948),(435,1035951623917723847),(437,102816485318805),(444,14647183217270041411608),(446,117109263073320),(447,35738289020969),(450,999917329072070854),(451,8707854107422362206348),(453,3579082729848782200849),(454,432390097535746064),(457,1153052360249286801),(462,89070710726802),(464,6899897527468902678568),(466,17248559200),(468,328789163828871193),(469,8523792434),(473,968376735832940676),(476,7822176161815746543656),(477,127006882062505),(479,1044949474571313261),(480,9445777926760881848493),(483,69825498636373),(488,53332152868889),(491,495233748711197223085636001940),(493,6510256153),(504,1008876143438897217),(511,69826908110910),(513,472949618783115375777372340369),(518,98967589756989),(521,1148520721598955670),(528,6510280789),(538,990904628701986961),(539,954875284611965069),(547,842274297670394025),(552,106115691372688),(565,815242252061605928),(572,463922444504834121),(576,1148544911861424294),(577,125357748199527),(582,56631627194409),(585,463918595274367017),(591,6789163011584847675537),(592,7416419875631530279070),(595,95118628634765),(602,423386199433338905),(613,486445391383273517),(615,720657313635696725),(623,8302034753246343725209),(624,8412471985915394564120),(630,828762948629766310),(640,292763115857453088),(655,68010194731447373208723508),(665,549498534341599277),(676,77379960363496781145694330),(683,65289410679062857581273236),(684,224853215133712),(685,6862999513176230756384),(686,3318025),(687,3350793),(690,217706389553168),(691,131403183644834),(692,3006759),(693,12752216223),(695,69521167583579618472689817),(698,4686004472810476068886),(699,1807988108998335512592),(700,70125113957527972222410905),(701,62870636635070970534658181),(706,130300651151405),(708,8523710556),(709,201763470950416),(711,83021047464023),(712,8523265057398015074454),(713,120409476784311),(724,11678261401),(725,104466155413667),(727,6789185538379278893189),(740,65288783422205408773832849),(771,8301940157861617541273),(772,1013422626838839436),(773,1153052361323290800),(782,2576168112700201522890153853788184),(785,1013431424744005779),(786,842268248879874189),(790,810732055566123060),(800,8301877101418110943379),(805,35737685082148),(809,990894733969850516),(812,64878098587686),(814,8117549279966917722259),(818,125906295636020),(819,1148548761762881719),(820,837762449691648061),(821,7379535349597885603898),(822,8523224525002375504008),(823,99517145063570),(824,954868679756455989),(825,57181383008297),(826,15100919969),(827,140202833854654),(828,9445602264933259804825),(829,7248289851),(830,9445602257235738886297),(831,7248248891),(832,1026915284316102803),(833,1153027619828375712),(834,1062946280693858449),(835,855784545856987238),(836,9445746397716004733073),(837,436884902144081945),(838,71335257271255916770336908),(839,855784545856569368),(840,8117346604238918328466),(841,463904850171019305),(842,954865381221572661),(843,1153027620231028896),(844,106114550341790),(845,716157013416116371),(846,454896551270432813),(847,55528894382125),(848,118761685827679),(849,270245118056177705),(850,126457260343401),(852,1040457421427155113),(853,117661167190105),(854,106114751733918),(855,15705317597),(856,999920078253711519),(857,4685803660271455836545386384670838),(858,1071983720276500646),(859,8560158545546373832840),(861,9445804950007913652393),(862,833265447134036008),(863,1067476271821963476),(864,106115020128409),(865,34088551882790),(867,968380035307593881),(868,463926292795432998),(869,1031425481348817032),(870,5839167508),(872,680108421227937879),(873,69822948237334),(875,828762947555868816),(876,59380540940324),(877,7010591510957722460310),(878,869295345141883030),(879,106115691405456),(880,6778429485),(881,105565599014965),(882,6913040420),(883,828762948092846230),(884,6174498869),(885,9445602261633181343881),(886,69825766850605),(887,1040450275608436886),(888,140754603008190),(890,59380406493220),(892,102815142985872),(893,905324691513983121),(895,1148518521636069520),(897,8560118009301034098824),(898,140200686117008),(900,486445391383207977),(901,1148520721666203798),(902,97318390276254),(903,69825498636350),(904,12752216211),(905,128656552190107),(907,69826236653621),(908,842268249550971024),(909,1153061707440644286),(910,104466155323524),(911,869299194036560032),(912,140200551866512),(914,102816619552941),(915,4501298320950218383386),(918,106115422888080),(919,12550856863),(921,102816619536528),(922,14831779925),(923,6174507059),(925,56631627194404),(926,102816619536525),(927,4685752250888431747114),(928,8523710524),(930,35738087759908),(931,1040449724912951449),(932,12953460894),(933,7416383839136856023180),(934,102266661511229),(935,88515048620092),(936,824254399589310608),(941,116561655046169),(943,97318457319582),(944,38083487868852574695440400),(945,9445602264932320223377),(946,64079968332597566670831765),(947,29140413947940),(948,106115422937242),(949,382838957232390169),(950,1062946280693899397),(951,9445881489759491457198),(952,1040457422434017446),(953,968375087236694169),(954,119859250946199),(956,91817140617319),(957,855785096552456355),(958,455615133428830169469295992983),(959,9445795942808658911401),(961,120957017620501),(962,968378385771602073),(963,3246955742287815188500),(967,17047142519),(969,1040435979876753577),(970,7121285486199130292377),(974,106114751766686),(975,783719254499467401),(976,391847256133091353),(979,30240126902308),(980,129208120172745),(982,860244157367992361),(983,89070710726788),(984,10872889493),(989,70125113957525223174881433),(992,69826907979838),(993,117659959255191),(996,1148548761964495038),(997,828762947891437715),(998,981896881503576235),(1002,382838957232504857),(1003,15905652837),(1004,9445602264933326987424),(1005,8523579452),(1006,1076465322825826422),(1007,9445602261633785397393),(1008,50581092016169),(1009,129207650459860),(1010,6510313557),(1011,9445777922363506688176),(1012,62870636635070971071570060),(1013,140203773345996),(1014,129205368479917),(1016,6174728277),(1017,990891434562388101),(1018,128657961754842),(1019,140200551833744),(1021,1053966022695436475),(1022,1040432130579177622),(1023,59380406231076),(1024,1153027620231143584),(1026,8560262142083443769353),(1027,572010484828979259),(1029,1153027619291398207),(1030,9445881510651823202480),(1031,114905945145417),(1036,14362787959),(1037,9445602261634725028000),(1038,1153027619828457632),(1039,572024230804463647),(1040,100063746375739),(1041,463904850171043881),(1042,3837251552646923583513),(1043,1044961020786090153),(1044,12148031637),(1045,100067638698036),(1049,1044961020786090148),(1051,1153027620230922289),(1052,1040437629076840592),(1053,633883637500336694137533497496),(1054,9445746397716005068960),(1055,51682885672982),(1060,8523224525001905651848),(1061,1157550457016320096),(1062,292766963879583761),(1063,5704458260),(1065,69825297129531),(1067,463904850439495721),(1068,905319193217540233),(1070,1071984270166646947),(1071,8117346604238918287506),(1072,69825498619964),(1073,7121222423154057019445),(1074,140754603040990),(1075,15033147477),(1076,1482852),(1077,69825162862637),(1078,57181383073833),(1079,436884902009823263),(1080,35738289045549),(1081,77379554490086765215948960),(1083,531473140380262425),(1084,436900846605959193),(1085,9445804952208480247977),(1087,140203706294494),(1088,140203706294487),(1089,1153027619291472025),(1090,125906564128813),(1091,12953436321),(1092,112711553065124),(1098,968391031162069145),(1099,64382716314359581811826824),(1100,8523265057399088947353),(1102,6715371477258046119973),(1103,990879889220534405),(1104,571992890763812896),(1105,7969822190145161576581),(1106,4381495706021261492624337459609732),(1108,1153061707440677054),(1110,70125113957525223174865049),(1111,69825766891565),(1112,9408839381174296338594),(1113,70126146975193350909526149),(1115,1153061705292906672),(1116,1153061708312830135),(1125,990894732292022412),(1126,869297544769233062),(1127,486445391383437348),(1128,4649011904368924147728),(1130,129205167038618),(1133,8560302670631463493768),(1136,56630755123222),(1138,122060556427451),(1139,129208119943341),(1140,56631627259945),(1141,869299193969320086),(1142,990879888885031045),(1143,14698397883),(1147,6778363945),(1148,5704851476),(1149,129205166956698),(1152,549494686386659373),(1154,69826236555309),(1155,69825766793261),(1157,12550774947),(1158,990891435434918021),(1160,292766965087789104),(1161,123709958086843),(1163,1040451374381752493),(1167,101167217803417),(1172,32439150198820),(1173,140203772854416),(1174,125357748199465),(1177,6778331172),(1178,6778429481),(1179,48383410905113),(1180,140203236532439),(1182,106114550341785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a4118c29d0c0d 0x8bc0ce82210452 0x1f0429e841d099a 0xaf416485230a1e) (w 0x245a0cec1d1058e 0x147c2fa840f082e 0xb2433482310b96 0x190442f4229858e)) (q (w 0xe840a4890b0d5e 0x16c42e385b711ce 0x125411082290b66 0xaf4163819d0912) (w 0x16841a381d10592 0x18dc02680cb0216 0xa7425785788197 0x12ec10c82b08217))) (q (q (w 0x37c148852d0f9a 0x247c204840f082e 0x11c0bf810701fa 0x2244858641000e) (w 0x19c415e85ed0c26 0x148c1bf861d0bae 0x13421d85370616 0x143c1a385a50292)) (q (w 0x1bb4326419d8196 0x143c09a41d18196 0xd1c21d81d1026b 0x136291819d009a) (w 0xc2c02686710261 0x32c0ce85bf0b4a 0x18cc0ec862e809b 0xa5c3c281f50d1e)))) (q (q (q (w 0xb6c166850f0bfa 0x133425f84f68197 0x10bc29d8377049e 0x4c6255841d084e) (w 0x103c1bb81df0561 0x6740988456833b 0x7d4301809f000e 0xb401b88db0662)) (q (w 0xf1429184ab072a 0x1e1431f41318292 0x1852098c1310bfe 0xf7409885f90f0a) (w 0x1341a380cb0796 0xb5416685a10a1e 0x89c15540cb85b6 0x143c1888313045a))) (q (q (w 0xd1c21d81318a46 0x148c09a419d8196 0x69c1a3843b026b 0x18e2065c19d0196) (w 0x62c23986330ee2 0x6c40dc83b10a76 0x140426f8059083a 0xe9c0a4825f0456)) (q (w 0xd1c21d85050b76 0xb7416f85a1009a 0x1f6c20480cb0a1e 0x2c0b8419d8a46) (w 0x17a401382910152 0x1340ce866506a6 0x2e16d85a1068e 0x1704054c7470add))))) (q (q (q (q (w 0x58c119826682e3 0xb3406585a102e2 0xb6c2fe800b0796 0x9c05485ee833b) (w 0xb342d080cb02e2 0x67416d804d0cca 0xb54307800b0796 0x2e1a3843b0262)) (q (w 0xec40a4841d09bd 0x9e28785a1068e 0x2a62da81710b6d 0x3740a4890b01a9) (w 0x196431c40d58bb2 0x294359828b0316 0xecc2e640dd8a1e 0xfe429180d501ba))) (q (q (w 0x183c06ac2db059a 0x1f6c20480270152 0xd1c026802d0196 0xb54166800b0b42) (w 0xb406a402785b6 0x9c1e580a90c1e 0x16841a3804d0196 0xb6c16a82cd0016)) (q (w 0x107409384de8017 0x1f6c20487c10626 0x10ec30e40278a1e 0xb6291850f068e) (w 0xd1c2d0800b004d 0x6e424d862e8017 0xb7c115831700b2 0x17a2013c16305ba)))) (q (q (q (w 0x16ec013804d0a12 0xd1c21d800b0196 0x9e1a3843b0262 0xcf4003807d020d) (w 0x23bc1bb82f90702 0xb542db890b0fda 0x1f6c09a8409059a 0xd1c21d85b10292)) (q (w 0x9c06585a1009a 0xd5402d838c8153 0xb7c1a3843b0936 0x1a42065c62f05ba) (w 0x18fc4858149013e 0x8dc2e9409f8baa 0x2a400580ca81ab 0x1fb43fd809e8197))) (q (q (w 0xf2c1ee85d50c22 0xd1c16682d50196 0xb4013800b0b42 0xe0421b400b8152) (w 0x90c1028833004f 0x103425584c702f2 0xb2418a402d8576 0x142416385e8813f)) (q (w 0x32e1cf850c8153 0x5fc04640a98152 0x37c003808d808e 0x4c648580e101bb) (w 0x197209ac90d04c5 0x4c447281350106 0x2a428787c1083a 0x37438881348263)))))) (q (q (q (q (q (w 0xb3448580a90e22 0x189432040dd8262 0x1c098c0831196 0x4d628783f1121a) (w 0x3720b8c3df0e69 0x2a206ec3df0e6a 0x1624204890b026a 0x132426087130976)) (q (w 0x23e42ea40a981ba 0x2a6054808681bb 0x2a409ac2bd0c1d 0x67601a80708153) (w 0xb7c16d850f04b5 0x15dc12e82a70363 0xc5c29182dd05be 0x1ccc2d841d18152))) (q (q (w 0x74402b884d0b6a 0xdda0e8c0a905b6 0x23bc3f681070092 0x1e40d881d98b62) (w 0x1024291825d109e 0x74409380a90fb6 0x21a20d8c2a7059a 0x6c60d881d1915e)) (q (w 0x5d40ff87190565 0x174c0ba82430d0a 0xb3405487410976 0x172a0d8c1d10362) (w 0x1ec2f441f58ca6 0x8661ef807b874e 0x68425341b18362 0x6840e885d28343)))) (q (q (q (w 0x1e4083810101c2 0x1d0420484bb074e 0x49c18882250fb6 0x2a41ef81b10626) (w 0xb5430741a18432 0x7442bb41b18342 0x14f4204820f012a 0xe7c05885230fb6)) (q (w 0x49c188805d0342 0x143c0d883130252 0x1ee1ef807b0152 0x176c2ec85671101) (w 0x87c02a40a98bc2 0x153c06f85450562 0x102c31a863b0566 0xf7c1d18057059a))) (q (q (w 0x11ac059405780f6 0x6862d887110e66 0x12d4054817f0e39 0x78c2c1840b0846) (w 0x9bc1d182b102b6 0x9c42bb81a7054a 0xc2c05883170ec2 0x1e415382cd00f6)) (q (w 0x1c6a02bc05707be 0x176c2ec80a98a9e 0xa3c2fe415b8bc2 0x1e40ad817504de) (w 0x170c0a681d88363 0x1c6c32d41a18342 0x142432a86631096 0x6840d681af08d2))))) (q (q (q (q (w 0xe8c03c830b0812 0x20fc05b88790362 0xf7c03d80b1062e 0x15c16c8111022a) (w 0x15e1ef83a7059a 0x15c0d0c20d062d 0x2a6054863280af 0x18d4211863b096a)) (q (w 0x15642c3807b0816 0xb3416c83a3045a 0x2a431d41ad87be 0x45441f840b0c6a) (w 0xa9c16687610222 0x8b40d683df0746 0x68418b805700f6 0x2a61e6887680af))) (q (q (w 0x1c20b80490fe5 0x23bc388811186ee 0x197c2f085ab03b6 0xe9c02287828343) (w 0x12dc1bb841700aa 0x37c216854d043e 0x18cc47782b30562 0xb3403d86350c76)) (q (w 0xf7c02b812f024e 0x1c3f188ec835b 0x41a0d7c1e11052 0x1514048803f089a) (w 0x159c00380550cce 0x49c2fe81b18256 0xebc03a82b103ca 0xacc06f87110162)))) (q (q (q (w 0x15409581ae83a3 0x1c4406f81d10c0a 0xac40f28127073e 0x2c41d782b300ea) (w 0x81c03d863b025e 0x6b428980a90ec2 0x4a415382cd00f6 0x56a095c057025a)) (q (w 0x44431a41ad80f6 0x23bc15881db0b56 0x49c09781ad0e22 0x6b446884b4835b) (w 0x4a4166807b05ae 0x4ac02b812f025a 0x4460888604835b 0x1c1bb80910c11))) (q (q (w 0x76c08887330086 0x23bc38885ab0562 0x2ec0348684835f 0x1c083817f0d7e) (w 0x1ccc02181af1052 0x56c2d581db0222 0x2ee15888ef0e22 0x49c097807b073e)) (q (w 0x176c0d885cc82ff 0xacc06f87110562 0x10c13584ce835f 0x76c08887330e16) (w 0x23bc38881af0b56 0x5fc1d780750562 0x2c40d68761040e 0xf7c0968129054e))))))) (q (q (q (q (q (q (w 0x49c097812b0566 0x684166807b00ae 0x49c097812b0562 0x15e166807b00ae) (w 0x2a2088c5670f91 0x19d40d740a98a42 0xebc03a84130436 0xac415985cd02b6)) (q (w 0x2ee33a80ba80eb 0x23202bc08700ad 0x23bc09983770992 0xac40ed82b301be) (w 0x10d202bc2cd00ae 0xddc33a8055082e 0xec2043c1dd03be 0x93c0ce408d8a26))) (q (q (w 0x4ae29288208253 0x151c2a284311255 0x1074046412d8a9e 0x1c6c2a386150267) (w 0xb3402b83df0a9e 0x56c1ed861682b7 0x12bc2dd415b80ae 0x53404a827907fa)) (q (w 0x153c11284fd073e 0x114094417f8736 0x23402783770b82 0xff4093839b07be) (w 0xc5c093809504f2 0x14bc20484bb02fe 0x22a420e84d50a62 0x4b438d85470a8a)))) (q (q (q (w 0xaf41cf80b10a9e 0x219c29840458a4a 0x56c0228525057a 0x18ea022c057059a) (w 0x116022805780f6 0x4a633a84170d11 0x1c6c2a381330bdd 0xf7c02282cd0a9e)) (q (w 0x2d608680b4825b 0xe7c05883df03a5 0xf6c2f8412d825a 0x18d2022c045025a) (w 0x15c0968045055e 0x103c09487ea808b 0x1a2a02bc6750d12 0x1141894129808a))) (q (q (w 0x20f41fe8458825b 0x131425484f28267 0x384311813082b7 0xe5421688728263) (w 0xd41b4417f8a9e 0x6762908876806b 0x68612a82570bf1 0x6b61e183670779)) (q (w 0xf0c091805700a9 0x136c216854f069e 0x15c3a7817e80af 0x15e2a788810e36) (w 0x15a091c1290c69 0x15e09180451272 0xbfc25041238c66 0x1cd4099417f85fa))))) (q (q (q (q (w 0x153c046839f083a 0x48c09681270162 0x4a431a805707be 0xf0a02bc07b0c76) (w 0x1762091c3bd06b6 0x87c2a641298592 0x11aa096c2fd0562 0xdda099c1a70592)) (q (w 0x20c079800711f6 0x18c08040f38122 0x37c2504063820a 0x5fc15882b303ba) (w 0x1e402b82c901ba 0x4cc1358091000e 0x12d409440dd80ae 0x41602b841d085a))) (q (q (w 0x1762088c1110561 0x105c1a087f10246 0xa4083801d0812 0xbfc39080ab007e) (w 0x14241cf82c90222 0xac200ec12d0cea 0x7400340299162 0x23bc043401d8266)) (q (w 0x64c0af403f8562 0x44648981ad010e 0xab4043840f00c5 0x264139818b02be) (w 0x2ac01f81110252 0x37400e804b009e 0x19d402280b10266 0x15c19c8105025a)))) (q (q (q (w 0xadc2b3887e803b 0x41400e800501c2 0xa2002c0570672 0x1c443bd80ad085a) (w 0xa3c38582fb0e5e 0x41a002c0b1000a 0x15433a80430fea 0x23bc06f81d503b6)) (q (w 0x141b582b30562 0x19d41208402803b 0x7417e82ff00aa 0x16002817506d6) (w 0x7605683af0175 0xa608188e50185 0xfe20b840f01e5 0xa615681df0051))) (q (q (w 0x9cc04c89390251 0xa40af818b0346 0x2440418007007e 0x19d419c804504da) (w 0x15c33b8721025a 0x1942a7845a8053 0x1c840148171020e 0x41409686750cee)) (q (w 0xa602b80050672 0x9c417d82c900e9 0x15c03d80b10052 0x60c05940298876) (w 0x242c18580b11052 0x74385403f8262 0x1ec1cf80b104d6 0x1cbc17d82710876)))))) (q (q (q (q (q (w 0x1134378803c803b 0xbec48580b1085a 0x1cf400e81070cee 0xfc39282fb0cea) (w 0x1401481e50262 0xf7c2108634800b 0x15c16385e9000a 0x1409a8056800b)) (q (w 0x233a002c07b0c76 0x71a00ec4bd02d2 0x664240402982de 0xfe0028630807b) (w 0x11616b822710e1 0xa0a025c58b09a1 0x123c23b4057851a 0x24f400440658a26))) (q (q (w 0x79c2bb400982a6 0xaa408483110412 0x19fa03ac5250a5e 0x183203dc2c3097a) (w 0x20e04f85d10586 0xb8a043c4bd0cf5 0x14c4292809190ee 0x24204fc1e30afa)) (q (w 0x1094289809f057a 0x4540f1857d0b06 0x24609783e30886 0xb9a04fc4ab0781) (w 0x165a055c88703aa 0xe6427d40ad9216 0x2ee20e83b68167 0x18a2061c4d71171)))) (q (q (q (w 0x3762dc862b0e12 0x2292079c32f06ed 0x149c28241059146 0xd22088c06b04ae) (w 0x48200ac0150702 0x84402c4115880a 0xc440d981b9021a 0x43612b892880b3)) (q (w 0x33a090c4bd08c9 0x1ab2091c6dd127a 0x4a6196832705de 0x1622096c5250a65) (w 0x1c2098c4090976 0x157c2c6400d801a 0x4d612a869e8267 0x2ac0ea80ef0401))) (q (q (w 0x64401440ef910e 0x57e01588b28053 0x5c62a887630dfd 0x5d60b384bd0ffd) (w 0x30649e80c10db9 0x4520bfc24d0651 0x14005407380e6 0xc9c11f82a28017)) (q (w 0x12ac27e41838652 0x12fc2794193849a 0x6b617585448347 0x18e20d7c49d0c71) (w 0x11c41a741b18cda 0x71e23883508373 0x18e20e8c4d70c71 0x11fc31c41d988fa))))) (q (q (q (q (w 0x77e242863883bb 0x18e20d2c4710349 0x11c425841e18946 0x79e252863883c7) (w 0x18e20ccc1990c71 0x137431c420189a6 0x83e26c8638840f 0x18e210cc34b0c71)) (q (w 0x1bbc31c419b8336 0x87e40686388437 0x18e2110c4710d49 0x217431c4197832e) (w 0x8a641c8638844f 0x18e2116c7a90c71 0x1d1c31c422f8d52 0x8ce47386388463))) (q (q (w 0x18e2120c7fd0c71 0x212431c425b8b22 0x98e43d863884bb 0x18e2135c6b50c71) (w 0x11c40ae426d9132 0x9ce1dd863882bb 0x18e213cc2870c71 0x7ec31c42878f26)) (q (w 0xf601e863883f7 0x18e206ec47101b9 0xa6419640c38186 0x12bc1cc8034851f) (w 0xa860b286f4806b 0x6d60da81e9036d 0xc9c10b81170ebd 0x7a63ee8282822f)))) (q (q (q (w 0x1b4a0cdc19b044e 0x58c02c42278132 0x1ab202cc2c5062e 0xa9614f831d0512) (w 0x5c2153c2951039 0xc4228417185e2 0xbb449e42a9850e 0x35a155c2a7064a)) (q (w 0x7442a140d7927a 0x19e1f58066855b 0x4fe155813f0e91 0x1eea155c1d10a89) (w 0x85426842af853e 0x1bec2288286842b 0x162143c1990526 0x12f426540598456))) (q (q (w 0x97401b834c8457 0x1a01ec297007a 0x544114415f82be 0x5460a885c884bb) (w 0xaee29282c30a5d 0x80e0ed84c30405 0x1a162c4af1159 0x1be408042d98056)) (q (w 0x584086406380c6 0xaa615481b085bb 0x24f40ca877d0db9 0xb8e15e891085bf) (w 0x1a0fdc2e103f5 0x242c0d584c10eda 0x6ae1ba83730ba6 0xaba170c3d30761)))))))) (q (q (q (q (q (q (q (w 0xfcc31a42af849a 0x53e0a7863485cf 0x18d217cc5530c69 0x112431a430587ea) (w 0x5360a68634862b 0x18d20a4c1490c69 0x153c31a431d882a 0xcce20b86348663)) (q (w 0x18d219cc3910c69 0x10a431a433d885a 0xd1e21586348683 0x18d21a5c4310c69) (w 0x112c31a434f885e 0xd4e227863486a3 0x18d21aac3950c69 0x114c31a435b872e))) (q (q (w 0xda61cd863486cf 0x18d21b5c3f90c69 0xfbc31a438187da 0xe461f38634871b) (w 0x18d20aac1550c69 0x109c31a4395881e 0x50e0a18634872f 0x18d20a0c1410c69)) (q (w 0x55c31a413d827a 0x54e0a9863482af 0x18d21ccc45f0c69 0x116431a439b88aa) (w 0xe9e22d86348743 0x18d21d9c4570c69 0x10ec20d43b788ba 0xef621d83fa8777)))) (q (q (q (w 0x221e0c4ab104d 0x1044472400980a2 0x56e1c7815a8787 0x542094c2930251) (w 0x12bc1574151853e 0xe3e28c8574855f 0xaa209fc295027d 0xa7c16f42a9853e)) (q (w 0xb8628e82e085bf 0xec21e2c30b10c5 0xaf403a43cd8a2e 0xdac0aa839880eb) (w 0x1d2410784fa87b7 0xd5427e420f80aa 0xe84037839a87cf 0xfb610c838487d7))) (q (q (w 0xd921f7c7490fcd 0xe5c10c822d01e6 0x152a079c35505ce 0x142d0422d8696) (w 0x8b6273822c86cb 0x9aa09fc13f054d 0xce41cc426b8332 0xcf41988864854f)) (q (w 0xca21cbc78f1032 0x68a1f8c15704a2 0x78407941a38402 0x83a079c219070a) (w 0x83e1d281570286 0x13ea031c0e500c5 0x12bc1f34385849e 0xc4c02e807487cf))))) (q (q (q (q (w 0x53c194407585c6 0xc4e1b483b685c7 0x1521b6c35506d9 0x13e21f9c14302ae) (w 0x55c0944237846e 0x55c19643f588a2 0xf4c20f83cc87f3 0x100e164853487f7)) (q (w 0x362202c3410559 0x123c23a440f8292 0x127c05380548827 0x12a20ac09d00fa) (w 0xd541b7404b8426 0x44c0254417895e 0xed4364847500b6 0xe94341404b88f2))) (q (q (w 0xd0e19c83428227 0x106e14981991199 0xc921fac3a507e9 0xa4c12683f5074a) (w 0xe940aa832a87eb 0x167c14c85948843 0x8e449e44238d7a 0x167405680848473)) (q (w 0x1fe28a807e815b 0x13ca212c29f0e3d 0xe941db442786aa 0x10ae1b585568853) (w 0xe620bfc3a502fd 0xb9e173842d86aa 0x15da217c3690dbd 0x50402a420b8416)))) (q (q (q (w 0x9b4154443182a6 0xaa6040800684db 0x4415486c10a19 0x12ac27880cf0fd2) (w 0x7140e7819104fe 0x93421284510062 0xc8a060c0c1052e 0x7140e7c03108a2)) (q (w 0x71614b82a505be 0xa5c0a8875101a5 0x6443d84151927a 0x7140ca8151054b) (w 0x8e416f40c18182 0x17ca060c0c10252 0x114414041298956 0x30414b81bd0062))) (q (q (w 0x48e14b8122837b 0x175206bc6dd01ad 0x190c0bb81c5920e 0x8e606081710c8e) (w 0x712154c8070609 0x1f2c11c800702d6 0x190c06081bf052e 0x48a0e2c1710c8e)) (q (w 0x17aa11cc09d0102 0x5bc0b681c5838a 0x5f40e242df8182 0x8e416f800702f6) (w 0x3620e2c0c10c7a 0x176216fc155060a 0xfec212c655120e 0x5f40bb81b9112a)))))) (q (q (q (q (q (w 0x178221ac26d0182 0x5dc21a8663003a 0x9b4060817d02e2 0x17bc1fd85f6886b) (w 0x5c0b882df086a 0x714060829702f6 0x5ee13681b9112a 0x114221ac3fb04d9)) (q (w 0x55421083a50626 0x10d404582de886f 0x5bc21242df852e 0x1c33785ef02d6) (w 0x22540e280c105be 0x5ec11c826d0372 0x198c00e85f68373 0x5bc0b681710bc2))) (q (q (w 0x1c13680c102d6 0x71411c817b0372 0x19441fd83f4803b 0xa5c3b9864902e2) (w 0x7406081bf04da 0xa5c06b401d838a 0x76257801c81af 0xa220b5c239000d)) (q (w 0x92c381416d85de 0x566060829702b2 0x1ab40e6827f0645 0x5ac00b81230142) (w 0x1adc49e80c1052e 0xd41de416b82b2 0x9fc3b1836702f7 0x1540e381cd0af6)))) (q (q (q (w 0x54405080a50d5a 0x6c00b80130246 0x24f4060826d052e 0x4e00e816b0d6e) (w 0x1c04e807d0245 0x4e00e81590026 0x108200dc2a50245 0x5c003401d82f6)) (q (w 0x64404e8151002f 0x7406081950036 0x9fc1688055038e 0x6c04e80a1014a) (w 0xa5c0ca81910376 0x4c1cf80c104da 0xabc1de83f48037 0x7600d8013073e))) (q (q (w 0x100422883690731 0x10dc21083a50872 0x5b4356815502e2 0x48e00e801b052e) (w 0x5841da84690ca9 0x734243826d0a22 0x6c14b816d0d5a 0xf6400e80d7012e)) (q (w 0x3040b780130246 0xa5c0a380d88027 0x2740098017003a 0x1dcc060801d01ae) (w 0x73a009c2970036 0x70c14b81bd017e 0xa2009c0c10026 0x5e14b819109da))))) (q (q (q (q (w 0x6e14b80a50b5d 0x763b981950829 0xa5c2234029852e 0x3061c18376817f) (w 0x1b5a06bc7b1093d 0xac067801b00a2 0x1a00dc0a5052e 0x294373801b003a)) (q (w 0xa4319401b852e 0x294373801b073a 0x17da00dc633052e 0x179200ec5ed0016) (w 0x2402a82f70552 0x17dc04780cf0232 0x6c1d780a3003a 0xa5c036802b059a))) (q (q (w 0x2406b87f68013 0x16ba004c2970006 0xa614b811f03e2 0xa5c015800901ce) (w 0x62414b87ca8013 0xef2004c009052e 0x1ec406980cf006e 0x6c1d782970b52)) (q (w 0x240c8819500a3 0x154053800680db 0xa5c06b85af010a 0x6540c8806d010b) (w 0x21402840098012 0x2436d8281032a 0x238401e4009852e 0x240508097075e)))) (q (q (q (w 0x22028c01b079e 0x107c1e785130da2 0x2600d80510bee 0x93c028c01702bd) (w 0xa5c028406d852e 0x5bc0e586fe80a3 0x1f2c0038129052e 0x21614b85f708c2)) (q (w 0x1c04e80d70dfd 0xa5c2fb80850322 0xdc1b5836c810b 0x17b4016800a811f) (w 0x69c094808f0a0e 0x9040e384610012 0xb6042801b075e 0x274050812900d9))) (q (q (w 0x8b2016c461005a 0x7423783310606 0xa406783050032 0x1b405081411146) (w 0xa5c09486cb00a2 0xac00084610012 0x103a00cc02d02fa 0x760048305052e)) (q (w 0x3fc05f83710ee9 0x34c1d680cd068a 0xc1414b8149063a 0x2400c802b006e) (w 0x5040694029803a 0xc401480550142 0x241828297003a 0x24198401d8116))))))) (q (q (q (q (q (q (w 0x2c400e804d0bee 0x1bfc2fb40298032 0x64058801d009a 0x36407d83988057) (w 0xb60a9803100e2 0x1b9c003818b0f95 0xa5c05e80110d92 0x163c06740118036)) (q (w 0x17ac1e4802d0022 0x14740388015006a 0xf41278369038e 0x17b42f983af052e) (w 0x7402685f70036 0x13c01480190162 0x2401581530062 0x4612182c48013))) (q (q (w 0xaaa00cc4af011d 0x84c0c7401d8662 0x87a014c47508ee 0xc74173402b8662) (w 0xf9a016c3a5029e 0x50c3a44031874a 0xf608b8324806b 0xe9419380350649)) (q (w 0x13e24d8824806b 0x202a028c41d0765 0x7442a6406d8e92 0x23e04583ac810b) (w 0x362026c0050099 0x7ea051c36b02aa 0xafc30940a78a4e 0x2fe1aa8342817b)))) (q (q (q (w 0xa4012855d0ae1 0x35e24a81208053 0x841ac805f016d 0x39e12385d280bf) (w 0x174a07dc81b0ba5 0x10c41db41179066 0x14609380508233 0x47e135819903d1)) (q (w 0x174a091c1790ba5 0xd541ed412982e6 0x50420083b68283 0x50e1aa836b041e) (w 0x178a0a8c2550c95 0xd5408c40098012 0x56626385d28233 0x174a0afc3dd0b49))) (q (q (w 0xf4142416b8726 0x5b61048576807b 0x96416782bd00e9 0x7bc0f681b280eb) (w 0xd5425484fc82df 0xa6c08985d282e3 0x95440586928227 0x1454138812a82e7)) (q (w 0xce28a80328257 0x10741a7806d0a7d 0x7542e9406d874a 0x6d40f5852e82f3) (w 0x13e011804f036e 0x174a0bdc2450ba5 0x6042e9417d8486 0x5de0bb85d28303))))) (q (q (q (q (w 0x174a0c4c4c90ba5 0x8142e941918982 0x6ce0ff85d28333 0x174a024c0490ba5) (w 0x79412941b58d1a 0x6e611f85d2836f 0x174a023c0470ba5 0x8d42e941bb83b6)) (q (w 0x6fe12485d2837b 0x174a0e1c1f30ba5 0x75c2e941c583ee 0x10602085d28397) (w 0x174a021c0430ba5 0x31c2e941cd8fda 0x73e3ca85d2818f 0x174a0eac79d0ba5))) (q (q (w 0xb4c2e941d78f9a 0x7a634b85d283b7 0x174a0f5c8890ba5 0x79419d41ed9216) (w 0x7c60f2840c83df 0x174a0f9c30d0ba5 0x7f42e9410b8216 0x7ee46a85d283ef)) (q (w 0x174a0fec3c10ba5 0x79404140938126 0x27e04f85d28107 0x1a02055c0ab0ba5) (w 0x8bc2e941ff83ca 0x60e0c185d2840b 0x174a104c2630ba5 0x8cc2e9420f878a)))) (q (q (q (w 0x3be07785d2843f 0x174a116c2790ba5 0x80c2e9422f8e1a 0x8ce11b85d28407) (w 0x174a08ec1e50239 0x142cd40118022 0x6620f2c5fb0c02 0x9542fe423582c2)) (q (w 0x8e618e83ac846f 0x2e405a80210aed 0xfa010c20d0f0e 0x154415540b58a0e) (w 0x25420082ac8173 0x644151850b06ee 0x69c0a581db0ede 0x15440b581ad01ce))) (q (q (w 0x1c14179826903a2 0xcc45b82a30172 0x18ec058855101ce 0x73a019c271034e) (w 0x3bc2ce40b984ba 0x1c4c05540ef828e 0x3bc2ce81910312 0x39c160820f028e)) (q (w 0x6f419240ef8596 0xa5407d893d05da 0x5061d2814081f7 0x7a20d6c17d07cd) (w 0x1af42d941cf87e6 0x23a0edc30b053e 0x1bac069408f8812 0x8fe202863a81a7)))))) (q (q (q (q (q (w 0x18ea015c3550055 0x21c4112802b115e 0xae24a85bd0912 0xb3416d801d0c75) (w 0x7624485b50056 0xcc406180870b6d 0x122400e88af0c76 0xae0bb8092803b)) (q (w 0x18ca049c06b1055 0x1b7c0f4408d811a 0x5de0ed84208187 0x9820edc1550cf9) (w 0xd1c3584241913a 0x72e0e584b88487 0x9161b4825109f1 0x91e20c8049070d))) (q (q (w 0x91a124c395074d 0x2c40774247865e 0x92e1d283f081df 0x13342c484bb0489) (w 0xb341d3853d0812 0xda40ab83f100da 0x916291850f074a 0x76e12683a503b5)) (q (w 0xf0a129c33d0c75 0x6ac0f583770682 0x14942dd860f02fa 0x14140b081670c76) (w 0x74c37082610756 0x6ae03582c70162 0x87c1bb82470c5d 0x11a43728063092a)))) (q (q (q (w 0x95c307807904be 0x99c0b081f280c7 0x183c20484bb00c6 0x95c39b852f0bfa) (w 0x74c0d5850304aa 0x18e16380b10dc2 0x12bc23a83bf08c9 0x1b940b385bb02fa)) (q (w 0x3cc1aa822b0912 0x3ce03586310c66 0x18ba0d5c06b0755 0x18c1f283d501e6) (w 0xe244024063800a 0x107404b8445016e 0x7841f682190436 0x1a8422240f387d2))) (q (q (w 0x13dc0e4838906be 0x62c25d85bb095e 0x11944368161099a 0x1224372847508ee) (w 0xf8c03583e901e6 0x8542b4818e81e7 0x122423a847710da 0x18ec20e808500d6)) (q (w 0x18cc1ae83b107a2 0x21616683e300d6 0xeac28285290121 0x16c234846504be) (w 0x3cc31784950042 0x89410686e1010a 0x1a2c09783e3062e 0x1ac002863100c6))))) (q (q (q (q (w 0x95c2824021858e 0x18ea02dc06b0a4a 0x6ec25c40638662 0x2460e8863a810b) (w 0x15a079c31f0c61 0x18da01ec28d007a 0x18ea010c0b50042 0x2c31840578682)) (q (w 0x13602686308017 0x27a05ac3e50c5d 0x6bc0d1409f82fa 0xc61268030825f) (w 0x46200bc4ab002d 0x125c00e411986d6 0x63e28e8412803b 0xf320a1c3a50285))) (q (q (w 0x8402c41a387a6 0x12e28e804a80b3 0x18ea0ddc5510c75 0x150431d41d185f6) (w 0x7ce26a863a83d7 0x18ea106c4db0c75 0xbac31d421585e2 0x86e219863a8433)) (q (w 0x18ea112c3030c75 0xbcc31d42478602 0x97e17a863a84bb 0x18ea131c2ff0c75) (w 0x81c31d426785fa 0x9a617c863a840f 0x18ea135c34b0c75 0x151431d426d8a96)))) (q (q (q (w 0x9fe2a3863a84f3 0x10e2140c5430c75 0x53437c42898a6e 0xaa636c8090854b) (w 0x8ca155c20d04f1 0x93c0c242ad8322 0x9260a68248830b 0xe841f5813d00a9)) (q (w 0x5341ad8070827b 0xbc023802b00aa 0x38411781ed000e 0xc1c02b402b81be) (w 0xbe1ca84070486 0x12419982a50205 0xadc10e802f03ae 0x1c2015c02b0566))) (q (q (w 0x744343402f8086 0x77c129834c80e3 0x7ea0a6c2070502 0x22c11c41df81c2) (w 0x81e0e8827883f7 0x67e13381d1033d 0xad210ec0cd020d 0x109a0e1c1030386)) (q (w 0x10c081422f83c2 0x2ce0f080b28473 0x3b2121c1e70efd 0x3b607e8199030e) (w 0x1a6a07ec11b0d31 0x1852074c37701d2 0xe5c13a82590cd6 0x18c41dd82530bfa))))))))) (q (q (q (q (q (q (q (q (w 0x86420083770a16 0x62c13c8281059a 0x78404881bb0812 0x1d2412f82788237) (w 0x6ec08d860b030f 0x6ec0c3411b8122 0x142c1dd41878122 0x13ec140840106a2)) (q (w 0x24408d81870c16 0x13d4098811b8376 0x2241eb826e84eb 0xdba152c1250232) (w 0x1d22157c35503c2 0xd4196823d054a 0x83413642a582aa 0xaf60318280856f))) (q (q (w 0x18c15fc23f06ed 0xd4409283848583 0x4960f3828104f2 0x364067838d015d) (w 0xd541d286ba815f 0x97402a40d9895e 0x53c19642cf84be 0xb6e1ca837685a7)) (q (w 0xbae25982df8706 0xe9414c824d05a5 0xe9427782d285e3 0xd42c482ce85e7) (w 0x102417984fb04a2 0xd61d282eb0976 0xbac18c813104f1 0x772179c035074a)))) (q (q (q (w 0xbcc01a828d04ea 0x168a01ac2eb074a 0x61a13ac75b07ba 0xd540f084fb0262) (w 0xb4a179c3a505d6 0x53413c811b04fa 0xd427583a505d6 0xe941c182bf05e6)) (q (w 0xa6c15240358262 0x17f442b860e8237 0x8642dd828d006a 0xb3417580d90262) (w 0xb3c3a483f8829b 0x5341d2858904be 0xfca0a6c4090976 0x9f61d28353056e))) (q (q (w 0x1a4157850b0691 0xc540cf81b70006 0xa0413c81dd042e 0xe1aa81e109f6) (w 0x9b20cfc2530501 0xedc2728369059e 0x16f20dbc06302aa 0x12544968091024a)) (q (w 0x85e03187d70906 0x18a407880350be5 0xddc166819106fe 0x49411f82790b8a) (w 0xaf201ac0630706 0x195401a8479083a 0x19343218063033e 0xb6a01ac217063a))))) (q (q (q (q (w 0xd61c180350966 0xd601a84bf05bd 0xca2092c38303f1 0xd4031814d04fa) (w 0x9e410a883a829b 0xfcc12e827c83f3 0x9dc18e8014842f 0xd54167825d0e96)) (q (w 0x9ac194836b042e 0x85c0fc836b036e 0x13ac0928063029a 0xd40f081c7095e) (w 0x5361238278802b 0x5406ec40301b9 0x12ec20481e1095e 0x3040c88125006a))) (q (q (w 0x6de20185b8802b 0x9b413180830a69 0x18c0db818504d6 0xd425d840906aa) (w 0x20c00185e6836f 0x102429a82cb0592 0xd403183830976 0x372001c1a70322)) (q (w 0xc0d384bb0812 0x9b2001c191036e 0x9443a482cf04d6 0x30400a84fb0006) (w 0x49401a835500c6 0x9b413587488007 0x67c1ca8002802b 0x18c3f3400380c6)))) (q (q (q (w 0x139c271803506aa 0x1682001c3950006 0x4c4001403f807e 0x100414481ea8107) (w 0x30604183b709f2 0x3762f289350b6d 0x5b2092c21d03f5 0x42434e873f00ba)) (q (w 0xb5416388a10622 0xac202ec2570a4e 0x184114410982f2 0xa5403e80cf020e) (w 0x11c44f406184b6 0x5b61b983ba8263 0x5e604881bb04f1 0x6de12881bb0655))) (q (q (w 0xe0c1bd800d0331 0x67c1a6400d8082 0xb3c0bc404183b2 0x7e610a827883b3) (w 0x4fa10bc1550851 0x89c2f2421d874a 0x166422886df0bc6 0xe4418283690bde)) (q (w 0x1f0420e83a1074e 0x1662113c50f059a 0x94c18285ef0f42 0x178c1d3839904b2) (w 0x86410a83690bca 0x183a114c2cd059e 0x22bc042893500ba 0x18dc38b84bb0402)))))) (q (q (q (q (q (w 0x10c02a405d8c3e 0x1b0c1058310810b 0x422062c2c7018a 0x98c2b5410984ce) (w 0x82e12382828403 0xfca128c1570fbd 0x6f61928327037a 0x76201ec2150079)) (q (w 0x96e04884fb06d2 0xca213bc047000d 0x92e0a7824b0e5a 0x9f626681a90121) (w 0xa061d3808309f1 0x1d22141c1eb074d 0x51c193832d04be 0x23aa144c1bb0536))) (q (q (w 0x3041cc40a18142 0xdac06980a28183 0x1a401d40a382aa 0x1a610c82788077) (w 0x40c36f81c50569 0x492069c0e50472 0x49618e83050116 0x40408380e104ed)) (q (w 0x37e06f81c2838b 0x70e0dc82930645 0xc9c13bc25f03a9 0x4e4084805484f3) (w 0x9a412d4139828a 0x96e1358118828b 0x762146c0830735 0xaaa059c1bb0166)))) (q (q (q (w 0x98c02a426784ce 0x125c23242238446 0x34412987c284c7 0x7cc0a640d18742) (w 0x3c1bb805501a2 0xd14135805706d2 0x18c15383a10732 0xc740a480cd01fe)) (q (w 0x3e18281fb0116 0x3e007806305cd 0x8040848085020d 0x4241008054810b) (w 0x3fe0b58376819b 0x18c10f80cd047e 0x24cc31b41098122 0xda40df84fc829b))) (q (q (w 0x18c08480cd03c6 0x80613186368213 0x40406d87270c1d 0xe8c204852b0a52) (w 0x4242fe862f07ba 0x9bc14882010976 0x32c044814d02c2 0xbc02a40cb8292)) (q (w 0x8cc106802f90b2 0xedc041826b01aa 0x32c1b583550732 0x16ec30f814900c6) (w 0xc740a4800e8197 0x32e0658631001f 0x187c065801d0241 0x142c31840cb8c6e))))) (q (q (q (q (w 0x426123826c81ab 0x4862f480210b41 0xd940a6c6310a16 0x32e06582018c3e) (w 0x96a11fc36b0859 0xab407f405380a6 0x91e0f9819e81ff 0x9ba084c20d0211)) (q (w 0x82212dc0890d7a 0x2ec13642098122 0x9543d08099059a 0x654105409980d6) (w 0x67c111827e8177 0x524092419584a6 0x24402981848417 0x12c317422386aa))) (q (q (w 0x6b410486330796 0xafa025c4650976 0x122410481910312 0x12e03186310096) (w 0xe540d6c33306ed 0x94c0a483a10413 0xf9a123c247071a 0xc4a131c355051a)) (q (w 0x18c123415382a6 0xfc31b80cb0096 0x71c048404b8c3e 0xd540298019030a) (w 0x61406b862e830b 0x616065863700c6 0x10aa111c0630445 0x1842123c1490112)))) (q (q (q (w 0x8ec08c4087810e 0x54c0ca808704c6 0x187c31b80d700c6 0x32c0c2838d04a6) (w 0x12e30f803f0096 0x1672007c5a1001e 0x841b0408780ea 0x3c025861f0197)) (q (w 0x12e073883a801f 0xe64080836301a1 0xc14045812503f6 0xc74007814f04d2) (w 0x60c13b832c81a3 0x142c13480d10546 0x2ba068c00f029e 0xc9c0ff83d70076))) (q (q (w 0xa6c13782d30146 0x92a01dc14f0112 0x4f2044c2690432 0x8e403e80c9022a) (w 0xdda051c043020e 0xccc13e8369055a 0xcb415180a3072a 0x97c167825d03aa)) (q (w 0x53c13882690432 0x2be0a7826903d2 0x9740ea80a30659 0x9a410c825f059e) (w 0x165407881e9029e 0xc2c05785bf0b66 0x9c4068814f04d2 0x15c1bb40af801e))))))) (q (q (q (q (q (q (w 0xda40b582ad0502 0xb3c0ea80c984fa 0x7a4134814f04be 0xb4a068c269029e) (w 0x2bc068842304f2 0x3c134830b029e 0x54c12980c0815f 0x9a412f82cf06d2)) (q (w 0x5943d340d182aa 0xdac15085ea822b 0x9a401d874901a2 0x45412f84bd04e2) (w 0x4562d08637001e 0x9a4194827d0029 0x2bc0078115029e 0x97c3a480d0802b))) (q (q (w 0xec09a85b281a3 0x9a431b80150b2a 0x560578271001e 0x17f201dc2150bf9) (w 0x9a401d81bd052a 0x39c171403b801e 0xec2cd8215015f 0xee00a800f04d2)) (q (w 0x19e208ac63711ee 0x55408a85b5042a 0x45600a800f04d2 0x166208cc1750b29) (w 0x4542cd8119007a 0x5400782690c6e 0x3242fe40158076 0x3c0ab81d504d2)))) (q (q (q (w 0xee007825f059e 0x9a413581d505c5 0x9b410681ce8193 0x3c134803b0192) (w 0xec10a82e28077 0x3c073800f04d2 0x7ac1b480fe8077 0x15c1358269059e)) (q (w 0x3c073826905c6 0x1e841c085c08193 0x20c04884fd03c6 0x9641d383b70502) (w 0x16dc2da815706d2 0xb3410c8215059e 0xb8c07fc00f04d2 0x9a401d80e70192))) (q (q (w 0x18da01dc015001e 0x512064c03b11ee 0x16fa08ac4870912 0x170425a813506fa) (w 0x3fa08cc41d04a6 0x3fe007825f0e92 0x1024044812d0b6d 0xfcc19484e9074e)) (q (w 0x46407f826d041a 0x18dc25e800f04d2 0x1d2408a84668113 0xaa413640ff84d6) (w 0xf42d9816901fe 0x32404485b5042a 0x9a431b803b097a 0x41a00ac015001e))))) (q (q (q (q (w 0xee021823900e6 0xee01d831d0a19 0x3041fe80830451 0xda406c84f9026a) (w 0x864134803b0bfa 0xb3c0ab825f0d5a 0xa6410a825303d6 0x18dc0078015053e)) (q (w 0xb3c134801504a2 0x7cc0d6403b801e 0xda414083a70492 0x5412f86ad04d2) (w 0xec00782cf02ae 0x93413482e28077 0x3e00a803b001e 0x3a00ac1b905c5))) (q (q (w 0x12f407a403b81e6 0x18dc49a85e880e7 0xee2dd803b0a16 0x22600280cb0c61) (w 0x22c042c1390109 0x32638182d08183 0x12bc1628897011e 0x332047c3f7006e)) (q (w 0x1792065c1990086 0x1592042c08b010a 0x21bc06282d706f2 0x1c2062c3e1058e) (w 0x3142fe860f0052 0xe2c0d3806b0dd2 0x1ac187407187c2 0x6c206cc529018b)))) (q (q (q (w 0xd5c0148297003e 0x1ac03880d90bfa 0xf840be81a70bd2 0x7e2d081f708ca) (w 0x3040e480f90381 0xfdc01b84af0332 0x22c0be862f0c1e 0x1cdc13081610dd2)) (q (w 0x7dc2f4806b058e 0x42014c4650976 0x32c2fc8611052e 0x1cdc13081610052) (w 0x17a4163817d0dd2 0xa623284bb03ee 0x18bc2fe8297011d 0x17a40148529018a))) (q (q (w 0x7c232817d03ee 0x183a00fc0f30b42 0x19ec29a84090182 0x3042fc4029858e) (w 0xa5c047862e80d7 0x1d1439b840900d6 0xa4231815104c2 0xa624a817d058e)) (q (w 0x1064208821f06ed 0x2403a80850bca 0x12240d381f70052 0x18dc079801f0b42) (w 0x22430f803b001e 0x1b842f4401f8c3e 0xa403980d48053 0x18dc007801f0c3e)))))) (q (q (q (q (q (w 0x6dc0508054803f 0xa614a8215127a 0x9fa01dc23d0655 0x864133832901fa) (w 0x16cc126806b8376 0x1cec03d81650bca 0x1c600f86370456 0xc94039c14b059d)) (q (w 0x1ee14c824d051e 0x1ce19280730659 0x1ee0dd807b0b75 0x18dc2468071003e) (w 0x16fc009860080e3 0x2260c380b2810b 0x7e4047c23704c1 0x18dc038809102d2))) (q (q (w 0x28600f81bb0596 0x19fa059c21902f1 0x1792060c4bd023a 0x7c31b80c10166) (w 0xcb2050c0a100e2 0x93427d81d900de 0x1c40dd809103ce 0x1be050801f0532)) (q (w 0x24403482bb0b6d 0x18dc03784bd0376 0x222034c071003e 0xf42fe406f8122) (w 0x18dc47b8068807b 0x75402180ec80d3 0x7c10c825f059e 0x6e4441407180d2)))) (q (q (q (w 0x1cc0a382788113 0x1cc0dc85948143 0x16ea050c1bb0142 0x75a059c01f053e) (w 0x30615982b101ca 0x7c05080b30b41 0xdd40da40a180d2 0x97418c80710086)) (q (w 0x1a400f8219059e 0x69c25d81e900e3 0x99403c8069003e 0x119431b80a102ce) (w 0x7c14a8237028e 0x6ec31b80a1092e 0x22c03840b3803e 0x119c3f284bb0bda))) (q (q (w 0x28424b800f034e 0x39c0dd83290c6e 0x2cc00f814700d2 0x102c316810680e3) (w 0x12ec11a40c58812 0x1494062852d00e2 0x86416785e50086 0x3c0dd80e70652)) (q (w 0x2cc00f814700d2 0x1694056810680e3 0x52c00380c7001a 0x304070817b0086) (w 0x16740f68769019a 0x13841518215021a 0x7c18580710b32 0x3605081a700d2))))) (q (q (q (q (w 0x6ec038c0e700e5 0x1a400f800d00e7 0xca410c860e801b 0x1852050c0e70376) (w 0x1ac1bb821b0132 0xab418d826d0bfa 0x39c0dd84f90312 0x52c09d8055041a)) (q (w 0xa4c10385b680d7 0x1074222838900d6 0xc6c02a820d04da 0x284093813b0296) (w 0x1ae1f181bb00b6 0x39c10a81bb0651 0x15410681f88133 0x26409d814b0642))) (q (q (w 0x2c403581a70546 0x3c0068069003e 0x17a4034801f00e6 0x7c14485a0801b) (w 0x1ec006400f801a 0x1a4019406b803e 0x3e007806b003e 0x3400781bb0079)) (q (w 0xfd42fe400d803e 0x344838636801f 0x111c443401f8bd2 0x148c48086368067) (w 0x142c00f403d801a 0x18da01ec03d0c62 0x7a034c00d115e 0xf4123406b85e2)))) (q (q (q (w 0x96a039c01f053a 0x188424a846d02c2 0x12f400f839f009a 0x1cc06a800d0c6e) (w 0x187a039c01f034e 0x341cf807b809a 0x125c00e85b88133 0x7c04c80d4803b)) (q (w 0x1a433985b88133 0xf42d08073003a 0xf4035801d8c6e 0xe9408d801e80d3) (w 0x1684034803d003a 0xe0420e808c803b 0x16242048399074e 0x53c016863107be))) (q (q (w 0xe9400e8637097a 0x3401e83550132 0x1a606b85bc803b 0x12f403481650669) (w 0x7c04c82f10c6e 0xffa00ec01d007a 0x1fc006401f899a 0xbc42f4400f801e)) (q (w 0x156c2f3400f801e 0x1684010861e807b 0x214a010c00f06c2 0xf62f2803d00a2) (w 0x63c1098539021d 0x18dc31781a30d92 0xb1c00d80b1001a 0xd3430f800904e6)))))))) (q (q (q (q (q (q (q (w 0xebc2858271001e 0x105a028c0210036 0xdc00888970192 0x5f414b8051095e) (w 0x460108305003a 0x722028c20b0041 0x122437281610ef2 0x65c18382b280d3)) (q (w 0x87c04d837701d6 0xcbc00480750bca 0x42c034822d000e 0x3c28780110c3e) (w 0x5f42578637001a 0xdc20b8337003a 0x260108051060a 0x65c0748431005d))) (q (q (w 0x1c040800900ba 0xcbc19b8069045a 0xd542578037082e 0x143c010830500a2) (w 0x3431b817d001e 0x712004c5bb003a 0x24d431b400f83da 0x89c19440118012)) (q (w 0x53c28580e7074a 0x4400e800d063a 0x484010c61f0023 0x9ec01e402f8a16) (w 0x3c1aa80db01ba 0x840d3820b0202 0xc14004800d0c6e 0xbc285808b0292)))) (q (q (q (w 0x26008801d063a 0x16ea007c4cd0465 0x2403d401185e2 0x4600680110043) (w 0x74008820f0bd1 0x24026861f029e 0x9d41d14011801a 0xffc26684f906aa)) (q (w 0x39c1d282e3059a 0x2404a84090106 0x440a7801d0a1e 0x44c2f44011801a) (w 0x83c00e814f0022 0xa02008c14f003a 0xffc3e084cd083a 0xca406182cd06d2))) (q (q (w 0x143c00e80e7074a 0x84008800d029e 0x260048631001a 0x22008c0df03a9) (w 0xcc0e14021863e 0xd82017c29305ca 0x84318850504aa 0x148c2fe800d0a1e)) (q (w 0x24d42dd4033801a 0x34088860f0836 0xcc28585e90c6e 0x183a01bc0210c62) (w 0x17a4017803d80b6 0x8431880330a16 0x23a42dd401d803a 0x142c2f48037003a))))) (q (q (q (q (w 0x7601086310c6e 0x7430f80210299 0xbe01080d4803b 0xa5c00d80670571) (w 0x6ac2dd82550bfa 0x22c01785e9126a 0x18dc318850f003a 0x260108009001a)) (q (w 0x1424004400d8a0e 0x8610a8178803b 0x22017c4ad0011 0x56400440338956) (w 0x13619f8008806f 0x22028c4c50011 0x12fc004405b8952 0x19e08b800880bb))) (q (q (w 0x22034c8850011 0x56c004406b83fa 0x1d604f800880e7 0x2203dc2050011) (w 0x80c0044081835e 0x23609780088117 0x2200bc0170011 0x4a40044099823e)) (q (w 0x27e0b880088137 0x22050c1230011 0x64c00440ad8302 0x23e165808e8013) (w 0x24da059c2370481 0x662060c62f016a 0x34a013c067004e 0x184a033c0e50156)))) (q (q (q (w 0x2ae20480f10dd2 0x3ca061c2dd0c25 0x3431840c5801a 0x19e1ca8066818f) (w 0xd54018858500e9 0x32606285e9074a 0x187c069c2c70015 0x32406bc5e901ab)) (q (w 0x1f542d040c9801a 0x36e064806e81b3 0x95401581ef01b1 0x17a4006863103ca) (w 0x21c2cf402b8446 0x3431881a70faa 0x1b8c0d0800d03ca 0x36c2f4802b0446))) (q (q (w 0x17ba015c0c50192 0x5fc36f80a9048a 0x178c2cc800d0bda 0x90a043c0c5029e) (w 0x12ec1d2817f085e 0x1ec043814f120a 0x3140ed80c50056 0x178c05385e4810f)) (q (w 0x1a406c8630814f 0x29c0d0800d00f6 0x76c043802b03ce 0x1d340054069818a) (w 0x3403480d680f7 0x244031804080d3 0x79c01580690083 0xdc27e402b818a)))))) (q (q (q (q (q (w 0x1a61d2835501ce 0x6240c8806706ed 0x5ec36f801080cf 0x50c04681ac8023) (w 0x7841d2814106aa 0x29e11b80d8810f 0x13d2025c3a50095 0x39c01b83290fba)) (q (w 0x148c054c081074a 0x24e062814f0126 0xb2c12a86a30b75 0x24c06cc5fd0193) (w 0x3406b802b0bd2 0x20403780408057 0x2040204093818a 0x7d409887ae81af))) (q (q (w 0xac04940db83da 0x8fc001822e8127 0x142d0809100c6 0x35c00686310c3e) (w 0x187c00285a10292 0x31401580930c62 0xdc0134003801a 0x3404080e7000b)) (q (w 0x1cc04682c0804f 0x204031804106aa 0x74001402b8122 0x106164800a8007) (w 0x1ce02b83950741 0x2002046c2930131 0x246172814f074a 0x252049c00d03a5)))) (q (q (q (w 0xfc2f685bf0156 0x21ac0344099801a 0x16cc2f280950812 0xa1c04881e1001a) (w 0x3dc2db40ab829e 0xfc07880950b2a 0x24404c80ab001a 0x3140a78003050e)) (q (w 0x40c3b281988123 0x8240248011020e 0x53c03381cd06ee 0xea2008c59305ca) (w 0x440b183a5106e 0x17b431e85a50b7e 0x4da024c2e5029e 0x133402f853d0422))) (q (q (w 0x20440f818b03ba 0x62c1458097016e 0x126c0118011009e 0x16642d985eb0a46) (w 0x9d4172803f0a1e 0x24c006841b0092 0x3420d804904ea 0x102443580a88023)) (q (w 0x148c04685b3012a 0x53c287800d0bca 0x2342df40238022 0x1a543ed8409012a) (w 0x126291850f001a 0x3402482750125 0x53c04880110046 0xfc30f80c50006))))) (q (q (q (q (w 0x3140154011801a 0x17ba008c0110047 0x342f68231078e 0x4404380110006) (w 0xe3c04b88ea8057 0x19241e7870f059a 0x8c401fc003001a 0x1f841dc40498006)) (q (w 0x4c00680ef041e 0x51c00180490816 0x44043802b0022 0x5b40da401380de) (w 0x1f403b80e300c2 0x114417680070086 0x39c0138323015a 0x29436385e50586))) (q (q (w 0x2041e3819b0bde 0x342f68147052a 0xc243ed84bb0a46 0x4400185230816) (w 0x143c009800d0bda 0xae0088003043a 0x2e410780c3004d 0x9e0a38003001a)) (q (w 0xfc12b86c70c25 0x9c400680850d46 0xb2c43082cb0006 0xac0098011004e) (w 0x840088003043a 0x82406d40038006 0x1ec0208149043e 0x35400685e7018a)))) (q (q (q (w 0x8c0088003001a 0xb944004003803a 0x178c09585e48023 0x8605e85ec8027) (w 0x12443ed816f0b11 0x6ec01d40238006 0x9e10a82950052 0x53c025802f00d1)) (q (w 0xddc48280568053 0x20c02e8051074e 0xc41aa83a50976 0xb42df402b829e) (w 0xb2c053402b8056 0x1a2014c0290056 0xfd42dd402b80b6 0xa606285e90052))) (q (q (w 0x82016c163011d 0x34016814f0022 0x1dac2d04011874a 0x17a40b182cb0022) (w 0x7406280290056 0x85c04185488023 0x5041aa83a500b6 0xfba010c52306d6)) (q (w 0x5041aa805b00a6 0x84134807304d2 0x314008836b029e 0x860ae80028023) (w 0x10c0d280390391 0x2840cc804d0366 0x934008803700d6 0xcc00240298006))))))) (q (q (q (q (q (w 0xa400881b90142 0x6ec0738172800b 0x114400240298006 0xda40198089002a) (w 0x162dd83a500ea 0x2d40af4015818a 0x34008862f03a6 0xda4082402b8bd2)) (q (w 0x3641cc8295014a 0x76c00685bf01e2 0x5541d280110616 0x540158633071a) (w 0x178a00ac5e9018a 0xebc3558599033a 0x1fc2fe402d8022 0x16ec06283f5005a))) (q (q (w 0x7c27a402d802a 0xc28889050976 0x93414f8421059a 0xe9a00fc3a50066) (w 0x10240d1841d101e 0x8842de83d30fb6 0x55400882cb003e 0xc2f483a5000a)) (q (w 0x160628015005a 0x3a00ac0c10b41 0x114429e800f86d2 0xdc1d282cd05de) (w 0x7e1d280e705c6 0x5600880150009 0x1b7c174800f0351 0x3ec17180130bc6)))) (q (q (q (w 0xc1d2803701ce 0x8dc3d685fc801f 0xe94073801f05c6 0x148c288800f0006) (w 0x1024011400f8006 0x14441c6806d0742 0x6341d2852302aa 0x17ba009c0030bc6)) (q (w 0x17ac2f180130926 0xe9409f80030022 0x4fc11b4013801e 0x4c0b18767074a) (w 0x5400280c5001e 0x13ec01a8282800b 0x4416783690012 0x17ba004c24d04d2))) (q (q (w 0x9a4057400f833e 0x93400481768027 0x560aa81a70066 0x9b200fc0650005) (w 0x17bc129838d01a2 0x16cc0c6827d003e 0x442f58269002a 0x1f62008c0030bc6)) (q (w 0x9a4019829f0012 0xa42df400982aa 0x97405180f1063a 0x17f40098219059e) (w 0x554134830b00e2 0x72c1bb40138012 0x8cc1b4833900aa 0x9b402b826b006e))))) (q (q (q (w 0x5600181a9099a 0x4400480c90025 0x2400982cb0166 0x31401580050022) (w 0x140158155004e 0x187c002c01d018a 0x1600282008013 0x162008c0250162)) (q (w 0xa009c0030922 0x22c104401f8926 0x8e0a480470262 0x18c2f5801f001d) (w 0x54166882304fa 0x1ea007c00300c6 0x16c279401583da 0xdc13e800f06aa))) (w 0xf80c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,102),(2,152),(4,64),(5,116556755902524),(6,213),(7,6641395372868736745513),(8,1189007482136633384),(9,432381301912608809),(10,7822230224804497596460),(11,100616656674969),(12,905332388095271008),(13,100616656592982),(14,181),(16,855786745819889814),(17,6899820958027826855980),(27,1941548),(30,1523765),(34,35737819275309),(41,9445638276685834993760),(49,17248010336),(53,13154721836),(58,140751448383532),(61,954865387664564289),(65,15906611296),(77,11074297900),(79,1153051260469248096),(86,11074052140),(93,828762948495548542),(95,954878033189175392),(98,97),(99,84),(101,8707705472689256775724),(102,102814001905708),(105,116556755902517),(121,1736801),(132,1153043562679885950),(153,3006729),(164,10805780576),(223,11879456812),(227,14362927207),(232,105015911309438),(239,129205166825516),(248,98960409075757),(260,15705284704),(274,105015642677374),(295,11879653534),(297,122609975935072),(364,761197407736316041),(368,56631157776457),(426,14027399264),(437,119310501748832),(461,9445732885817342951520),(536,95668317397088),(870,5839167508),(975,783719254499467401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x14056802300f5 0x6fc066401f801a 0x17a401e80370196 0x1c056801f0047) (w 0x52003c009018a 0x1c04d8023001a 0x94c0e340078012 0xd541b580190736)) (q (w 0x56002800300c6 0x114008813309a1 0x17f424783dd08ea 0x69c06985110c5e) (w 0x4600680c70006 0x541278083013d 0x56002806300a6 0x4600680d30022))) (q (q (w 0x44009c0130b75 0x17a400480f30023 0x33a00cc00d000e 0xed4218809705b2) (w 0x18bc170841d0212 0xa5c00b80150796 0x2c03185110036 0x31c00280f303e2)) (q (w 0x17a2001c00d0006 0x2407980030026 0xe00680070032 0x6a008c0110bd1) (w 0x5600280c70d9a 0x6400385e90026 0xc03c800901e6 0x8240804003801a)))) (q (q (q (w 0x3840ef814900fa 0x1e006800500f6 0x3403580bf00e9 0x16ec00785fc802f) (w 0x1c0008063002e 0x34001800901e6 0x3400480f30022 0xf40e88020801f)) (q (w 0x40318017013a 0xc00385e9000a 0x34007800901e6 0x8943cf80ce8003) (w 0x1e405d82850292 0x4c0028015052e 0x40f885e90016 0x24079800f013a))) (w 0x7400680050006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h28 h33 h56 h58 h60 h62 h64 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1126 u94 94),(R u101 Z2304 101),Z4041⟩,⟨Z470,(R Z1388 u89 89),(R Z2643 u113 113),Z470⟩,⟨(R (R u78 Z701 78) u94 94),Z1597,(R u57 Z2922 57),(R (R u78 Z701 78) u94 94)⟩,⟨Z909,(R u101 Z1938 101),Z3689,Z909⟩⟩,⟨⟨Z159,(R u71 Z1172 71),(R (R Z2404 u39 39) u45 45),Z4067⟩,⟨Z525,(R Z1442 u124 124),Z2677,Z525⟩,⟨(R u71 Z746 71),Z1651,(R u57 Z3015 57),(R u71 Z746 71)⟩,⟨(R Z966 u67 67),Z2130,(R u33 Z3946 33),(R Z966 u67 67)⟩⟩,⟨⟨Z285,Z1220,(R (R Z2456 u64 64) u176 176),Z4107⟩,⟨Z579,(R u62 Z1507 62),(R u120 Z2783 120),Z579⟩,⟨Z791,(R Z1759 u97 97),Z3257,Z791⟩,⟨Z1004,(R Z2221 u123 123),Z3991,Z1004⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2541,Z4153⟩,⟨(R u78 Z631 78),Z1566,(R Z2858 u103 103),(R u78 Z631 78)⟩,⟨Z864,Z1852,Z3382,Z864⟩,⟨(R Z1072 u69 69),(R u60 Z2240 60),Z4016,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1132 7),Z2329,Z4045⟩,⟨(R u78 Z478 78),(R Z1392 u123 123),(R u60 Z2649 60),(R u78 Z478 78)⟩,⟨(R u7 Z707 7),Z1605,(R u122 (R u121 Z2981 121) 122),(R u7 Z707 7)⟩,⟨Z915,Z2011,Z3823,Z915⟩⟩,⟨⟨Z179,Z1187,Z2411,Z4073⟩,⟨Z535,(R Z1469 u157 157),(R u120 Z2685 120),Z535⟩,⟨Z764,(R Z1656 u94 94),(R u62 Z3166 62),Z764⟩,⟨Z971,(R (R (R Z2143 u34 34) u58 58) u170 170),Z3953,Z971⟩⟩,⟨⟨(R u78 Z293 78),(R u120 Z1224 120),Z2462,Z4132⟩,⟨Z588,(R u62 Z1515 62),(R u120 Z2795 120),Z588⟩,⟨(R u78 Z797 78),(R Z1763 u97 97),(R Z3261 u125 125),(R u78 Z797 78)⟩,⟨Z1019,Z2225,Z3998,Z1019⟩⟩,⟨⟨(R u71 Z366 71),(R u122 Z1329 122),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u71 Z366 71)⟩,⟨Z638,Z1582,(R u120 Z2895 120),Z638⟩,⟨Z882,Z1867,Z3388,Z882⟩,⟨Z1087,Z2251,(R u33 Z4020 33),Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u7 Z1146 7),(R u78 Z2362 78),Z4053⟩,⟨(R u78 Z483 78),Z1423,(R u60 Z2656 60),(R u78 Z483 78)⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u57 Z3001 57) 60),(R u7 Z722 7)⟩,⟨Z945,(R u120 Z2051 120),Z3866,Z945⟩⟩,⟨⟨Z184,(R Z1205 u56 56),Z2418,(R u33 Z4085 33)⟩,⟨Z546,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2697 u124 124),Z546⟩,⟨Z778,Z1750,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z778⟩,⟨(R (R Z991 u28 28) u148 148),(R (R (R Z2191 u35 35) u41 41) u171 171),Z3980,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1228 120),Z2472,Z4139⟩,⟨Z594,Z1555,(R (R (R Z2830 u39 39) u53 53) u56 56),Z594⟩,⟨Z801,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z3299 120),Z801⟩,⟨Z1023,Z2230,Z4002,Z1023⟩⟩,⟨⟨Z386,Z1341,Z2594,Z386⟩,⟨(R u78 Z682 78),Z1586,(R u120 Z2902 120),(R u78 Z682 78)⟩,⟨Z895,(R u101 Z1891 101),Z3505,Z895⟩,⟨(R Z1097 u150 150),Z2258,Z4027,(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1163 71),(R u78 Z2373 78),Z4059⟩,⟨Z503,Z1431,Z2663,Z503⟩,⟨(R u71 Z739 71),Z1637,(R u57 Z3011 57),(R u71 Z739 71)⟩,⟨Z952,(R u120 Z2056 120),Z3942,Z952⟩⟩,⟨⟨(R Z189 u67 67),Z1213,(R Z2434 u103 103),(R u33 Z4093 33)⟩,⟨(R (R Z572 u28 28) u140 140),Z1501,(R (R Z2748 u113 113) u125 125),(R (R Z572 u28 28) u140 140)⟩,⟨(R u78 Z785 78),Z1754,Z3231,(R u78 Z785 78)⟩,⟨(R (R Z996 u28 28) u148 148),Z2201,Z3984,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1248 57),Z2484,Z4146⟩,⟨Z598,Z1559,(R u120 Z2839 120),Z598⟩,⟨(R u65 Z840 65),(R (R Z1843 u35 35) u164 164),Z3328,(R u65 Z840 65)⟩,⟨Z1054,(R u60 Z2235 60),Z4009,Z1054⟩⟩,⟨⟨Z440,(R (R Z1365 u28 28) u155 155),(R (R Z2619 u35 35) u179 179),Z440⟩,⟨(R u78 Z693 78),Z1591,(R u120 Z2909 120),(R u78 Z693 78)⟩,⟨Z903,(R u101 Z1932 101),Z3548,Z903⟩,⟨Z1114,Z2267,Z4034,Z1114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1127 u94 94),(R u101 Z2311 101),Z4042⟩,⟨(R u78 Z472 78),(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),(R u78 Z472 78)⟩,⟨(R (R u78 Z702 78) u94 94),Z1598,(R u57 Z2925 57),(R (R u78 Z702 78) u94 94)⟩,⟨Z910,(R u101 Z1939 101),Z3754,Z910⟩⟩,⟨⟨Z161,(R u71 Z1175 71),(R (R Z2406 u39 39) u45 45),Z4070⟩,⟨Z526,(R Z1444 u124 124),(R u120 Z2679 120),Z526⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R u62 (R u57 Z3106 57) 62),(R u71 Z748 71)⟩,⟨(R Z968 u67 67),(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z3948,(R Z968 u67 67)⟩⟩,⟨⟨(R u78 Z287 78),(R u120 Z1221 120),(R (R Z2458 u64 64) u176 176),Z4108⟩,⟨Z581,(R u62 Z1509 62),Z2786,Z581⟩,⟨Z794,(R Z1760 u97 97),(R (R Z3258 u123 123) u125 125),Z794⟩,⟨Z1008,(R (R Z2222 u105 105) u123 123),Z3992,Z1008⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2554,Z4157⟩,⟨(R u78 Z632 78),Z1579,(R u120 Z2886 120),(R u78 Z632 78)⟩,⟨Z875,Z1857,Z3384,Z875⟩,⟨(R Z1075 u69 69),(R u60 Z2242 60),Z4017,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1135 7),(R u62 Z2341 62),Z4049⟩,⟨(R u78 Z479 78),(R (R Z1393 u89 89) u123 123),Z2650,(R u78 Z479 78)⟩,⟨(R u7 Z710 7),Z1606,(R u122 (R u121 Z2982 121) 122),(R u7 Z710 7)⟩,⟨Z917,Z2029,Z3824,Z917⟩⟩,⟨⟨Z181,Z1193,Z2412,Z4074⟩,⟨(R Z540 u67 67),(R Z1470 u157 157),(R u120 Z2686 120),(R Z540 u67 67)⟩,⟨Z768,Z1657,(R u62 Z3178 62),Z768⟩,⟨Z976,(R u122 Z2155 122),Z3954,Z976⟩⟩,⟨⟨(R Z296 u69 69),Z1225,Z2463,Z4133⟩,⟨Z591,(R u62 Z1518 62),Z2798,Z591⟩,⟨(R u78 Z798 78),Z1799,(R Z3262 u123 123),(R u78 Z798 78)⟩,⟨Z1020,(R u60 Z2226 60),Z3999,Z1020⟩⟩,⟨⟨(R u71 Z367 71),(R u122 Z1330 122),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),(R u71 Z367 71)⟩,⟨Z644,Z1583,(R u120 Z2898 120),Z644⟩,⟨Z891,Z1868,Z3390,Z891⟩,⟨Z1089,Z2253,Z4022,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u7 Z1148 7),Z2366,Z4056⟩,⟨(R u78 Z484 78),Z1425,Z2657,(R u78 Z484 78)⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u57 Z3002 57) 60),(R u7 Z723 7)⟩,⟨Z947,(R u120 Z2053 120),Z3868,Z947⟩⟩,⟨⟨Z185,Z1209,Z2420,(R u33 Z4087 33)⟩,⟨Z547,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u101 Z2729 101),Z547⟩,⟨(R Z779 u14 14),Z1751,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R Z779 u14 14)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2193 u41 41) u171 171),Z3981,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1229,Z2478,Z4140⟩,⟨Z595,Z1556,(R u120 Z2833 120),Z595⟩,⟨Z802,Z1818,Z3300,Z802⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),(R u60 Z2231 60),(R u33 Z4003 33),(R (R (R Z1049 u5 5) u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1362 u28 28) u155 155),Z2601,(R u65 Z418 65)⟩,⟨(R u78 Z685 78),Z1588,(R u120 Z2906 120),(R u78 Z685 78)⟩,⟨Z897,(R u101 Z1892 101),Z3506,Z897⟩,⟨Z1105,Z2260,Z4028,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1167 71),(R Z2376 u126 126),Z4060⟩,⟨Z520,Z1432,(R u60 Z2667 60),Z520⟩,⟨(R u71 Z740 71),Z1638,(R u57 Z3012 57),(R u71 Z740 71)⟩,⟨Z958,(R u120 Z2057 120),Z3943,Z958⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1215 120),Z2435,(R u33 Z4101 33)⟩,⟨Z574,Z1502,Z2753,Z574⟩,⟨(R u78 Z787 78),Z1756,(R (R Z3232 u64 64) u191 191),(R u78 Z787 78)⟩,⟨Z997,(R (R Z2217 u105 105) u123 123),(R u33 Z3985 33),Z997⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1256 u9 9) u17 17),Z2485,Z4147⟩,⟨Z599,Z1560,(R u120 Z2841 120),Z599⟩,⟨(R u65 Z843 65),Z1846,Z3353,(R u65 Z843 65)⟩,⟨Z1058,Z2236,Z4010,Z1058⟩⟩,⟨⟨Z456,(R (R Z1366 u28 28) u155 155),(R (R (R Z2620 u35 35) u49 49) u179 179),Z456⟩,⟨(R u78 Z696 78),Z1592,(R u120 Z2910 120),(R u78 Z696 78)⟩,⟨Z904,(R u101 Z1933 101),Z3555,Z904⟩,⟨Z1121,(R Z2270 u124 124),Z4035,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1128 u94 94),(R u101 Z2317 101),Z4043⟩,⟨(R u78 Z473 78),(R (R Z1390 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),(R u78 Z473 78)⟩,⟨(R (R u78 Z703 78) u94 94),Z1603,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R (R u78 Z703 78) u94 94)⟩,⟨Z913,(R u101 Z1940 101),Z3756,Z913⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1182,(R (R Z2408 u39 39) u45 45),Z4071⟩,⟨Z529,(R Z1445 u124 124),(R u120 Z2680 120),Z529⟩,⟨(R u71 Z751 71),(R Z1654 u94 94),(R u62 (R u57 Z3112 57) 62),(R u71 Z751 71)⟩,⟨(R Z969 u67 67),(R (R (R Z2140 u41 41) u58 58) u170 170),Z3951,(R Z969 u67 67)⟩⟩,⟨⟨(R u78 Z288 78),Z1222,(R (R Z2460 u64 64) u176 176),Z4109⟩,⟨Z582,Z1511,(R u120 Z2791 120),Z582⟩,⟨(R u78 Z795 78),(R Z1761 u97 97),(R (R Z3259 u123 123) u125 125),(R u78 Z795 78)⟩,⟨Z1017,Z2223,Z3993,Z1017⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z4161⟩,⟨(R u78 Z635 78),Z1580,(R u120 Z2888 120),(R u78 Z635 78)⟩,⟨Z877,Z1865,Z3385,Z877⟩,⟨Z1076,(R u60 Z2243 60),Z4018,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1137 7),Z2356,Z4050⟩,⟨Z480,Z1421,Z2651,Z480⟩,⟨(R u7 Z713 7),Z1608,(R (R (R u122 Z2998 122) u124 124) u126 126),(R u7 Z713 7)⟩,⟨Z926,(R (R (R Z2035 u38 38) u39 39) u56 56),Z3825,Z926⟩⟩,⟨⟨Z182,Z1196,Z2414,Z4078⟩,⟨(R Z541 u67 67),Z1487,Z2689,(R Z541 u67 67)⟩,⟨Z775,(R Z1658 u94 94),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z775⟩,⟨Z982,(R Z2165 u105 105),Z3955,Z982⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1226 120),Z2464,Z4134⟩,⟨Z592,Z1553,Z2806,Z592⟩,⟨(R u78 Z799 78),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3263 u123 123) u125 125),(R u78 Z799 78)⟩,⟨Z1021,Z2227,Z4000,Z1021⟩⟩,⟨⟨(R u71 Z368 71),(R u122 Z1334 122),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u71 Z368 71)⟩,⟨(R Z651 u69 69),Z1584,(R u120 Z2899 120),(R Z651 u69 69)⟩,⟨Z892,Z1869,Z3469,Z892⟩,⟨Z1091,Z2254,Z4025,Z1091⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u7 Z1149 7),(R u78 Z2368 78),Z4057⟩,⟨Z490,Z1426,(R u60 Z2661 60),Z490⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u57 Z3003 57) 60),(R u7 Z725 7)⟩,⟨Z948,(R u120 Z2054 120),Z3940,Z948⟩⟩,⟨⟨Z186,Z1210,Z2427,(R u33 Z4089 33)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1497 u94 94) u125 125),(R u101 Z2736 101),(R (R Z569 u28 28) u140 140)⟩,⟨(R Z780 u14 14),Z1752,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z780 u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3982,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1239 57),Z2482,Z4141⟩,⟨Z596,Z1557,(R u120 Z2834 120),Z596⟩,⟨Z803,(R (R (R Z1839 u34 34) u35 35) u164 164),(R u120 Z3310 120),Z803⟩,⟨Z1051,(R u60 Z2233 60),Z4005,Z1051⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1363 u28 28) u155 155),(R (R (R Z2615 u35 35) u49 49) u179 179),(R u65 Z424 65)⟩,⟨(R u78 Z687 78),Z1589,(R u120 Z2907 120),(R u78 Z687 78)⟩,⟨Z901,(R u101 Z1901 101),Z3524,Z901⟩,⟨Z1108,Z2262,Z4029,Z1108⟩⟩⟩,⟨⟨⟨Z87,(R u71 Z1169 71),Z2382,Z4064⟩,⟨Z522,Z1434,(R u120 Z2674 120),Z522⟩,⟨(R u71 Z742 71),Z1641,(R u57 Z3013 57),(R u71 Z742 71)⟩,⟨Z961,(R Z2059 u103 103),Z3944,Z961⟩⟩,⟨⟨Z247,(R u120 Z1217 120),Z2437,Z4105⟩,⟨Z576,(R u62 Z1504 62),(R u62 Z2771 62),Z576⟩,⟨(R u78 Z788 78),Z1757,(R (R Z3233 u64 64) u191 191),(R u78 Z788 78)⟩,⟨Z999,(R (R Z2219 u105 105) u123 123),Z3987,Z999⟩⟩,⟨⟨(R u7 Z342 7),Z1288,Z2486,Z4148⟩,⟨(R u78 Z626 78),Z1562,Z2843,(R u78 Z626 78)⟩,⟨(R u65 Z849 65),Z1848,Z3357,(R u65 Z849 65)⟩,⟨Z1060,(R u60 Z2237 60),Z4011,Z1060⟩⟩,⟨⟨(R u78 Z467 78),Z1372,(R (R Z2641 u113 113) u123 123),(R u78 Z467 78)⟩,⟨(R (R u78 Z699 78) u94 94),Z1594,(R u120 Z2911 120),(R (R u78 Z699 78) u94 94)⟩,⟨Z906,(R u101 Z1934 101),Z3610,Z906⟩,⟨(R Z1123 u94 94),(R Z2273 u124 124),(R u33 Z4036 33),(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1129,(R (R Z2325 u105 105) u125 125),Z4044⟩,⟨(R u78 Z477 78),(R (R Z1391 u89 89) u123 123),Z2647,(R u78 Z477 78)⟩,⟨(R (R u78 Z704 78) u94 94),Z1604,(R u122 (R u121 Z2980 121) 122),(R (R u78 Z704 78) u94 94)⟩,⟨Z914,Z1957,Z3757,Z914⟩⟩,⟨⟨Z178,Z1184,Z2409,Z4072⟩,⟨Z531,Z1447,Z2683,Z531⟩,⟨Z758,(R Z1655 u94 94),(R u57 Z3118 57),Z758⟩,⟨Z970,(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),Z3952,Z970⟩⟩,⟨⟨(R u78 Z290 78),(R u120 Z1223 120),(R (R Z2461 u64 64) u176 176),Z4113⟩,⟨Z587,(R u62 Z1513 62),(R u120 Z2792 120),Z587⟩,⟨(R u78 Z796 78),(R Z1762 u97 97),(R (R Z3260 u123 123) u125 125),(R u78 Z796 78)⟩,⟨Z1018,Z2224,Z3994,Z1018⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u71 Z365 71)⟩,⟨Z637,Z1581,(R u120 Z2889 120),Z637⟩,⟨Z879,Z1866,Z3386,Z879⟩,⟨Z1080,Z2250,Z4019,Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1139 7),(R u78 Z2359 78),(R u33 Z4051 33)⟩,⟨Z481,Z1422,(R u60 Z2655 60),Z481⟩,⟨(R u7 Z714 7),Z1609,(R u60 (R u57 Z3000 57) 60),(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u17 17),(R u120 Z2049 120),Z3854,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z183,Z1199,Z2415,(R u33 Z4079 33)⟩,⟨(R Z545 u67 67),(R (R Z1494 u89 89) u94 94),(R u120 Z2692 120),(R Z545 u67 67)⟩,⟨Z777,Z1749,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z777⟩,⟨Z989,Z2170,Z3959,Z989⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1227 120),Z2465,Z4135⟩,⟨Z593,Z1554,Z2824,Z593⟩,⟨(R u78 Z800 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z3298 120),(R u78 Z800 78)⟩,⟨Z1022,(R u60 Z2229 60),Z4001,Z1022⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1335 u89 89) u94 94),(R Z2590 u113 113),(R u71 Z369 71)⟩,⟨(R u78 Z680 78),Z1585,(R u120 Z2901 120),(R u78 Z680 78)⟩,⟨Z894,Z1870,Z3472,Z894⟩,⟨Z1094,Z2256,Z4026,Z1094⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1161 71),(R u78 Z2370 78),Z4058⟩,⟨Z493,Z1428,(R u60 Z2662 60),Z493⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3010 57),(R u71 Z736 71)⟩,⟨Z950,Z2055,Z3941,Z950⟩⟩,⟨⟨Z187,(R u120 Z1212 120),(R Z2432 u103 103),(R u33 Z4091 33)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u101 Z2742 101),(R (R Z571 u28 28) u140 140)⟩,⟨(R Z782 u14 14),Z1753,Z3211,(R Z782 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2195 u35 35) u171 171),Z3983,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z334,(R u57 Z1242 57),Z2483,Z4142⟩,⟨Z597,Z1558,(R u120 Z2837 120),Z597⟩,⟨Z804,(R (R (R Z1842 u34 34) u35 35) u164 164),(R (R Z3313 u124 124) u126 126),Z804⟩,⟨Z1053,Z2234,Z4008,Z1053⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1364 u28 28) u155 155),(R (R (R Z2618 u35 35) u49 49) u179 179),(R (R Z436 u89 89) u105 105)⟩,⟨(R u78 Z691 78),Z1590,(R u120 Z2908 120),(R u78 Z691 78)⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3545,Z902⟩,⟨Z1112,Z2264,Z4033,Z1112⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1171 71),Z2388,(R u33 Z4065 33)⟩,⟨Z523,Z1437,Z2676,Z523⟩,⟨(R u71 Z745 71),Z1650,(R u57 Z3014 57),(R u71 Z745 71)⟩,⟨(R Z964 u67 67),Z2117,Z3945,(R Z964 u67 67)⟩⟩,⟨⟨(R u78 Z284 78),Z1219,Z2439,Z4106⟩,⟨Z577,Z1505,(R u120 Z2780 120),Z577⟩,⟨Z790,Z1758,(R (R Z3234 u64 64) u191 191),Z790⟩,⟨Z1000,(R (R Z2220 u105 105) u123 123),Z3990,Z1000⟩⟩,⟨⟨(R u7 Z343 7),Z1296,Z2487,Z4152⟩,⟨(R u78 Z628 78),Z1563,Z2845,(R u78 Z628 78)⟩,⟨(R (R Z859 u89 89) u113 113),Z1851,Z3359,(R (R Z859 u89 89) u113 113)⟩,⟨Z1067,(R u60 Z2239 60),Z4012,Z1067⟩⟩,⟨⟨Z469,Z1384,(R (R Z2642 u113 113) u123 123),Z469⟩,⟨(R u78 Z700 78),Z1595,(R u57 Z2919 57),(R u78 Z700 78)⟩,⟨Z907,(R u101 Z1936 101),Z3613,Z907⟩,⟨(R Z1124 u94 94),(R Z2275 u124 124),Z4038,(R Z1124 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
