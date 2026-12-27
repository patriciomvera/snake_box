import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457980 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13892812828) (lf 286739) (lf 286739)) (lf 130303739125901) (lf 62128917192781) (lf 811091)) (node (node (lf 5435957257) (lf 139650460008506) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 139103322218653) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244511) (lf 7047274597) (lf 3359035)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 46734814781461) (lf 8389615723)) (node (node (lf 5570207763) (lf 14228676692) (lf 5570207763) (lf 5570207763)) (lf 12416622741) (lf 1843297) (lf 3244303)) (node (lf 35736342732825) (lf 140200551866543) (lf 7047028777) (lf 3342663)) (node (lf 15503515811) (lf 8560226109437932765320) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 123156845821996) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622125) (lf 6376104027) (lf 2089087)) (node (node (lf 117110136283269) (lf 125357748158536) (lf 117110136283269) (lf 117110136283269)) (lf 94905178124557991190806554) (lf 6913040483) (lf 3391773)) (node (lf 2617548835) (lf 106115288670369) (lf 7315742763) (lf 3178845)) (node (lf 6789194545579406164104) (lf 1794255) (lf 9372022478413690945710) (lf 15033171975))) (node (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 91882494649641645491191824) (lf 68725987057741) (lf 141304359002305)) (node (node (lf 14631256219) (lf 123159530176596) (lf 14631256219) (lf 14631256219)) (lf 139100906021037) (lf 13134568224772871192612) (lf 3195179)) (node (lf 55528357437477) (lf 55531042054213) (lf 68727060930637) (lf 3178861)) (node (lf 129205167055019) (lf 14027432077) (lf 132507192107185) (lf 1695768)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 6936768500368374268044) (lf 123709085556937) (lf 2072805)) (node (node (lf 82209907429036952849055752) (lf 13893107776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 9298167940976811344076) (lf 3326211)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 69823216705583) (lf 62129454243881) (lf 3277119)) (node (lf 8412526037914533249156) (lf 1035941177416278210) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 1564839) (lf 6510321697) (lf 3490065)) (node (lf 53328528744465) (lf 175926223028272) (lf 132506789404873) (lf 3260747)) (node (lf 26940786663461) (lf 647245) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 92368641532036) (lf 138550008840236) (lf 92368641532036) (lf 92368641532036)) (lf 62126769446959) (lf 6376087579) (lf 14093884496544902398014)) (node (node (lf 18143619751945) (lf 139651399532616) (lf 18143619751945) (lf 18143619751945)) (lf 104466222637210) (lf 6913024035) (lf 3244321)) (node (lf 6644129827) (lf 9445602264933595480224) (lf 15906726059) (lf 3277151)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 62129856946225) (lf 16912449543))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 68725718491165) (lf 141304224686305)) (node (node (lf 10477894764999764770828) (lf 138552693194836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139101174472885) (lf 61029808365607) (lf 3457325)) (node (lf 29140078338053) (lf 97926090784102505085681668) (lf 59930162339885) (lf 3244399)) (node (lf 1417261) (lf 15906611405) (lf 9445818464107210014928) (lf 15435874328)))) (node (node (node (node (lf 4630585349) (lf 94569274638376) (lf 4630585349) (lf 4630585349)) (lf 8707709974640019669132) (lf 132506252353737) (lf 1876149)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 1826911) (lf 3490053)) (node (lf 6375596059) (lf 12953575611) (lf 62129454227529) (lf 3440961)) (node (lf 10846892702916925472774) (lf 57729796874309) (lf 9298240007368016167084) (lf 3187075))) (node (node (node (lf 319495) (lf 98967589650476) (lf 319495) (lf 319495)) (lf 11745452199) (lf 794709) (lf 208915598884972)) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (lf 12953526441) (lf 141302345474257) (lf 3424537)) (node (lf 106113677893777) (lf 175926222913568) (lf 132506789388457) (lf 3244369)) (node (lf 10920940888539839889416) (lf 876623) (lf 132507192058031) (lf 11274616839))) (node (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 14967070875) (lf 140203773386943)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 59930162520101) (lf 3211559)) (node (lf 93469629776035) (lf 565315) (lf 62129722712165) (lf 3309923)) (node (lf 58827831894059) (lf 7315529805) (lf 13577312605488510992464) (lf 11543085080))) (node (node (node (lf 9961593105864873607174) (lf 12482895930) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 123709890977949) (lf 1157564759124345056)) (node (node (lf 88521223397517) (lf 131956428636256) (lf 88521223397517) (lf 88521223397517)) (lf 103915996946589) (lf 131407277777063) (lf 3244337)) (node (lf 88255274378863047984037892) (lf 112713432342661) (lf 132507057873125) (lf 3375473)) (node (lf 59926672416805) (lf 647239) (lf 9445818464106941382832) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 12470404363979179180050) (lf 974951)) (node (node (lf 14027202705) (lf 13422362691) (lf 14027202705) (lf 14027202705)) (lf 169328347856916) (lf 140202833862875) (lf 3211529)) (node (lf 35736342749213) (lf 17114341567) (lf 57731139051561) (lf 3178821)) (node (lf 11745435815) (lf 128107132035269) (lf 62129856929895) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 794697) (lf 17249050861)) (node (node (lf 83418980732527781374738436) (lf 17047249022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11585104751532957909034) (lf 1153045214564941984) (lf 3195163)) (node (lf 105563922071696) (lf 106115691389105) (lf 1080992018976014504) (lf 3391829)) (node (lf 128104447402121) (lf 1695949) (lf 9372026984762366017742) (lf 12885426183))) (node (node (node (lf 112709673787525) (lf 13893009460) (lf 112709673787525) (lf 112709673787525)) (lf 62125695639569) (lf 68725718605909) (lf 1153061708313116862)) (node (node (lf 10404368998033204142098) (lf 16107823216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665325) (lf 59930162274341) (lf 3408169)) (node (lf 29140078338083) (lf 1614019) (lf 68726792478765) (lf 3457381)) (node (lf 102816082665643) (lf 7315628109) (lf 13577312604388730732592) (lf 548888))) (node (node (node (lf 2214731789) (lf 125356808634426) (lf 2214731789) (lf 2214731789)) (lf 132503030833297) (lf 139103322218709) (lf 1157563658807279808)) (node (node (lf 121508719730843) (lf 131956697071716) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808194401632412) (lf 1071984270166769830) (lf 3424565)) (node (lf 125905692565667) (lf 117111747289221) (lf 130307900350637) (lf 3482023)) (node (lf 130304007577771) (lf 1695943) (lf 974899) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577765) (lf 62128917192777) (lf 811059)) (node (node (lf 3288604689) (lf 12885450816) (lf 3288604689) (lf 3288604689)) (lf 7084346957107568115856) (lf 121510330736797) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956091) (lf 57731273498697) (lf 3391803)) (node (lf 99517413499013) (lf 1630279) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 6241820693) (lf 8389615707)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 6510338141) (lf 3260687)) (node (lf 35736342732817) (lf 17114325167) (lf 132506789404901) (lf 3162443)) (node (lf 15503581351) (lf 1044945627757707400) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 125355869110316) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688749) (lf 6241869907) (lf 69826438225983)) (node (node (lf 98966516703364) (lf 126457259802696) (lf 98966516703364) (lf 98966516703364)) (lf 105015911211163) (lf 7181475939) (lf 3490077)) (node (lf 2885984291) (lf 7121298999747529801888) (lf 7449960491) (lf 3277149)) (node (lf 8560118009301034123428) (lf 1794243) (lf 1974385) (lf 15301640199))) (node (node (node (lf 918820095555379332) (lf 131953475846196) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318524526761) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 13134568226422339960868) (lf 3244331)) (node (lf 29139809902597) (lf 55530236715013) (lf 68727060930605) (lf 3309933)) (node (lf 129205167022243) (lf 14832738501) (lf 141303419363505) (lf 14227767320)))) (node (node (node (node (lf 13020446852) (lf 131951865233436) (lf 13020446852) (lf 13020446852)) (lf 8707709976289488486564) (lf 132505178579145) (lf 2072789)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (lf 3557187619) (lf 9298167940976811344028) (lf 3350935)) (node (lf 4228128799) (lf 69823216705567) (lf 7047274569) (lf 3350935)) (node (lf 8412526040113556504708) (lf 1646665) (lf 130307497500845) (lf 3473785))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 120960574849172) (lf 8255266875)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 12752191654) (lf 53332555735073) (lf 3178773)) (node (lf 53330676293657) (lf 175926223028256) (lf 132506789404841) (lf 3293515)) (node (lf 57727649128487) (lf 745549) (lf 140203907735787) (lf 3539327))) (node (node (node (lf 109960827576452) (lf 139649520484396) (lf 109960827576452) (lf 109960827576452)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (node (lf 2214797333) (lf 14227767375) (lf 2214797333) (lf 2214797333)) (lf 855787295844155546) (lf 106993846205060452603936802) (lf 3277089)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 16040943787) (lf 3318163)) (node (lf 8560118009301034107016) (lf 1679437) (lf 62129856913489) (lf 17046683655))) (node (node (node (lf 385055) (lf 12482797626) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 105180088500219139439820828) (lf 141304224686273)) (node (node (lf 10478164982626875818004) (lf 139652204838996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3522861)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 68726792233005) (lf 3285391)) (node (lf 59926672416811) (lf 14832738445) (lf 9445818464107210014896) (lf 16107044888)))) (node (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 123709085524113) (lf 1745077)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (lf 1482805) (lf 69825498701855) (lf 3514795)) (node (lf 6375858207) (lf 106115691405487) (lf 62129454227497) (lf 3473729)) (node (lf 10847144907794593103878) (lf 44535120437257) (lf 9298226494919463764140) (lf 3219847))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (lf 12819226795) (lf 696393) (lf 208915598884956)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 106115288703145) (lf 123709890896033) (lf 3490073)) (node (lf 123705863938193) (lf 106115691421873) (lf 128108474212521) (lf 3342673)) (node (lf 10920940892388331929608) (lf 745539) (lf 140203907735727) (lf 11543085063))) (node (node (node (lf 42334217805837) (lf 13087703092) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446957) (lf 122060556427418) (lf 140754603065566)) (node (node (lf 32437673631771) (lf 15302516836) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187757) (lf 59930430971973) (lf 3227943)) (node (lf 1351717) (lf 581699) (lf 68727060930667) (lf 3342691)) (node (lf 10994520702001000833058) (lf 6241755205) (lf 13577312605488510992432) (lf 12080021528))) (node (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 121510733455517) (lf 1157564759124345024)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971885) (lf 130857454854342) (lf 3326257)) (node (lf 95119098552483) (lf 125908377215173) (lf 139104396091627) (lf 3408241)) (node (lf 11068532859376786292772) (lf 778319) (lf 9445818463007429755056) (lf 94568469331996)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13087604776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 1744981) (lf 8523800679)) (node (node (lf 7674638256168252833928) (lf 13423370312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 17114603743) (lf 3244301)) (node (lf 35736342749209) (lf 140200686117039) (lf 7584161865) (lf 3227973)) (node (lf 127005338443943) (lf 114912455598217) (lf 69826572574827) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 109962706092076) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 794649) (lf 16980484317)) (node (node (lf 99516339626117) (lf 13422420040) (lf 99516339626117) (lf 99516339626117)) (lf 11585104751532957909018) (lf 9445746397716005126304) (lf 3244315)) (node (lf 123156108116112) (lf 141300197744801) (lf 1925227) (lf 3424597)) (node (lf 128105521160357) (lf 1679555) (lf 8855513644349823500462) (lf 1597447))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 51133398294557) (lf 140203706269886)) (node (node (lf 10404369013426501148690) (lf 16912449615) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665309) (lf 13134568226422340206660) (lf 3457321)) (node (lf 55528357404707) (lf 1630403) (lf 68727060930661) (lf 3539301)) (node (lf 102815948431523) (lf 14027432133) (lf 132507192107241) (lf 1597464))) (node (node (node (lf 3288473613) (lf 126456320278586) (lf 3288473613) (lf 3288473613)) (lf 106114751733905) (lf 123709890928797) (lf 3162371)) (node (node (lf 88521223348365) (lf 138553766936676) (lf 88521223348365) (lf 88521223348365)) (lf 9298010295745849426076) (lf 130857387475110) (lf 3473717)) (node (lf 99517413531813) (lf 125907840311429) (lf 139104127639725) (lf 3359091)) (node (lf 95119232770189) (lf 1827023) (lf 1007715) (lf 10469531676))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 103915460010125) (lf 62128917192721) (lf 679987)) (node (node (lf 5436088337) (lf 13087801408) (lf 5436088337) (lf 5436088337)) (lf 8855234388183685070992) (lf 139103053717661) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823350956079) (lf 57731273498665) (lf 3440955)) (node (lf 125906229502117) (lf 12027628456416746422278) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 5704818709) (lf 8389615675)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 12819308711) (lf 53332689952801) (lf 3293455)) (node (lf 53330676293661) (lf 1581121) (lf 128108608659657) (lf 3195211)) (node (lf 1035923583082487970) (lf 1044949476249747592) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 126455380754476) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 6241869851) (lf 14093884496544902529118)) (node (node (lf 116558702747780) (lf 131954818023496) (lf 116558702747780) (lf 116558702747780)) (lf 855787295844155546) (lf 6778806307) (lf 3522845)) (node (lf 3422855203) (lf 9445602264933595545776) (lf 109412288176133265261609002) (lf 3211615)) (node (lf 8560081976655523119240) (lf 1925315) (lf 62129856946281) (lf 15435874311))) (node (node (node (lf 253969) (lf 138550545711156) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 68725718556749) (lf 141304358904001)) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (lf 106115557138605) (lf 1062977070777794724) (lf 3309867)) (node (lf 55528894308389) (lf 55531042086981) (lf 68726792429645) (lf 3342701)) (node (lf 1053937981860438178) (lf 15906480325) (lf 141303419347177) (lf 15033171992)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 8707655931444491223180) (lf 132506252353741) (lf 2072757)) (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (lf 3557187603) (lf 9298154428528259072156) (lf 3449251)) (node (lf 6375612447) (lf 11732417495893935505438) (lf 7047274537) (lf 3375425)) (node (lf 1368103) (lf 4899528773) (lf 139104127393965) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 1818822) (lf 2072701)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 12953526453) (lf 123710025212113) (lf 3326229)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 128108608430249) (lf 3342667)) (node (lf 10920688686960707141640) (lf 876621) (lf 132507192090799) (lf 196615))) (node (node (node (lf 1155085) (lf 102266661453876) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 14967087323) (lf 14093884494345342271550)) (node (node (lf 2214797321) (lf 14228774996) (lf 2214797321) (lf 2214797321)) (lf 103366643761306) (lf 1876069) (lf 3178789)) (node (lf 11476967587) (lf 9445602263833815416992) (lf 130857723322538) (lf 3342687)) (node (lf 1400875) (lf 5436448837) (lf 62129856913457) (lf 10469212184))) (node (node (node (lf 647199) (lf 13087752250) (lf 647199) (lf 647199)) (lf 132504104607919) (lf 123709890978005) (lf 141304224555201)) (node (node (lf 10478164982626875817996) (lf 125359358771296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139101174472877) (lf 108203214782563847118798886) (lf 3178801)) (node (lf 55528357404677) (lf 117111747322053) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 59926403964965) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 16912449560)))) (node (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 132505178546321) (lf 138553767657652)) (node (node (lf 11879587985) (lf 138551351017536) (lf 11879587985) (lf 11879587985)) (lf 29140480991253) (lf 12913153249393756454942) (lf 3547567)) (node (lf 1318945) (lf 140200686117051) (lf 7047258185) (lf 3522881)) (node (lf 11342766243) (lf 114912455614661) (lf 9298240007367613317292) (lf 3375485))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 5704851481) (lf 1711436586065690716)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 105565532881064) (lf 1153045214564942032) (lf 3522841)) (node (lf 123708011454621) (lf 106115691421857) (lf 132506789159081) (lf 3227987)) (node (lf 10920940892388331913224) (lf 876635) (lf 140203773485287) (lf 12080021511))) (node (node (node (lf 9887797112474236461060) (lf 109963242962996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416572945) (lf 1810525) (lf 140754603065534)) (node (node (lf 32437539397651) (lf 15435874383) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187741) (lf 59930430971941) (lf 3309863)) (node (lf 29139809902627) (lf 680003) (lf 68726792478821) (lf 3391845)) (node (lf 10994736874783114616866) (lf 7315497029) (lf 13577312605488510795824) (lf 12482723864))) (node (node (node (lf 13825851536) (lf 116560715481146) (lf 13825851536) (lf 13825851536)) (lf 106114751766673) (lf 139103053766813) (lf 1157564759124213952)) (node (node (lf 121506572230805) (lf 139653010145376) (lf 121506572230805) (lf 121506572230805)) (lf 139100905971869) (lf 130857454854310) (lf 3375413)) (node (lf 99517145063587) (lf 117111478853765) (lf 132507057873069) (lf 3441009)) (node (lf 11068532859376786292748) (lf 909391) (lf 1007735) (lf 98966515908636)))) (node (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 5704933445) (lf 25233899624)) (node (node (lf 1812111379) (lf 1597519) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 17114587355) (lf 3162383)) (node (lf 53330676293663) (lf 12819325103) (lf 7584161833) (lf 3211591)) (node (lf 15503532199) (lf 1044949476249747652) (lf 69826572574823) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 13892943916) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 598041) (lf 16980353213)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 11585104751532957843482) (lf 1153045214564843680) (lf 3277083)) (node (lf 123158188531856) (lf 106115557171361) (lf 7449976939) (lf 3490133)) (node (lf 128105521225897) (lf 1794253) (lf 9372026984762365821102) (lf 13422362631))) (node (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (lf 91880723694654925561987088) (lf 68725718605853) (lf 141304359002353)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 13134568226422340206628) (lf 3522857)) (node (lf 55528894275619) (lf 1613893) (lf 62129722662989) (lf 3359079)) (node (lf 129204227498147) (lf 14832771277) (lf 141303419363565) (lf 13422362648))) (node (node (node (lf 2214731785) (lf 131953878499386) (lf 2214731785) (lf 2214731785)) (lf 132504104607913) (lf 139103322218701) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 139653278580836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564735) (lf 1908841) (lf 3506485)) (node (lf 95119098552453) (lf 125908377182341) (lf 139104396091621) (lf 3391859)) (node (lf 130303739125925) (lf 1958095) (lf 1007699) (lf 13087506460))))) (node (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 130304812884133) (lf 101553310987325458780586000) (lf 13651140118577370775602)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 139103053652125) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956063) (lf 7584161895) (lf 3522875)) (node (lf 125905692565637) (lf 15503794375) (lf 132507057627309) (lf 3424633))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 51132995510293) (lf 8523833435)) (node (node (lf 29139004465171) (lf 15301640259) (lf 29139004465171) (lf 29139004465171)) (lf 1564857) (lf 6510321745) (lf 3326223)) (node (lf 35736342700049) (lf 35738356162593) (lf 128108608659625) (lf 3244363)) (node (lf 1384489) (lf 1044949476249731208) (lf 110621361574202983892762670) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 131952938975276) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 6376087635) (lf 14093884496544902529086)) (node (node (lf 116560313360516) (lf 138551887888456) (lf 116560313360516) (lf 116560313360516)) (lf 104466222637226) (lf 7181492323) (lf 3178785)) (node (lf 6644080675) (lf 9445602264933595545760) (lf 16040960235) (lf 3244383)) (node (lf 8560118005452542083208) (lf 1925339) (lf 62129856946257) (lf 16107044871))) (node (node (node (lf 385041) (lf 139650057355316) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 68725718556701) (lf 141304358772929)) (node (node (lf 15944730714125) (lf 131955623329876) (lf 15944730714125) (lf 15944730714125)) (lf 106115557138589) (lf 1892455) (lf 3326251)) (node (lf 55528088969221) (lf 55531042021381) (lf 68726792429613) (lf 3211631)) (node (lf 1053944579064422562) (lf 13758931085) (lf 132507057856721) (lf 15301640216)))) (node (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486540) (lf 132505178579089) (lf 1876181)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 9298167940976408625308) (lf 3482023)) (node (lf 4228112411) (lf 11732696719070832476190) (lf 7584161893) (lf 3408193)) (node (lf 56628003282983) (lf 5436416069) (lf 9298240007368016167116) (lf 3539321))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 16040468655) (lf 6510256201) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 16107044931) (lf 29138736029701) (lf 29138736029701)) (lf 12416622761) (lf 141302345490641) (lf 3408153)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 132506789388489) (lf 3178833)) (node (lf 10920940892388331929636) (lf 745551) (lf 140203907735783) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 105565196386356) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672361) (lf 14832853147) (lf 141304358756543)) (node (node (lf 1261025489527668744) (lf 15033172047) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104466155389082) (lf 57731139264549) (lf 3227941)) (node (lf 11476983971) (lf 1597507) (lf 1941613) (lf 3514795)) (node (lf 32438747504683) (lf 6241787981) (lf 62129722695729) (lf 11274616856))) (node (node (node (lf 647215) (lf 109963645616186) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 139103322218715) (lf 141303419248833)) (node (node (lf 10478164982626875768844) (lf 126458870415456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139101174472861) (lf 108203214755541699262988326) (lf 3211569)) (node (lf 55528894275589) (lf 125907840344261) (lf 110016824868412175078228012) (lf 3342703)) (node (lf 26941055082509) (lf 663631) (lf 9445818464107209818288) (lf 17046683672)))) (node (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 3288719403) (lf 132506252353681) (lf 1040503)) (node (node (lf 14027071633) (lf 139650862661696) (lf 14027071633) (lf 14027071633)) (lf 169328347856932) (lf 15101321435) (lf 3383707)) (node (lf 18144022470681) (lf 12953575599) (lf 7047258153) (lf 3547567)) (node (lf 127004935774371) (lf 110514274869385) (lf 1957999) (lf 3391869))) (node (node (node (lf 22541129293829) (lf 11543273516) (lf 22541129293829) (lf 22541129293829)) (lf 12819226791) (lf 696345) (lf 208915598770268)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 1013431976714698912) (lf 3162395)) (node (lf 123708011454609) (lf 141300197744829) (lf 1049465172316979368) (lf 3342675)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 140203773452463) (lf 12482723847))) (node (node (node (lf 95117487743109) (lf 12080242740) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446953) (lf 68725987057755) (lf 140754602934462)) (node (node (lf 50031738724379) (lf 16107044943) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472891) (lf 57731139018789) (lf 3326247)) (node (lf 55528088969251) (lf 811075) (lf 59930565189677) (lf 3424613)) (node (lf 96218878664867) (lf 5167947789) (lf 13577312605488242360368) (lf 12885426200))) (node (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 123709890928845) (lf 1157564758318907584)) (node (node (lf 121506572230797) (lf 126459138850916) (lf 121506572230797) (lf 121506572230797)) (lf 139100905906333) (lf 127558852591782) (lf 3391797)) (node (lf 99517413499043) (lf 125907571875973) (lf 139104127639781) (lf 3457393)) (node (lf 11068532859376786243596) (lf 1712335) (lf 974947) (lf 102265050841116)))) (node (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 51132995624981) (lf 8523849851)) (node (node (lf 3422724115) (lf 14227767363) (lf 3422724115) (lf 3422724115)) (lf 169328347742228) (lf 1144037465621479630) (lf 3211535)) (node (lf 18143888220177) (lf 17114325179) (lf 62129453998121) (lf 3227975)) (node (lf 127005338427555) (lf 936859236700815496) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 11585104749883086422042) (lf 1153045214430625952) (lf 3326235)) (node (lf 1335331) (lf 106115557105825) (lf 7315742819) (lf 3359067)) (node (lf 128105521160329) (lf 1925325) (lf 9372026984762097385646) (lf 14227767303))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 91882494582086001678942224) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 14631010459) (lf 17047347326) (lf 14631010459) (lf 14631010459)) (lf 103916399599773) (lf 13134550210374361710628) (lf 3162411)) (node (lf 29140078370853) (lf 55530505183301) (lf 62129722662957) (lf 3359083)) (node (lf 129205167038635) (lf 15906513101) (lf 132507192107217) (lf 647192))) (node (node (node (lf 3288473609) (lf 138550948364346) (lf 3288473609) (lf 3288473609)) (lf 132503030800529) (lf 123709890863261) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244527) (lf 62129454243941) (lf 3522869)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 132507057823949) (lf 3424627)) (node (lf 103915460059277) (lf 1712209) (lf 1007667) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2457980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x674516ca1d0fcd1a9e30b8a2c84872a3c21b84a1071611542b186370f2e1e643c287730f2a1e943d187ef0f5a1f7c30f8617091e1f3c1218a030fd1090e30b859d0a0e191432385d10ba6044c043824300e21a9c385874d0e6612541d58406940714b45014a9b87c60f741ce49678b2e259a54cc31700e92a5e0b5815f104d2a5624d842c95232a44290850b10512a4e1ac835b07392a4640e850d11852a3e53d84370fae2a363338a8b86322732544c27b13292a1e15481c0950b0c8c03a4a8387fa0fdc2f84a7b886229ea540c2d5059129fe13d807494fb159c2b188f894f710dc3f2448f8a3a1872245c48f077a122a53cc6f90531279e13e834a8df31be44f3863294ef0c7c32b4a7588aa108c25b829909221be44b6864494e7152c0f24a7182e6076c1044a6f82e6065c0ed81508337066c2d884f494db09fc535c047039129a630f864894cf1e4433d80028e371e0438d4a658f0e1e243ba4a638a4a13ca530c5af09e5297e047801d009529763128a5b88c618ca52cc2b305451cb639683b68def0a6437b80ce94af059428981b48eab1e643aa4a5588f610aa529c311055526663ac84dc8db7266436d4a5182ca23f2527c631149b25cc2ec4a4b8686268613a826500e9097612e86ed8dda01c23acc9a10eb11ad62ad86308d631e2435846958d2a1ad2524c70f06551a7e34f8070948f1304275492f925e0a72522c2fd0695290e08a83308d1f1a3c36d4a41831a0aaa397c0710e5e1e4434e4a3f8b1a288a51ec40b0be528ee1578a39833a0aaa393c727076d28de090832a946b138c4c986d8946706345174a3184ae0cc2517c2fd055528b630c89029457028c0834a29886e1fba513c5350be528961b8802307d91d0e0ca82aa8e531d0c342c3b70d0a1ca2511c06104252886118814f03cd1ace3a786b2943f0a244a94a1d870e149427b4a1b927e0ca23aac7550f2e286626e85fb0c61285e09589750c61285648d8296942702c414f4a1186220b22507c44f01bd2836351876b0e11282648f863093fb025403a46ab800602e433d87910d5527de4fb89fd0ffd27e62d789fb0be127de4fb89f313f128162b985e893f3201427e88010ffa28241c38a05101610441ce8a0b13f20f242d484f293f30db44fc4a0b892e10b24adc95b0e0128264048501100e281e30789f884d709ac03a4a0589fa1474283851b0fe220243ff8a03870e2592500c5af13ff0e1c27949f793ee27cc40249f793ee18724fec43d0f9927ee140826d00e927e63e68437100527de391880f0c32202424d87cd087a1ffc4fac38708591c8e30b861c845f025411780748cfb19f439183b693e710ec3e649f185120a5a4f7c4c109b927b616484510cb527ae30f863093d3251c31849e78f121e6a2dec5470b7a08ec11a82c68c9b01fc03e832e8c9719342fa864a93cb18a415c49e38bf217fc32449e180b627624efc5fb0bfe277626f89a3925e0a5a39ec8e70cd2238239dc5b304d617c2349c7890e751a3637c86fd0d1a1a4c3cd873d1345276e2ff863293b301d44e8c1d913a1275e0ec807493ab1c941db49d385b20b224e8c31d058d1b0e34986c2939f0c8403a49cd8936195a4e5c38710c127260ed82cc938f0c4c03a49bd859226f416646978d2e1e8c32449c58c1620324e1c9a9133d270618d8074937f09cc0bf81ca937b08cc03a49bb93120cc24dcc91b0c3926de30c838710511b063cc86c0936b0cc44c4829e9367153c2f649b184e616142f949af827212fa4d6c619070e1fa24d5c5af0ca926a63ac861d0d1e1e2a4d3c61f0ace18c238ac715066126963128632934710a42fe86328dd307dc374863093431de43ce499f8982140426f499d863219524cdc22d00e9266634786fa932f181421446c58d2a1b12374c79d0ef21ba248ec91d0ea92656134807493271e643aa418b839607240a5818a93230c54164498f882219bc2f9494b8a1e187449a832e8e2b1c544a5861c931b0e1c27b46b98f261ae24c5c98b04de09cc449498b906a09f4423498992321c3a370c7930dc1261e280861c9143228400549858a0e18724c1c8cd00e9260620884be8eaf1e243ab486d90da002a4bfc60d12fb184c474497b84fa17c24bcc071076e1a7c4bbc7930e4925d649f833092e724f43b9497192de1dc24b1c9630f4525be3d287a292db1e243d4496b8f121e1a293c52709e925a6090833092cf12443224965833a13da4b1c7a50e19258623f84710791257e34a86fe8def1bdc3cc86ae92bb0c6432b495b8f4a1e524acc4670c651dee3bd860692af016c10949558e421a2e038868b0d4d254e0af829692a305ac14b494f826201d24a6c13700e9252e34a878e9293059414b4947924e1e6a4a2c28905310536109820f029a079a4a1c93f06552506319893f8e1e24f63cc87969277105c25d493985660d123aec7a50eb924de19589358f0e1e243884933800601c433f87930d3d1a0e00186818d061a02498c4dd125f1bec496c7790eb124ae34a87148e731e6439c492980060edc34087810e4d249e34686f8924b189431849238c62248630e891f8f2e24763cc878492371e1448cc7990ded1bb634e87910dd9245e0998074922b0bac09a83489227140428b88c3033a2072488c52b033a07221e2c3c50015243e48688f70a0e23e2486c50f0a0223fa485c2530651) (ReplayFast.packedGroup 6 0xf22003c0070791002e458800a8eff2294005477d916a002a3bcc7db00151dde442800a8ebf214c0054753915a002a3a8c7fd00151d3e454800a8e9722e4005473f9036002a39bc83900151cd644d800a8e572274005470b8f76002a1e1c3c300150d6e1ad800a869f0d3c00543bb8776002a1acc35900151a2638586888de71c2c37946e78e161b9a36bc70b0dad1afe38586be8d5b1c2c35643b78e960eda038c74b00e1000e3a5800288331e0420c46d38f021b4a367c7810d9d1c7e3c0871e8e2f1e4c4ea467f8f2619fa348c7910d211b7e3c886de8d6f1e4435b46dd8e2e1b72375c7170dd5181e3c486068d4b1e6435247038f321c0a044c74f0111006e3a7801a8d531de43bb45458f4a1512225c7a50895181e3bf86068d4b1df430345458ebe1512265c75109951a863a984ca88971cfc22544198e6a106234ec73708310ede39583b681131aa404440718d4a01c2348c69d00e11a1e350807080371a4400d40038d0e000a344c689000527e65418a9293c3199c4fc472587ea1c922dec2df13c10ff61fe85bc95e318644c249878c32261a540c311150129b629a8a6c955f14044f749bf8a6226fa489c5151225064e0188192832300c40c8441986aa1062265c357099516961fa85a486d70d441b545a387ea168a2d3c3f50b4d12561f9849486d30d441b4403f805e00fa1c2c0330709101e1f78406833714ac0cd4a73863e196a117c3fd045d16ee1fe85ba893f0fec24f437f86b20dfa2dcc3fd0b7116fe1fe85be8b830ff42e0438986b60e2237fc23514e503d607a8a0e83f707ec55786fe95df104c03a4aeb863219941a54ae78b3a130427649158632199c1a546ff8dfe119c48a4ad98cce2ac624d84b88dff27dc3fb878f15621c5c21186ff12892abe54782d303f60c441a48343056210dc53d87cd0f9e19bc33384670fd61fbc28e8a798c3e185c557861c8d471a8c038496d88ce29e20fdcad9151e0bac121841b052607ec53d8aeb12da0d241a18667056210dc3f587cf0fde1f5428e861715cd2bb6146828b02c61a0a3b5c6470ba6091c32285d302260964186c76b061925b617583171532016c0818107018e03840028027078e25b2575c2eb0cde0d2454c805b1276040c22880e083f72a3c175824308360a4c18881fb000e031c4f0810692ef12541db89770e890e5e1cb84f68cff19fc001496d83ce08223c3c78712da191a574c5170a3a23e2573c61d15cb1e1c3c787890e2e1e6c37f8a2895c707741054ad7934a03443d082bb0e0f1c5c38349d78dea1c063d28700933702544cd4961856a0aaa162c60309b907ee16f8ad112c22b8c03081fb07920374162496195ae275c4b04ae3820e009c0634ae18932195a33dc00302e219ec3c886cc8d2f124434b4adf8c060a6a56ec49b082212d24ebc2df13ad258616f8961020e040c10480dd0a92031c1e4801d07be026a56bc2df0416084c0ed805f00151dee3d2877a9453251421189a4941b076c16349d784020b1a4b0c2df13ae0822340c0d900061a0435d4725876e168c39287930ecd09964b787828487090c13283b88917124421643b9886e1f42132c41b0c5a09941dc8a8f1342122a3d1c3e907d6083a245c455122a122c30f87a30c5a106c22a82d3089e12341f483eb0426054c21b87cd016a18cc4a3829e89171154245891595622b52245c7a30c5a106c1dc848b05a6113c24683e907d6083c0ec894d0692199c51447a386220c6417e862d08360ee42458455141a1e543d287a3122a187c30b864714d2124454c8961086610dc3ee87eb0b3a27d43f44961826e19bc20b84bc922b2ac444047978b6617ba132ca7b151e1e5c132827515b201d23cbc2eb026a115456b89150686199c33782b115b225844d287970f421e6438b87850dfe251405887eb0fde1f3c56dc51d0e452b6621b87e092c310dc3ea87db159e258256bc2fd05d604d422a8ad7051218944d287950f421e9438b87010dfe0aec4a280d1014602c407e805b0fc22a6256bc31115ab10dc3ea4ad3886e1faa258c5eb096217b2568c2df159f077c1634acd8b561952565c61f0e46247c3174ac98f9e05943f34ac78b661952562c3dd07d217ba561c16511f12b061318abf84e201d255ec09100592aee13c826700e92ae62c084e4956f037c1644ab58a9e17ba363c0710d3a1e443634aa18b022a82559c5b50ca929e605a8a7887ef0fec1fb84bc956326943cb87a10f321c5c3c286ff13ee02d44a24aaf923e18ca506c455134a22041e0c61f0c650ee61dc83c109191dae50680708d471dac3514aab82ca210a227c44f05912aa62c385ee95272a4c555438186b20e02551c5290b5e17c2300c0e309191086300842109bd2a860bf84e4951f10dc3eb4243886e2a3c12187d7154a2a8c55084550f0e1e243cd86330c3e1fba550c1e908aa1fbc30f86330f421c5c37f8aa1155e1f3c0af861d053e2aa405a81350f992abe208866f08aa187c31987950f4a1e8c3f087db0c5a0a4c29a827d0be22aac2cb8471089e191c17e82b106960d144a682fb046a0b3a556c19905552aa627e866f082212f41fd844d15262aa455546f98c3e1be2555c5f10be60fa42a383c895530fec4fd4243886e1fac21b824315492a9e283851b11852a9621987dc9547185c3f74243886e090c550c4310fc92a7e226842c953b)) (q (ReplayFast.packedGroup 6 0x2e8c33187830f0a23ac4b7893d172214f44f54bab8c4a154c12b86310f4224ac4af83311753032c4a24ba782aa19fa5d2c1d704152e3e0448b8f086e239c5d2866f08412e965d18785127a1e3c495878312de232c44f87bf0c4a222c5988b43173a18c4319868b07b22e9439684570882238433188eb0c2e0c0c5344ba58c4a2e8c3c2893d0c6215545c64ba38c3a10ec30b88e10cc623aa5d0c56d076e1d8a5cfc7c1114625e25cec255024e0cc25cdc8f911da198c47e4b918c2e0c0c3234b8f81122e4421b888b0c4a2e643c2893d171e18c25ccc723087623ac33388e0972f10f445e47298e5211aa5cac80501761dfa5c9c4650ac218ba0abc4c502ad2e462e186250c5a0c9412b86790ce610dc24d84b707fe293c5c7c55b171b18444714b8991a2229c3e18978811302245c44b8b8a1e18244134b8990462e1e21b87ce970b0b9c5c1c2ad13f60d320b3c1270d0d00e601c8167036902260448b818fda2dfe21b88e896fb06d40a081b296f7064c0d94b798a5227fa5bac06107d92d9e0c68b4b855a0c6415548dd85221a0a397c5d30bb20894397840685e7165c2a6428f91ba0024003877c81130a3c43a87e301122d2c3f18b6705e6298e473843d087622f44c088e085e72dd4179885b14c61c8a179cb750c52185c17482f3111620fc18187bb08761c34470896f09722dde248864896eb23ac21d8ab111c12dce3888b6f92d61c8a5b3c63f0a9e18244bf88e310b605945b389f110b52d760b2825713e21bec48c868f0e1e295c0668330811302245a5c51709271824471408990ea0224249843b0e79124e5a588eb0c2e124c42d861d14c71e3c495895f16e6287c44582ed107d124e2e18b4b11d618a430b82e905e6222c5ae883f0606258c3dd8b6f11ca1c342af896f11c610f432388bd0b2e298a044c875169623ac30b897f0c3a1e3c495808911ce1cf4335888b060604ac195408990b623ac30b861d0f1e257c50f883f0f1a24ac3c1896f0512232c44f87bf167e2dcc445866d11c2124c30488e302ca0a6c05180a5015e02ac4018107009a017c04486870d0604fc4504b7386062dc612b832896df093c3148617064a0c0c3dd86770e1a1c4c4b786a90c9217645b6c49107fe12da579c8cd15e52d2e32f8421887623821b0c97f10b50a3e5a5843716da1f545b7828f0c2e18743c7892b12be0d843e98289143e0a643e880b505ee1f321b0c2e905e61f5c3dd87d0851f1f545b7863f0c52185c30e87830f1e1e144af89930a9e1f843ef87ad0fb2182430687e70fa60a245648a1f0536137427187d1015202dc21084c306ca0d842c6857b051e10fc00480070ef12dbe5b487ee96db145c5b5c6090fcd2da65588a7a96cf1bec48c892d0f0a2d9626e85f70c39234e2c488d2849b09340da4b638b0a163446c45898afa162446cc8d90012001c00548d391f2234c2c18009000e1d3a5b0c18d09d92d7e20884ba96bb093c12b883496972d2c56a4b5b837e1c9a0abc15709b92d2e21b8b4b0fae19b453d4b4b96961fac3348a7a96b30a2415d4b5782ee288c0044b4b96962d561818b538c2e2d4628e8257169f18745a6c78f12560ca25a5c7ef0cbe29ea5a4c60d0fa52d1e05d87788f770c0c57c467d807a06c21b5c3ef07ea175a147c72d0cfa1a2438c828f0f760daa5a2c6d10325298e1c38a629687046c180832a9663091417f832882531d1424a408982520222202c10b021a19221f9c3f507e619121aac35506ae1dea044c03b04b2101404444938c52124c5984b3f8c520c242cf86469043208459f4b418606192259fc00700121cfa59ec30316312cee36981929673167430d8644966f031c08345518aa2130c26e4b358bae12943254b338b3615442e94b3186161922597c49d0ca52cb602e814c965725c42e94b2993120a5a579c00715e52c9e1818a36964b165c32a4b0393420d32444c88916052c8e4a2830316412bd60038af49557057c55546db8db606d24ddc9bb12892c864c4832a963f0c141838686960b130428284dc90b321645824b1d82c2137258dc49f08592c663148b10962f02a405b8928962b0d8426f49638c520c0c194896316212c4e1ff84ba9623186c2ce8646961f060c3bc4b0d898213ba436c00710d92c2e1768b098b0a18fa583c03d0a3e06d257dc00715f52c1600480070ebd2c0e00480070eed2c06387891912a52bfe058829895fb000c37281d495f7002439b4af984960ca257bc387073d21b6004886c95eb00243a84af380122282549c24f0bb113ce2da84f2950723b428b88249503207c40c893293b30b7c02d820893ab09242a9897892af0b7c4ab48b98c3e1e0c3c7878512de24ac49e8a6906560ca4319810d08821254041868b0e9922d62da854c91631fbc21d88f4915b1dfc21d877891531fbc21e88c8914b226c44ec7e5087a22fa44dc43b08721f72442c31f059d214e25c84b7082219ca41cc4b7097e126c55d867283fb08040fe802c9037037454041bf85160a3434141b9837206fc15547fd8c2e1a9c0d0874a8fb70c7c16347bb898a1dea3d2c8270ab620aa3ccc6370c62117423486210e4d1e4e3f88165100d1e4646681db03be001c4504789804a018a3c0ca670d061b34393856502e1062610782090aea1604004800703110f2616f89d887130fe41c4438587e20d4c1c240098012) (ReplayFast.packedGroup 6 0x306630c8c1910f52f0e5e1829e986b029c34140db80ca048c03d80e901de111406d4219843a086427649ab8cba26aa50ac5f70c06145c0b28a150c3926c633489b0986705740b781bf0cfe30c60538298985f0a5c30184de985705946154c2d82ba1a0a615c16b04bd30a60b284e2984f16bc60841e7842608242ba81e6984b16a427a4c2384e6288a610c5a913fd307e287887c983b0e1c27c4c1b8cde10442f84a6180fe02042ec422f86320d1c11783448a47148c5304c198c3a185c4408c1310ee126c2168387182f21bc60ac43d0fa9304e21d87d49823126c3318652981f1864286861c981b21cc23b846d10d9302e13985ea981318842ac8630980f13fc59549d584b615844ea4c0586da21b2601c99309b52cae588859d1655300622b8bff8c4618ca5fec6330c620f6422b872697f70954096833097f317ec26d4bf7853e0a5c05781be97eb1a7c343867f037e029414c4bf3858a0a5a4f7c55b02ca27ba5e8c13115322f42526ca4d0c6d2fc62aa872697df1d5c3cd89ea96c3165c5b049df82ca138c4ef89e097db059414f4beb8a2605940d74be982a60a7a5f3c305060e25e25f1c55317c52f9612489d512f22f8e31086308b37167c2cd897897c305f402f8213041215240f34bdf92de1912576c29915da0a7a5eec4ff0c3616745234ae789fe2b9a5edc40506552f661cf835d09b52f5e32287a717ab24f44f54bd38bd208bc2f94bd193420d120e9c15703a52c160b28b04979f157c2e94bcd82560cba4cacbcb153226541a24bcb826209ec1a64bc982d60a7a5e3c77b0de92f1612b8b06978702ac3ea4bc1859e0b1c16a80de977f181c3cd4bbd823a0caa5ddc71d07092ede20583ec83cb08c40f24bb182de0a6a0f2c14f03c909ae13f826a974f1d6c5cfc95f053d255627684eb031e25541c24b5f88220e9a581c9b905312bbe57784be94c702ac14c45578aae298a0f1c1e302a12aa613c840f15512b964ba863695b30bac1a64ab193d625ce4b985d294eb1f842b389e1925a1e7431849698c6225cc2e848cd8ab60594429c631128e0a5a41cc27705ca0d323f0c56716391afe15c82bb0a82036435f872c89e7158c1278a4e822f095c4b440eb81a6045c075428395aa13cc28e850d0a42145c27e8089176e1f843f1885b11c622f447288e708762384208828315ca20e4475843b11c2232c44f87bf0c4a18b44458ba706061eac5af42838822233433185af13c20a0c2c085e88fc3147429084370fa61f743f584310fca10443f088398cde12fa3f0c51d0fd614843ee84fd0a1a1fa428b87e708621f9420882890fc2189431687d717622ac43e8858115b21fbc1818853107212442f68a690b2e1e9c53a893d0c652b665cf8ad8956313f430b8ab115ca23d2558c4fd16062ac25dcc38715292b9630b86a71192104450e838703420e941ce802106b12ac627e8ab115c92ede2798517176e2e325afcb7710a50a0e331828316be15fc2b8849915e52ede2798517086e2e3a5d8cbb1130229ea5d8c7d70c4a18b45cf87ef0cea185c3dd830308221c3434b84b6973f198c53d4b858b2e1912141c5af09ea17a42f5841704560a0a5b4c8cf173d2d761c388be9607198c572c8bf140223ba56cc5af0bd113ce2798ad494c7130c58e4a1780b6041a4d6c5ad0bdd13ce04489ad09e62b943f144f3935a02242798a17086e216c53188cb113e1efc5818723087623ac56c88e0960718943c28b5d127a154c3184a17886e1efc44f88cb10b6222c21d8ba711c21e3c30e86170972126c47549ad811213cc50b8b690fc21f8c58187eb135a1e1449e8bb1170a1f32581c7e10c4a2edc2b18b030fa12ede318879b12d626b25b4c7e30c4a1f5c4d687830f0a25bc49e863308be1f945b484b90fde124430b8b40975f0c045d7832a942f13cc0448437142e298c312843d087622f447084bf09722b64209849111d6260c30b87230f0625bc32285970b3a23941c381a309f52c0e17282ad1605285e21b84f30112222c50b8a62976b02ec4504a178c4a095c5c6855b142e293c47083ff097d2ece112821d035d2ec63128958975f042415d4bad843a1c925d5c5ab0ca513ce2798ad595aa21d25d1c27703f52e660958330848b0914182832894531b8434f44f3811213cc3f18a2915cb1f4c57289ac945328a44d68b990fd619bc53d4b91820e017c3bc4a29935a1e3c3c28b9112be24f451487d2935b18742198a7b0c2e1f743f789ad15292e463eb87df0f5a1f6431287830f1e1e144b7892b127a2cc4318863308be0f6422c87e517321fac33187ef0c2e0c0c5c8832b065214f4202825512f12e663128785127a18c42ad8b8f8c221f9a279c089171e10dc3df889f1196216c5d584f317322d7614486250f061e3c3c2870112be24f450f8945052e269431880a5015e05541ec80030d061b943938445057e0aec10f81d489e7232c44f87bf11162e9c3c784f31746239a279c7bf113e232c4458ba70f1e10f445e843b11c218b42e18b5d0ce6238c247861911ca126c1c38525096e282c279840915e52e9e144892b12be2cc45a18b9d128a0a5c34f80a5015e2e9a5d5c289113e1efc31283b51756222c5d688e7174619943c1878f0f0a23ac4af893d0c2e27ac4a282970a7e029405781550ef61a2434e4bad8aa628245cc4bab8c4a10ec4708bab11ce))) (q (q (ReplayFast.packedGroup 6 0x5e417e8c8d0a9e083c11f89a1192220ac44988ff169a303a648c2df1392076c2de81790a9e083c4d082fd1922209c49ac88f11ee303c49a8b7099230b7c4e481db0b7a05e430989d90a9e083c1168075013214242ad882d1202303c26087851326137c1ae87db0b7e15340048c8f89060fb2646c60b0622322e17e831f0a122fbc3538c87120a23ec48089a91785321e3538c8711f223fc644c61d123a2aba643cbf111ee22445b88c770e212fc65f88897178a219a642c61d0f0a264c49e862f0bf6187c26e88fc97e3187c5888b2b0f4e095c4c98bf1111d2fbe413882d105620bc5f78828990711ec25b451f904e20ac4178c07105105e60bc851f04212f165b8870d0e1e25bc4c989ef11fa187c5884635865218d438749d983b60b7c16385bd13922aec4ec8188974f209412b88f093bf076c16f82cc8a3f15e428f49d983b605cc4ec823700e91b6e2c6857b0011062610785870311147e2c580088a13147c36d88f70a1223e236dc5050a2623fa28fc827105613fc41445118a3e204c40e8827105614445d38c808a3f1b6c4ef85130a3e23024efc8f90a32231236dc6db0fa61f9c4ef87ea8db72f1443188c5007a1b6c14f4bc599061b645e2885513be2302641c9191326320414f885e9903156c2714a3591261f5c4438895111e205c28c855b146a2c1a63fc02b06b131f60558121136931ee48c893d13b60a6263cc0b3037d272616f80dd13912d1633f8b4498ef14743ab896b09ba17dc2474c75862a0b1a639c313059531c64968aae83db0a243c1878f0f0a1c044af893d057e0a5c0f6863098df037408146e98ace05843744c6d8ae618fa635c05f042531a632482270c89319e0ec820898cb03741644c638a920b1a630c1650f01317e2b28c5d88c218da629c16302aa1a0a61cc57f0ae20a3a363c6c7025d308e2d985ea9843161c2ba828e97ff03740824be583be15d42d4854c8e5f0374229459580621cba2c8c591077e16523b5c3f30ed52f8612d8be48e5f0dac3974bd186a230e2577c2eb17a1166e1fa859a87ef0fdc5774b5785e22d5a53fc2b114fd2656158899493df14244f7469986a21a625dac00517c12a063d88a8096c7161c6114a638512298a585c66517fd2bee2948c2091bf02fc5da45898af62d8a2bbc5770b1121ce3358b0a907b20f457d486d90e621b23c4c3e70f11069646f800718a5053e0a781a498b707641634c5983be0b3262bc46d08ee002262ac36302de137a629c8df00121d2a4efc55b13bd314627e84f4989f0bdc2bd863e989b021404185d4989709ec499498d8a5a2632624c56311f5311e0cc8c45863a0aaa621c0bd0ebd3106243863e987f05ac2af8bc284d30d141a38269129d2c360cb84f48a07140c5864c3d83021dfa61dc6c117f92c8659087ec98730d7c1b18928986f0c7c32a492f8abe05ac4978bc2983f0c7c4e64c1d8bea18c260dc19906460aaa4f0c55b13c22fc260cc1c3003e072260bc1590d0530362b189ea94ff0c44155819914fe303257ac61b0b3a156c27f8c070ba60bf43b882ab0eba063457a4967870e27fc4b3842c8b43186c18285a10c8d301e30f855b180d30560ba81810ef12ac62ad8ab09827222c129883e97df156c5f78bf0981b0b544a78342980b0c441a24bff86362b1a5f8c55b1787130427f84dc95cf186c5734b9f8a8e1702590c93d134d2bd626084ff09d924ce02381ca864f04b419382b90286085c49941d18e4e0744343429d858a0a72571c02107012afe590829e838f070c04881c69517037c1664871816a02ac3f1486b845a2afa31ac919127a0a5c2ff86349003200457a47b78a5a307211bc233046e05423c6c57515c51c660b2828d014a0a6a360c6210aaa18c201fc03f182621da357c999134d00fe01f88690f6e1b04357866d0e3221cc3c6861c8f6f1b04357803f10d21334439887f0f6e13f428a85010a1e21bc43d887d082219bc13e898f183621ac2d485b10b2625341f484be90d721a443984fd0a2a1404287886f10f621f4208866f131e306c2ba85b1129a07ec43a8c0d097d1ede60c861c8d831edc43588710f1e1e144af893d0d8221fc56a815d02de2a2c14c80a70d061e642b285550e4e2b7e22e8bfe951717fc4ed81bf15152b5614f8297014e02cc2ff828b13b61a0c545c63108ba11a45f84a6782d6159c14b85ff0c611e3627e85150a02143c437887b10fa104413e8c1b131e16a42d8858310da253423784be8d831b043ea47198c2e2a2c44046af8faa30e43ea80ab102a059428b8c1510de1abc5cf878e8d5f187460786af10f51b06305843710e91ace1ae80a315be137a34cca670e320da206dc91f13d500fe56a87d518722f0c0b28815007e21ec60b852d0d5e036c388896b0d311abe30b8bb91101036e0558bc302ca205401f887b182e14b406d829912321e1434cc61d180a307a06dcbc302ca20540b5803f10f604841958331043608fc0558c170a5a05bc0a987b710d60a340df86bb0de206740e28035019e1abc35986c10f1a036c30e850f04bd00fe5e1816502de057460b838b0f6e21ac30c85010c3a1e3c495895f0d2a1b143ea80ab02420a64198828d037e19fc35d869901b600fc0674bc3978630dc60b84fd0a02143c43d887d0faa301461cc43b10ed30162088873070e30841ce8a0b180930de48c89b90f0a) (ReplayFast.packedGroup 6 0x153c16f85bd03b632445068179064a189c47c882b050e2ba434b81770412054411f818d035e1b6434789930f162d9234bc2df1392076c2de817915d20bf404888b50ade1904643428785be272450681db0b7a054c104899b00120b3464883250aea0a1c04c815102f2189c56180911056062447382fd0c5a1f6c0d082a5120e19cc47f82a30c3e185c07a8431181e23c43c186970975189e4e480090aea0b7c2de81db192228340bc80910c4e15bc31681db0ec6054c3ed8bee8ec70bf40ed8209047e1f6c28f47558db62f1442f8c0710cd1b6e47b816510c118d61928bf10c691ace3ed8bf08c6b18d447b46278ade095c19289c9001215d42a782df0b7a076c6488a0d012218b40c481790c4e15d428483250a9e076c16f82cd05fa18b40bb820902a20a1c04a809900ee1f6c1528673054603d412b80050ffa18743c1878f0f1625bc49586a9065e17642e984bf0a761acc30f8acb0c92167c20283cf095611045b446b391d610c447a4627926a322a143c20902a208ac14345bf8df6249c496879b14311626121888a8adf0b7c0ed81a102a206244e485bd02f205dc048862d0c29144616f831114191296411851711c5122e17e8a0c87a31d744b78bdd16720bce1c1848a84071f6c2df40919392024410186db18422412101c09104060b7c0ed85bd041e0bcc55d890485e7076c2de82df041e2684108817302ee054c0c489c902f204fc16389d905fa266c116882b11ae218c3e388af11ce0a1c57480990fb6241c30b861d0f061e3c3c2896f12be264c35980090a7615342cb86470bfe17ec313829b09ba137c05b80a907aa24a2101c2df1392076c2de817911f623e42c489d902ee0842048c2df03b61f6c16f89c903b616f40bc813f05e60244538820f0412153c36d815302ee1f2446d886511f62424416850f0c2e1c8c12b87830f1e1e143c5896f12561b744c986a9036a06bc6468bc3185217642e985fb094a02042cf8b3b163d02460c482df000a27240ed85bd02f207a411f875502ee080c3d2851d012223ec46888a711fa185c39182c70f061e2c17e899b12de1aa41e8896100110f4629d854d0b2e191c2e985d70c4e0f441db87630add024617987a50a3a062416f89c903b616f411f875502ee080c0b981530a22170c04888eb10b623a430b87230f061e3c3c2878b058e25bc495895f13261aa417e899b045a0cbc14380990d6600242a685970c8e2cd42ff88e105361204515409183120b7c00289c903b616f40bc823f0eaa05dc10181730a22170c4358909058e266c1168287012202644ef8381001215342df843315ee23224efc00512c3121c59b486b847e1d540bb81730296144443582fd12c121ae3d2851d047e2d3417947a583120b7c4e481db0b7a05e411f875502ee080c0b981530a22170c09f881f1032204c3d8882d104e208c417850f0c2e187416387830f1e1e143c582fd133608b44b7895f13261aa4143855101321acc004854d0b2e174c323855d0bfe189c58b829a8eab0b7c4e481db0b7a05e4108854f0db623ec48486170a1e18743c586a90ba6167448081a102a10bce28885c305be27240ed85bd02f2225444b888f058e0bf464888170db6083c4cd822d050e026410881770a1e185c44a884f02ca18743c1878f0f0a25bc4af89930d66002417986470bfe0a5a359c48707da1acc083451185be27240ed85bd02f22684538820f041205dc36d886511f6242441685170e461e144c98a151919062616f89c903b616f40bc86130c1621ac53787a519260bf464a815102a6144410781890a9e1d5443288fb120a145c3ed89090c2e1c8c3c1878f0f0a1e2c4b7892b0dba264c3548c8d185217ec2528311112912963248257065e2fac0da85d9010a10141c983cd094a16523aac2df1392076c2de817910d629bc3d286130a2206246498c9502a2054c107854f15d20bf4273875510c622bc47c88b50c82187c30b861d190a1e0c3c7878512de1b744c98a690c8e2ecc6468c290882130c1e98724916b1f6c483475585be27240ed85bd02f221ac53787a50c2614440c4820f0a9e2ba406d886b14de16f43d282df03b627240bc8c93192a05440a98511041e153c17e83110fb623f431a88968a23076c4358c9502a2324c53785bd0f4a182c30982df139205e411f89a10406266c11689df00ea2aec04c8511192d18d62898b710eaa1c3a288cae902a2054c17e8511020e11542418635116a002231acb1b128218d447e8b7316e12506483861f12820ca231ac55b159618d44334b1b912e223c4498a358ab62b2a288c15102a6028c07a8b1b116a00241f6835d06da144451a4b1b8ce612fc58d83871149325e64985bd03b621ac4d0823f05fa29bc3d2860b05be27240bc88fb112a145c3ed8909169b2d343914c95834221aa649c2df14191e9616f89c903b605e4305882d0f4a184c305882d05be27240ed8179104e083c0c4854f192620aa3d2c82705be2aec41587a51927143c06d87db105d036e06d872290d70b7c4358a0c99232b045384c8d841e08242a7815309b921ae2de82df191a21ac5384c8d8c2616f416f860b13b227240ed81790a1232340a98209047e268456182fd126a20a440b8619169d24d617e893510be21944308c07063e219a49ac16512692b0e4158ac310c5323630985bd05be182c4ec89c903b6)) (q (ReplayFast.packedGroup 6 0x69464bca0311493246305889499170674635c52b18d527764ee88f90a2a231261ac60b11e52de606e8cae93bb146c28788c09263182c48048b180fe033a0d2c6171162069441783191976325a1edc477186a001c1ad842c834b22c40d2831916f2069465d88b0834b32dc6598b791162185c35388fd07b6069423d846d101e02ac49843db8c2e32420d2c6170d4e27740d28a0b070e22a20d2c617034a32f464580a3015610ac40783db026a12fa645c6170d4e24c64988907191622a265ec6170cde241c49880a3085610f41b688c893bb185c28b81650d4e2774498890715f622a24eec5f70bf2277265bc8b116f22a3465b4cbb8cce273265cca1d0826068c03a4cb78c2e32d63078c9099672de44588a8d0c2e2424658c60b19212de621b8b78995f001c004877e995b148428b88c096f32de42104cab887623ba651c5b509f5301e00483589773120c60349b7886e208a458cbb9192e22c424d842d136e327e21e881c9773186464b88b1087a327c4488bb9110d327e21e84370c32325c4588ca3193e22f44618cab184e2312655cb731953183c4604c9f9162325c65184370c3217d42fc849b1952327c3318411096a12f422a81150c661e843cd892b12be25ac1988299047e02ac55189f708f62392654cb7317722394653c60f11ed328e21e8437194622f4652c60b118d328e21b861919462ee430588e499472ee44804ca1984e0e222dfc5bf052d327e5dc88fe993b16bc29485e8992f325c21d8c9b886e23823edc7910fb532660ef87da992f2de421d882496f3183c30c860b116217d42fc843b11e623b447788cd11e216bc21e8b79117d28062948a00992b002439a4c9386ea02f42154c8d8a42147446248b18c2e20bc4588c8d115129463078a50991b185c6468c91886e23aa646c6170d4e0e1c50585f50bf2182c4848c8b120e233430788fc99170e1c57d8bc506da0692458c6171161322654286550b6601d24cec5f50d690fde48b83f6845f08bc4ce4c8791c212044014c8585fa195a63cc0a306ba2aaa638c2fd065531ae2d784f498af18244744aab88aa10aa52dca97155620421fcc5f514b509a61fc826882970fe40a54c3587f2315a048c3f9012127f61fc89fc94ff0fe453f499587f22652577c3f915dd253e1fc894e84d70fe41354b5787f22d5a525c3f914952e0e1fc8b82800f0fe40034ac187f22b02004c3f900112a661fc8a9893370fe44cd4a8587f22a124e7c3f9139d27061fc89c095770fe455d49fb87f227ea2dec3f90b7925361fc894c937b0fe44de43c987f20f224e3c3f9138d01d61fc8074922f0fe448b4c07817a0de42154bf1926a13825f7c17d038a008400e842a95130fe454441c9812602640e449dd814610ac1ae89dc97bb257c14b46f98df20a5a498c5f70bf20594289855b12620a6a58ec5f716392f2e28984dc963b157c2898b1c93430fe44d04049811e01220d6ca4103592f16294841107392f0e47d860b11c52ca6594833096e717d42fc88cc96d30dcc2154b6586060caa096c12d04b60cc25a6c2b105552cee13781fa966f0abc1514b358b9e0ca2595c701125624f415d8329175e18cc2228be08097012c0e04b1b8d4a13240b84b178c32187257bc56118b92bd62b0863694e3158423486369413156c06d49df843e2bf24ecc14315f927262b18630934731e414f496196e21c343878701123224f415d82b913e20a64318863317c6050c0b1809d0ac21114494494182be0a7a49fc48105c618fa49ac35d085522d60ae892890d7159c49147fd892a19123d2c17d18d51e8e0be802304251d8e0bd8a588adf18642b74755986a1c9a359c25112f11a5e17e83288c6b31c437d462792be27c22dcc9a309b915be2808c8887f71e1460743f987f20fec216451f8a02144630c8922891725ac30e42a582ca268c58242879412303a134c2d51796271c134422d865224fc4d3414b8ade052a101cae9105505e642f85171025052e16f81db0b7a080c0bc848b0295062653285d282f32aec2c3820e82970b7c2de81db19221f6c10183cb077e02443168189139205e428485b9029608b40bb8209042208fc2a783e907be19cc288828711ce23fc483861b0c3a10c43c788f1125612fc08a832e850f0a1c47e88eb0d4e252c08a84bf14f50a1e30f8b2b11ee2394353894b0862045425f88ee845b18b416f828717de0a942a7820f047e08b4288c88f1122225c6038892845b08b446b87c7115e23e447388631282155422c872706521c3c48c8297053e02dc0df422d8ab608b442f428785be054c5618209047e0a1c3aa86b2854b14243168c8717dd052e18881db05be16f44d0820902ee052c10187a30312001411e894f166d0a1e11f8abb0a3d08b60d385c30a122f1431a855b11ed080e16f89c903b616f40048a0d050e083c2a68abb045a15bc101428785be16f46488287054a144440b42a58b7a076c16f869702ee08244d081db13921a5c0bb815105be28342de8209047e0a1c31381790122223c3ed81a1054a225c57a88908d2f0b7c2de81db13920a1c313876302f21acc34b476385be27240ed85bd02f2144c288888e8d670b7c0a982091342223c0b2884e8d2f189c143854f05be272450682fd0122076c2de81790a2215bc35988908c4f0a1c4e480090aea0b7c506831111250a1e4e480090aea) (ReplayFast.packedGroup 6 0x13ec27a83870a71074e56585d908aa2c4a040c2570fce2ccc18282570c3e156c565859b02ae176422c872d0dae064c0d9802f0102074a0c4c4370312142630887d2831310dc0c4448b89161ea20c4c7ed0fd6139c284859d0f9e095c3f3861d0ab6062269bc43f0929348608d8d2099e324ac4af83290656096c1248cf0992b001c64a4d3588de27d2699ccab17cd33962a789ea96fb043436341678236059a5bdcb7d16f52a06083805f00151dc63ca87a112de24ac6618a688dc31724194459b86a20d5c26d45458c3e1e543d0896f1256191c53483290656167c086825b0d8d130e30f80b508ce25b44ac8ce518f61814145828d0f421e6c09181190e1e257c3498329053e10a412480191501074e18283070d3e1b84181825717ce166c59984c30ee21dcc2a2899303a534c600780ce92e300640df436b87e625c41b54cc3848a0cac0868cc29a5f095c1228b7106620c1c3634d2d8a6a09ac4998199038524ce29a826b126601d25e7c253179d34ae1ff839e9a53048c128832c86a70d4c1ab84ea9a4f0674295826b182a070a692c4590c652ac62ce84ff1561348e0f283c7156d2d7e4d385670eb22aba014c01d00522d7a0c0c7d505b21f420bac17b02ea060439b4d21824e1a7a68fc60d0fd934762c085f29367165c4d94cf98a0233e268dc2a302962d1a68cc03d0a4206d268bcabb0be5345613581c09a270fa41094d1186ae0d4427088a69a1f08d42e04d0d844613b2685c5970bd91ace60486b2883306fc20c877a9a1305940af8ba096b724f46048b5a9a0f119c6724279879209e44ab4b5b923231ec14c845916b5341638d83689a0715ec0ef820a98df11d463746ed8dda097a680c19d0a4d33fe53d88e099fb06fc14b4cfb91ca280c45e4cf98a2a1fa467bca030fb933d61e983d909c533ce21d8c1099e304646194cef82e6065c0e24ced92a2251c4d34c338d3e1a1c61987ba948f14045234ceb84c6319a674c5170c39337e2ce8cde96130bdc5844ce78ae62bca672c9430781338e012837e96032c0457c4085810a1b1a62ac29f18aa3386145828d0d552f1e3128bc699bf1d744b784ed0bf62ce266ec53519b92f1e1448bc68b7317fc2fd85b893c7278c14b4cdd882a0e924b1c25712c52ef6495895f1779336e3c7861c823b1e3c4af8945023a27c2655c077079130c660787830f1e1c04495895f19562ef65de89a393460a346184bbd848a2c541958bbd06611f8626085050fc133661ea869887430e845b24cd7828213ba61ec175187933561958329010609043634cd38cfe1b440c84cd182ea0604450411d802a0a2418186290f061e3c380892b05762d9408e8328978f2f1c4f84ccb9576084a0a7c2c7055608c40a74cc386520cac12a86c69983092c57c815f184e091418381b5197301f43634cab8c520a245b28b31175e1b1c1818083065131a61288330984f092c1984c0b807e21e2514c7010ef60aec15f84c305fe28a40ea4bbd84aa2c7a58ac11902461a1a4d1cc530f7526362c088ec93130c1c5de47bb93460a5a392c05f114117e663487250c8914664c98c2e874326244f8435f82be27c44c487ba834b007c01583a081ab069430c87e918162c5424d835f184e069406a87ea86bf199c4ae40d5834a1f5c28c819d162a302c24d898d0fba1eb43ec87df0bee17d42fc851b19561f9c65c87ed0ab626743ca87a10f3610cc380895f0eae1f8c14c829718aa136c051815d06ba0d7c1c7842b149e25a423d825b0b2e1f3432d8a7301a932e60d28519033a263464bc7dd0c162f7621987e2962b325c28cc519034a1f3a08ec09d0239280642482eb101927d600380090ef1035601f82fd01a914660d38c0b034a32ac50085190fc6182c6138b148a3306946058a01093632ac3f381a715922f743ad851913ea1f72500c1a5140230425eec5f917b928060d28cab181632e43f58a01114932e60d385c30c162c52655ccc11956069455283870a4a287465c81a303420e9403a80430ef133060d2860f0fc532ae0d2860f182329ec3f14c0b8c2e06943f74bad882a2a8a4ccc9990c612dce2958c0a87f304944ba83f883a3001c004874e81ab17d42fc82bb0572035406b80d30d06074204ccc890bd202642f54327834213da08ec11d064d25ce4b98630962b06943e787ed0fd62dcc3f344af8bd612bc2f64a8d8a7a2eb228cc5f70a322c52353c49d0cad06966088cab151a069430b8cc30d4d30466088619197a304465586a70936069421683891982198c29a841104d612d4662c46d13f133066088cab0c32182c4808cc111ee17dc2fc88ff121e26742ad87a10f36257c3ab829909b6028c055835d14aa2022660cc110c3232fe3078cbc982330440d2819d197d30460d28c11140610f44434c118c1e106c6628cc1034a280c60885970b5e27746648ccd199e17dc2fa85f9133a156c21e87a10f3625a43de895f0eae0a6414b84db015e02940ae83cd0d3130460d28cc5140632ac6088ccb199f10f44624ccb99823314655849b0cb60bf466585f9199e26743d0892b12be0cac0658298999f06943078a03199b10f44604ccb834a280c664c43d118d0f6e23683da998f14ac2d784f8998b185c0d28cc3833a26344544cc1834a06743058cbf931a2e5e21b8b96997b10dc4724cb785de2652659c9510ace27a2655c6191956)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc38b81290bf134d60b28a1509bd34ce55287e28edf185c04087ed0fd21dbc3e74b218c2e140430e8b210f0933ce30184e0845b33cc1164c0786da301a697c14b0ea52dae30f86b4935f10445b589ae998b33144d74d279a4e1fd416f88309a4f0b6c16c87f29a370c1c18286ec9a0705944f84a8d93d60f041ec8441151934064f583c1181233de1ec8728998315ac2ac872c845b269c0b5822d0f420904660892b02360caa357c16b0d5d33ce1828307134e05ac3d08cc11256257c1988bf702cd207e060877e8223112414480d50c3e1c341aa8110898f131c2754449824202ac591411185120c0c06a861f0e1a1c3c380896f123224f415d8a69128a27ac4d281110892029440f4ce397ee314c0528aec99bf06345734cdd817a041a660c9a704a21e84343895f17ed31de0ae816f02d6246449e829913d61b0456f828d0f0131be05e877e957f04840558abe987315945f34c218492059a5bac40d0b0e2dd25e3c18302ee2282357c5670d5d2e3e326837f07ca08325bec25512ed2d46355829e8a8b0c14183892b0dba2ef42a2833086f70dec1dd4b47814624d2587c2df15a231944fa48b9817a1de240fc3d90d7d06b636e892b04962be4613824505fa0c1c0c481ac8a73185c04087e90fda14e469387ce8a7329ec3b78b8f0f9a187c3ef87ad0942185c28b861d0f0a24f44d387d1103e1f541818538903f0bc40a58b47161e0a8a3b7c61f0c2e29ec4ac879b086625ac3ee861d0a5210441c38afb0a2e0c9c1ce8779141627d41bd87e68c97142c28088c08a8b06240da4033806600c427741818fda151430887e70f9e187c3ef87ad0c2e140430e85110f0a173c2b3893d060606044ac881e8a8b185c607861f0f0a24f44ac87cd13261f7c3d68a7b094218cc29c846508b22e3c18187d50fb21f7c3d687e10d8234cc3e8445b8dae1dba048c43701210d5e1a88357114e143c26f40918c2e29ec25085c30a8a024422d864b0c3a141c28784c312e1192e3ea86290fbe1eb43c1878f12de24ac59f86490b3f0cac194808316f9116e2e1845a8123170c45c8b510b8622e422d87cd05c629ec24084a10a8a0244391860d0c961e0c3c787d304a625bc495895f0fa2052c2cf46b384821aca5c9c0d5178d07b631281ec9723156c63b4a8185be2a02042c3ef01090a0e0d3828297170b8c6374b6d85c2340a5b5c04719b92d2606a848e966b1284679476385ca1d8a485c585184115f62be8c388c9b0f9c671464b8f9a18743c7892b0f161aa43c1896f14f6120419781150c961fa42198cf68c9716742eb8b6d0c95167e48587d10f9a1f7c3d683290656096c12481150d8e2e4420280a30bfe0a62048c62d14f612843d687df0f9a1f3c24082e304ae18743c1878f12de24ac4af86dd065e04545a48cc10fa202443048b910fce2b240518a57053619342ff8647080a167c363445b88b62d4445c49718a3a1f3a22dc8b90a8a25c430e878f12561f7c3d68a7b09420ca4195825b04920464343845b169125c63ef87d90f5a2e4c5a4454586061f544b8854511722cd45a8c50f16d52cd63d6861d0f161aa43c7892b05fa0c1c1828a7b09421f341718c65166a1f444e88a0d15a21de44fa817d0b1a01d41388a22966b1f7c1298331010a175c2ec85970b3a157c59a497186061f5453d88b905fa15145c5861d0f1e1b7401784a112e22d425c5c51d1715330e0548cb9851a0a624b8c293064a1f7c3e687cf056a0b8c28e82ab058e1874118878f00ea24ac03b8d2e8a8b15145a8402f805e00c43d882570e7314740d945458f5a1f643ef8b930f9e1ce412d81230662151438847398f5a1f643ef8b930f9e0c1c1828a7b09422c7c22d85070a1e122e28d848a88b71eb43ef86a30e921b4c3e787d9016a18743c1878f0f0a257c39c829912e230cc302828b0852064422d84c3092a337a5c9c51d177a336a5a8cb4911712cde23e8d349627096c4bbc123066125c63dd8971053122e621b808181021fb23c3c4c90d49173e30f878312de191c3c7892b14f61284194821d11710206569861f01021b843c38b1313d5098e1318074810310dc04083070b9e25dc4f5855b09852cd63f48d010fcd25de1e0845917c6187c5c98a7b09421674283861d0f061d744b7835307e625dc59c4b3382f62cda589cb1316691e1e3ca87a112de24ac32385cd06511b8630f861d0dc21e1a54ec25314363032370c61d0f1e24ac3708922830306043e9481f8faa1f4c3e687d1055e05ec68d45cf8f3615164b5861d0a0e143c261c43309171fa454e87dc810302041b5c4370fd9020621b80810fd629ec250836b16a21ec440c881f0986122c21b85448917187c4f583c117261164589832906562f842e7848b08092c4e386871112de25ac32385c50c390dae21b87cf086e095c18383050c3e29ec250848f0a3a036c3c787850f160dac2a9856112561b7449e86a9066225641e0818908b206cc01880850bae16745bd86d10fb21c5a040c4370fda02045694a8182962a0229cc7830f1e25bc4958cc30c91020621b808083a7274448b810681031f3c2848080831300bc65c40818312187c2478785127a2e4c60689590f161aa44c9878f0dba24ac3c1896f04ae2ba41b58641064a19cc53d84a10102191c324832f0b2e167c2488115080a074c2ad87c311ee1b1c32681b3031a) (ReplayFast.packedGroup 6 0x108421b88e9055e24ec43a8625107e0c9424d82f911ce195c609856305fa286c318493b863e195c32a82ab093a079466542f9886e0c941578c1b093601d45d5827f183e1dc417c8cd10546031400e8a8713991dc609987711a4a24ea699c45515ba2e5a020c2df02fa017c6758379008201d25ffc47317fd34962388af29a17156c4714bb5827a01cc1388bb487ef14d4208847b07ed2ae629a817f06e62ae2131c1c704c6070a663c19d198d251e4d289471289341e2418473195d2ff6393862317f933560df8cd499f30f3c3944cd5853202942114c4984a62f3c62485d287ef1cec1fb4c2d82de30b2082c10501160402020c04102fa00b2665c885058e0b6c06f4ac780ea273c5634c698ab62b925e2c415144d2dd603a8a850b6e19522bbc57711a615cc47c4add8cc62b725adc87b079221125a7c45513b50a4614880d8966f15fc29785e89287250c3184b218eea2f3a58ac14d00b601d211ac54b046a16ea57ac51302c206ba479c80d08fe23ca505c239055526ee12d89ba93db12c449449b1822a0a0a4d7cabb0bdd265e331849b081a11fc32c84bb0b66245a3b8c91708fe24ea3b7c18504151db622880de8b9f165c53941f393da037a02ac4650b9d004e0fa81f3002601520f2c54b03c90e4603382270baa174c1c884068b9f15ac31b453989621b044bc84650aca18da284c46515e912c63118d2488b3011c04d41e1855e34b20d6c23300e9060606e810500b626f207cc05f0306332a048c00b15821e92035c0810c1202443f587df0f5a020460887ed01f214e421987dd00d61f3c60787e9070e2bec5058bc506de27d2035c08101221fac03587d10b02304430b87df0fb21eb43f680f90a7210cc3ee84110c3a13f430f84cd02fe09cc55c837b0bda0dbc49585970656191c08a87a7127a27ac1e0845508b2119425b8ba1092e14ec4fa406b8c2e304425081810fbe1f643d687ed01f214e430f8091035a1f3c3b88af9181e27ac1e08c090e1a15ac22c83b712de0fcc3b6864700d6168a0d6cc1101221fac30b87df0fb21eb43f680f90a7210cc3ee84110c3a13f404081ad04d60dec0f0850886f7187c3d087ab13d626cc32341e18c3e185c495895f065607843d38404835b304404887eb0c2e12840c087df0f5a1fb407c84330fba10440408cd5125612c207cc1810f9a1fb404887eb0fbe1f643d686170102304417e8303060e1f541bd87d1035a1f3c30887d308661f7420884b112be03e46618251163e151621184d7816e05a414f44b18a62187c3ef87d909421e843d589eb078230242a7856b08b21c5c3a28495095f09ac685864481f3304404887eb0c2e1eb43ec87df0fda0c0c1838305010206043e682fd0faa0dec3e881ad0f9e18443e984330fba1044298861f094224ac4af833103c2045436387a700ee12bc07c84b718ca11fc4fa826b00ea15c42d684b088471a0c0df8159052d0dee0a58b0f08fe0dec5ba41e1927a27ac1e0856b08460a7c0b48b5a81f310443e684af096e11c423f80f900ea27d40f082ce895f14c424884970c8a09ac2cb84af0afe130e2b889f4835b0c1c0c087ed0c3e1f7c3ec87ad0c2e024460884a1064a069c12584c30fa60ad40af85450a1a06b43d087ab13d60f04604856b08b20fca261c6110101060604084d70fa202443f587ed08661f7429785cf0f361a4c233861f099a1dbc3e7817f09862ae40c0835d0fa602d44cb896c89af02443f580810fda185c21987dd0a5e304420885cf0f4224ac3ca896f01c6187c3ef87ad099a128426b8d0714d2191c1948d29022a04642488597047e090434584b70bda1d341f48d370919135e3f685cf0f42257c495861f0fbe1f643d68307060a1dbc3e784c303021f4c4b684d719860a2c0b4867f0d061a7c58a8c6883030a4c0c0476f8fda173c3cd896b034e303c3b7408181021f8a4acc4d513d524fe30b850f04a62d3a370c6170a1e1b822e7c61f12b1135e05a829e8103020430b809109ae304425087ad0fbe1f9c3f586690c1a1f4c2e787830f1e25bc495895f127e1f342408b090fa205ac66a832b052e17fc202493f982221c449f45cf8c3a145c67c87ce8103185c04084d718221eb43ef87e70fda14e430e84fd0a02145c28a87e90f9e1f741c38411074a2f14193804506b114e630b85ce89af1f8c30b809109ae0c0c17e8c11064a1f9c3ea87eb0c1a19a43e985390f9a21c421987dd127e1e3c30e85010a2e1fa43e7838715f62cdc4d7493f81221fac21987dd08221f7c3ec87ad12be2ef414f87cf02d614d44d887d08a7319a4171893f18ca160c4fa848118d9135e6088d3306060bf43f187e70faa1fb429c87d31a7a135c3e887cd08fe2c3a29cc2fd06061f5421987dd0c2e020429c87cd08e211fc4fa8b0f15f61f4459087e89a6734cc3f345458c2e1512699cd391a65135e30f861712b2119c05a84d68a8b151466d4d398c2e1f8c04087ed06061f5417e8d390fa634f43e88d3b0c3e185c438895908ce135e4b687a10f3618144af869312d60a7c21484d70c3934f62b389a702d61e843cd895f0eae254414f8603084a138269cc61701020c0c3ea82fd1a721f4429c8d3b8f9a2c3c0a58b7506e21de229cc7ed0c3e185c4ac879b12d618742808539055e1dba69cc7ed0c3e185c2b38b21124614e428b82af0f9d315662a829687e7)) (q (ReplayFast.packedGroup 6 0x1d4a65ccc2d17ed308658f832b18420ca248fc91f0c6d320e309884e98633094446453f8a7e1dea612c43b0fad29561b98a5497f7147406a815f17f5277e4d28625051203545f18c07124615843948445057e277c15d4c07814a32e24f6ccc313d92fee2b182970bfe248a50bc133142d074e16f85bd03a50f9e3c7895f05122bfc1c0c785127a1e0c312828901aa2694360863107b21ca426884430ef50156604805509621c9a012c02507ce0e025f0c0d5051218a43bd4b0f85122c0e06a8b02805300a43f44a45844200544f282bb0c8e150c0a1809d15f9266625e84910c922a24522497797c62b7c538897917c225da2dfc375180d16e62df85b90c062662586c259036529062d78c3692b307a44c587a4922f158c31b47bb8e361cc23aac2c7046a19522f1c8df10050e5e20a85f0840b0c0c54640299312182c01440ff82961f42014c9891a4a185c3ef87d90f5a1fb430f8d1d0fa600a422a847b0c661f343d0879b177a25ac3e7861d033a2fea014cd1d0fa634944c4875509fa29040ce80290f9a1eec21584f709ea2564307839706da0e543f3850f0fd616a42d889f5122e30c464189810fa211442f1810101fe08140e247bb93121d543dd89598fba145451647bb931234943aa8a4109fa00a43e688b9161a165c05187ed1a3a1f4c30f86170c1e1f9c28787eb0b62104448b8c83092219143d587a712be24f44ac829e8053262469287551482067427e87ed1a3a1f4c3ef87d90f5a038c5ed87e70a2a143c01487dd0fd630944fa8b0f087e1e843cd895f0eae1eec5f8815302d61f441398bef038a030c1cbc39708552fc614f82970146180c5f847bb89aa15542b287bb0e4d2c3e4c48d250fda34743e987551482067427e8bdb0fce00a428a87dd0a1e1fac61289f50822185c3ef87d90f5a27ac4d384d50fa22b54139895f17de0dec18187d514de0f0a3aac7ed1a3a1f4c30f89890c2e1f7c3ec87ad0c3a248c3c7878512be24f41e083d9161e1f345de8adf145a24f456a86c102de05743aa8c76961f1f6427389890fda2a3418187d505fa1e1449e860f0fce269c3e88b0f029634de5dc83ba951b187c30b87830f1e1e144b7892b127a29a4323832913d617245464d338dea1e544ac82969a4b22945018d1d0fa6185c4c487cf0c1e1f9c28b861d0c1602a43f64d1d8c262622628c6130fa530c60b589890856182c1ae8c5d0fd900a64c485150fba143c3f58bfb09fa038c149836d085600a40614bfb89fa2624236847713ea2f6c3f3850f184a1faa5edc60f131106ae4c480d50fbe1f6401887cf03562ef43c78a410c3906ae4c481ab14831f3c28b8a2d8c1e1f9a4c4c06b0fc506ae3e781ab05260c9415a80d50fbe063430e87830f1e25bc495895f048a28bc4c449e38c12182c040498980620ca42cf81a913c506ae3e7803103561fa45ed89890fa906ae19280d509421f3c0c684e7145a1e3c495895f14822fec17e8329035206ac14b4a2d8c3a229428b8a2c94830a4c19282b5148126261498325056a1f3c0c682ab0fb21f7c0188c0f0f1e2ef43e6892b05fa0c7457c80750fa201dc0a58779001a303c3c7895f1256063c0188329131206a467e868697b7303c3ef87d9023a30c20d5c18d0fae0a2c2ff86170fbe00c43f48c5103561ea4323822503261b545ed807083571f5c30b896b0c3a06ac1944c518c2e1c34388896f12d6191c30e859718a11666085818886270c4c62d44c78b32131a679cadf06520cac08c8be099330a244a84c7385be253c0ec8c729903143c64049c38a02270a62ec567134e1e843cd895f0eae33cc14b43db85e203e2054c785127a1e3c4af87830fca1f7c3ec87ad14ce34743e887d5015217fc4ed8c3b08c606fc3e6800d02961de2054c7ad0fb21e1449e87830f1e257c68e87d514ce1f4436084cd0fbe0a5c14c816502de2b240ae83db0c46187c3f780a912521e0462e40a9814602a405387e30f9a0b7c0a587790082017c5ff8c99000d0f6e61d863107b61a0a68ec0d50512189421889f1128a2974318816f02ba1aac1edc4d107b5332e2ad8cca84430c2415c82210c8d335606a8cd18a1e1872665c0d50a1e16e44914ca193720a7a61cc0d50c392c76289875712d62c7430e4c1f8f361e1460e861c96570ef41e3859295eb093c57a41ff859e07fc1644ae18a623472543c5170c2e18743c2893d0f1e24ac30f8b7d15be30e44914a198ace2862539c5010e9d286e21d87e8932f267c4c98785130d1dc6312861d0f061e3c59587848dff0ab4155442182ca06d21edc0a10ef50f3e66a816917ed0be624d8a9517560f6c56e8ca083db10dc47482f90842198c21b883f11ce158c1928c130942227c465849b0dfe216c06a87710f1e1e143c581ed125624f4354887506623024318863714e6048431185970e520f3c2ea47718c3a2e5c2838a0311c91bfe24d883f11ce158c1928c13055e306c3b886310c4a21d418f8a7314761d0c2dd86ff078e332a3b8c7a10f3624ac4b5832905fa28ec57888e483db1e1449e8c090f1e257c31281ed134a298c31884450ad61ca217cc43711d220fc17c885b0ee210824c1c57f0be51dc606a8c1f10ea18943b888e70ac6248c283893b8a3633ea3b8cc1f10ea126c5d5893b10e2200c4cb83230ee2260a4cbc49b17562b844cb8af2927734cc4a342f9886e) (ReplayFast.packedGroup 6 0x10f442288c304d6104429a82f900ee0e6c493895f0e220dec68d8330873704840558c07053e30b463b8b1f14910be609c8075063a07641678a0f0eda12da0e9c39911ca351c3f4818b0222286c47781cb11fe019415a82f9087a230c13584110a6a2e7c662411182221d0c47b41118736211408881d310f504461cd81cb11fe351c0c5889100ca0ad40d3839911ca1fa450d88ef0222240c33183f70a7d0e6e0e588ff1a8e21840c5889100ca0ad41cc88e50fd2286c47788d511561f14116816b0ace240c2dc866307ee145446141d3856e0e644728a1b11de11ec0f4839a8397351c430839911ca1fa450d88ef11aa22ac0e5878f0f0a257c49e81d30156202423d874311ee332c5338381108a21ec1cdcb5b1aaa0b7c50b41d39a8e0e6447281cb0f0a24f4430878f12be0a642ff8d4a8397170c6a3839911ca218406a8d630c39062e1cc88e500ca072c47f818b03a50d0631289c88397286c47787530dde04d440480650682253419e839b12060e6447282b11052182c480861f1302249c48c879b0f0a18c40e5854f09fa263c54849819a8e21843f480ab14c60a7c43d815f13a221123a9c39911ca01943f48a1b11de351c430845508f211ec480880901560ac463d88290f0a072c307851711ed1bbe3f48a1b11de19bc4c0853f887a230a1cdc319143623bc33789cc873310dc3f441d3856220a2032c7e9197a183c6a38a1b11de0194305890103a620a20c5c18b1261072e6a38c3910c1062e6a3886111aa22ac3e28b490f1e1e144af893d17f62f8c422853f10f6062c44881cb10122b7c538837393461c9a0e5ca1b11de04d423d8d448317351c4308b490f1e257c5fd884512561fa412b8b71022e34e419840659a8e21843f480d511aa22ac3e28373120201942e1874311ee243c66a8ccb0ab61e3c3c2816f02ba248c4af8993127a17ec3118621180e136c31b83d3125101963f48d3d11fe0dcc4808d61143623bc032861f0731019647f839b10f6062c44883731202351c4308a1b11de069c3f480d511aa22ac3e281cb0a9e15942b38555108a09cc3a988090242266437a892712de1c443cd832b066218cc56f843d0436115438b88c30dde097c56e806507e6240a4ccc0ab0aaa159406a8c0705320a7c145816f09aa24a430e845d122b31ec3c2475382960b7c3d2875283970e6c43d818b11220dcc4808d4710c235843f480d50c62248c3d0879b09fa14544af86950eae230c48a815302d6211413981cb006a01144cc8d2f101126660558121019d24566a388610fd2286c477829f17e202ac23d880887370dcc4808d4710c20a24312839b0e8632cc47b4743997e1fa21cdc373120218946a388610512358450d88ef0fd203541cd88ff194e028c05588090a7e18745538a55121d14fe6a388610fd20a243128ca70156202405780a30836286c47780d511aa22ac3e287830f1e1e14380895f127a27c431886330d6a2f8c2b088f70e5229542218aa70d4a051c4ef439b834e062c44883731202358450d88ef02220e66481866305f104463128d4710c20a243f480d511aa22ac3e28205197e0444181861d11ee2d0c5b283290dc234cc09386ed0e0225bc11043738c1635820c5c53f143623bc0c5826f06e621ec169834d068a04dc4e343739a8e21843f48a1b11de14fc0c5826f06e6202406a874314c50dce09a8ad8831735846a388610fd2286c4778845122a028c0558809026a11ec29f8d610fd2286c4778d47087a10ac25f88c306e60dd41cc839b1512062a48acd4710c203546b282990e871bd448c896f0f0a187427e87e9087a230c29f8a1b11de279c43d8a89122a253418b81990e8630643a94915943623bc6a3886101aa0d2c48a8a991206104c314899893cf14fc6b08a1b11de183c1888c47121e25344f34d658a7e35846a388610bfe0a2443d83111ace0d2c1a3827d05ae23fc6b289009acf351c430828910f6286c4778c47129935966a3886101aa170c2b189231ac7183c4874ca79a8e218414c89270f36352a29fcd61143623bc337866d1202199c481853f194d358665e87e89abf0c643308656948b18a4522495192a205ac2af82c49abb0c4416344cb82fa33aa1dbc0d50512269431289f108c2115c5f1877b076e051c2654d4585be35126adca890685356661687269aaf0d341a38275138d350e1888d429aab02f46974bc581aa1e0c699861c973f105403985350be22e7c5e24d53929e31cc0ec80f1041d354614482be8833035420c4d4f8dda338c3434a938ac62a4a6a6c01f013532ee18a8cba9a971ad46534a3588ce28d2151c0c105453526544834c9a8f1fa43098cbc92b70aec4ad86309a8b052c3a98cdd80be33726a1c2b10e8524360ca81508a7f23fc4868a08883f1e3c4af894505121e1449e863307b21e0c06a89ed083e14fa67cc603053112ae30e878b0d521e1449e856317c6248c31b85d90c4612ac67c4d418ae215fc00341898dba24ac19481af036a042c11181889a7f24f44c9816114311b6e28b8161184e1c3c4c9893d1431074e47b851711aa22ac3e288610db603542dc861d0ace1e3c3c2884512be24f4681829715aa0a7c43d89db1012028c22a81d29a7304ac4778c07101210dc47288d511561f1469c816717ee30b469eccbf11ed34ee22186a49a7311ec17f887b05be052c1e48a17017a))) (q (q (ReplayFast.packedGroup 6 0x9bc2a787a5129e1dfc0b98ba493cf21b44208755111a0bac13780a3128a249c3cd89250a9e1e9452a8b7501f6279c1094b7590821d5444682eb04de2b5e158834294ab153c144886d0c4a210417582fd057207343e2820e81fb21b417e884105d603f43e2c05b153103f61448625020e03f422a8ad68eab1f143f24105820a26f2313c31f0ea90e0606a84330a2a18743c783810c4d1f1642089ff0f8a10dc470832510822dd4478827314aa0b7c5d68b63173d295621b88e10f8a184c42e80d514aa23b4071886d119e228c43b8bb10c3a22945dac50111852ec63c783e70c4d2eb6420814b0efd2e7e420805f017a1e9410485491a0e32bc66e8bff17692dd652a88ed10da10dc47088cf11461f04452838b15ba277e287855b086e035466a8ccb12461e3c3c2816f02ba17ec4af8993127a136c60389df07a61a6254ac1df0af208423e2c43711c221b44028a9510ba1f143e088a3119e1d44414c0ab01aa140430e8b030f1e17fc4af899912451f165ba87c5087a20a25bac52d11492dce30f86190a0221aa54ac43715292d7630f8922929b065c4a64b5b83422d2a591c51514da22fa3ddc3cd06d21eec2034afb833a1d6256ec61310b91e66287861d12461e142fd8993127a136c26e863714e21e6400c84671a092ace28785631a7e2c7460f4aa783420542420c84110ba29ee53d8a9494b3001452c861301892a8e11a865a952b184c4704a919a463572357c50109821aba539ca1514e929062b3816b0a0216e2420c84114f62384520860f10da20940af88ed1506159c2dc4a4190da29cc4788a4114de23b2539c8a514f6238453986fb125a1f943a8886d119e228c3e0856702d62abc5368387111a244411688f494e71f9443688cf11461f0453988f10c1e23b42b3816b19320a7c43b80ab100a29fc446822d0ade23d41c3891094e729cc4364a6d833a0ac45368a991201169611385a494e729043a84a6f8fca295621b8a498c1e2382520c16b199528ee06a8984947316bc32a4a1d88ce18da50dc5af0ca51ede0ce87b685471dfc61e82a284530ac41144a178a5619ac13e85730b5217aa507c90119be0aaa501c0ab0fc926e606a850113722f224ffc17d13cf05cc3bf49cd8982035430e87830f1e1d74495895f0e1630cc17f8219065122b62d78b2e90db30d467f47518c1e23b2385c30102320caa2c8c7c11146233c5fa86c684530b5c18882c71a92301411489fc84cb09944c2444f868e08ac4fe40c18e16224c43e80c1089e182c005860f0b22163c1de873783b6052c545444f8a923572060c0c11aba224a060c60b01810df60b5856e8183224c2a4837d0622113c060437d86fa0f942c740c18856241c482861f0a92153c00e80c10fd6218c06a892309fa10f4462860f074e0f7c2c7470b8e1621f2227c3e9089e2362385c70b11251cae21d87ea8e171fac65d843b11e1116668588e6878b0de4647434f8ef209c621b88a104e2182c3be4271886e228413886130ebd09c621e873504e2035421b88a106b62734307874b0c3e0f0421687950f3612444b7896b0c8a18742cb84fd14e621ea138c3c5052610dc450872b0e160d3c1ac8455087a22b44e6842b0e6a183c3a580a301861d3c116873704e2249c3cd86c113fd0f1631180d5086e22841e286330f2a1e6c4b7896b0c3a10f44e684fd0c1e1cd43a58a7311090f1606a843711421cac385834f06b2115422e843d115a27343a8842b0c1e1cd43a580a30e9e08b439b827112321e1430e89e70a2e1cfa138c3bb07860f144a28bed10da1cfc1e485bd026609c4209845893ff1154450872b069e0d6421d89cd08561d2c06189eb01c633da4f3c0d50c3a10f428088c30e69277e3608c0714ce276c3198637052e14fc311815d18c127361ad8a95115927264fd834893571de421b860b1141263e2d9831b0cb1139e2738b9e9303139c687423589ce08d2032ca4100c9259e69280648eab139c3aa4965991601924a6cc6b00c924c65ba80649223331c032490f94760192481ccef00c9053e273814e8a4f149c03249019472019247fcbad00c923de5b9806491df2acc03248e5993a019246acca300c90c9e19380649187280c03248ab97ca0192448ca6f00c922164b380648f6f1edc032487b93fe0192430cafb00c921164d580648a47148c032482996ba01920cdc19b00c920262738a908fd32a8c03247c592ca01923acca1d00c9067e0cf80648347068c0324197832e01920d0c1a100c90e1e1c380648b6316c403244f189e201922dbc5b700c916d62da80648b5316a4032419d833a0192295c52b00c914b629680648a6f139c29b45258a4a0192294c52900c916ee27385ba89f713ec03244f989f2019227ac4f500c913de27b80648ea7139c48745af8b5e01922e0c4e70b810e2627383888e87244403246ef8ae217a220cc147083114fe0578bb080d710dc035445b8a0e144220fc7590d690fde5a4891b17f50e6e5a4878f0736257c0b1829687371e1449e878f12be18944f8863102aa107a1ccc45b0b4d0dce2ad892285f305ac62e41d38eda22120e5cadf17c629c448c837283171e3c3c2895f13262542088c267184501961cc88e51262351c032818b056a069c44888610fd2286c47780d511aa22ac3e281cb11fe044440480ab02421d0c47b81d30cc6240c591822d10f6) (ReplayFast.packedGroup 6 0x263a33cc531154119c623c8c86815319ac05444a1894219c233ac4a10ce9122625084888cef128433b44bd894219e224fc4a1093d024e25e8092896f12dc04944bb8976024a25cc4b9012512d625a8092897f12fc0494137826e024a24bc497012511c6238809288df11bc049446d88da024a259c4b30125105e20b80928827104c04944118822024a256c4ad0125126624c80928937126c049440d881a024a23bc477012511fe23f809288fb11f404944098812024a331c663012511ee23d8092826704cc04944818902024a337c66f012511e623c80928cd319a4049465f8cbe024a333c667012504d609a80928cdb19b4049486d93f617c242ec5a9140902a632e8669015121060ce84f6904b09f41a4481f94ca174227bc38709ed201630788d10ab6182c46d4755887a1f7a1f8c3f109821d5446843f181aa1d54468850107e21f963ae87830c391f0646584370fbd1d563ef860f086e232a1f8c3f107ea13aa2c8c60f10f1144e60988e6878b052c16f82730f4a09c21cdc4cb121102a6049843b01521fb43058c1081530354618839b0fde259c608860f0fce02a44c3439b8876024a0e5c60f171104f66ac8ba08127024c4128a6f11da33fc309885d02ca0354541859110da0e6c0e588f11082233c45187c10c3a1e3c0f9895f100a27c443b88ab05be2eb4683805f19ba2ffc2898caf15760f144ca809702791d4630e85b90f1e1e142b2895f132630bc14b829f002e0a2c146869883e71e1449e878f12be07ca2c8c09314de2a0c05188ed104a164442e80d502ca32822c8c59110ee0e6c67f8841103e05dc0ed8aa68b2333fc56e80a314de024c1448a831605144e0e588f1108215d42c38cae8a0b0f4c31b439b94de23b467f85050c2623b44368093104a303c3c2893d0f1e257c67f8841119e228c3e0885d13e22b5443b8805029631bc1cd450599fe024c412816515b90fee48c83fa8737024c412886d19fe2b7430c85050c3a1e1449e878f12be05944e1835d08562d3c14b41f382ca2b520e5ccff15ba16444468093104a21b446788a30f821d4443b84cb11da07cc40281cb0735132e2ad851302ca16e20f9c841175a017c0c381f309951d464368cff012620943128289119a1d422c8c093104a29ec42e839b10da1d5443b80930b862e9c45f83310f82228c4678825113a29ec42e88b506020bfc0718919128a27c400a81550b222e743f248bf8126209453d885d0e2225ac5a448b5851218944b048a58606258c5468ada913b21b43aa88770c4a33fc0498825100a1f9408b870f127a1ad43a841cb927a072a3aaccff012620943aa871112d62d2456e47558126170c5d388250eaa21b404985c3174e33fc412884111ea2b6c3f28785127a045c40282df175a0cc41e0811508aa33723aac755100a045c3f24755863e33fc4208ad10792052c16f8d0700b631bc5218106899733fc42082df175a337402f8a951a0d10565768c53016e33f21cdc785169107ce169894f1342319a09dc289073503f61568344812721b409d88770c4a024c47888a501fa23b42ad845b118503f643680fd100a04ec43b86250c22217414484ca812721044ff809311da07cc3aa888d0cca04ec43b80fd100a210413788b5113a0acc42e87e501aa298c21e86f5117e1d7429a8047082a23fc2f881c50a0213045b0489d916a01cc499889c83cf022c0f348b583e61d54446877f961601d2151c26f05ca24e2088c95f14c5024e0f98755111a199409d884104de05fc2c0853115c204442f585ab00ea0234049820d144207120f9c0fd100a21b409d88770c4a07cc42e82a3051223b4265c96d14910a8e67f861310ba0a8c47a813b10ee03f44028755111a21b446788a30f82132c2808b2289970a2430b862512462c0c39185650aaa02cc053878f0f0a257c49e89f115be22d2151c8f501fa201409d887711e207cc42e82a30f42257c5018944854721b407e8805027621dc312828912da23845b5875083e703f44208755111a0b9415981f305ca05ec52c413b90821d54446826f05a604ec448817303b631d410588f50c3621b430f854f10822d7422d8501131a23c209dc755111a2104169813b10ba0acc0f9c2a319fd04ee07e84cb03e604ea2ddcc1b00e907ce3aa888d10820b4c158826f06220d144808acf01fa2014039808f01161f94055877f11ea19944c885bb03e51dfe43680d510821d54446826f0c5a190433889bf11da14043918b5d0f1e153c4af8be90425132e3aa888d10820b4c1378ad70eaa0c4444640fd90821d5444680e301fa21dc0a584cb0efe279c42e477f90822e543b144cb9082052c175894f18e603c4265877e93cf21b4420814b111a0bac13781fb11c21dfc0be805f19ba08240ef8d06932b21041758d5318e6161c2ba8b7881fb21043aa888d05d626543f288410eaa223407e885d0ec602fc64d40fd8fca1d54446828913ce1c144938aff128a238405180fd16ea1d424f3c755111a279c52a80fd867603f252ac28910da035431287e510821d5444682eb11461f0452a89250f2a1e843cd895f12d62bfc603894513e2238405781530c1e23b40ae86891246229466a8501099e23c4430877b16c632bc21f869c96eb21b406a87e501c61d5444688cf11460ac448085011762187252ac8410eaa2234175826f15ae21043aa888d05d6)) (q (ReplayFast.packedGroup 6 0x4261ec87ab0e0e12a423587290e82150435b82bd0572042414845cd8c3e185c44587bf0f2a1e843cd896f125625ac323832b065218742028083043a2bbc2e686ec96af18344744b538ace15ba59bc9fb06892bfe2cb8a99082e17ba52ec3150ec927f62c3857515e5266e4908a5c91eb14d447a47658936195a392c43b0fc5043e00a8155140615046a882b9021e0274340457f957609ac41f8b0110450f962b8857f15e50f1606a8c2d09a20a343bd80a1053107f62938822820b052c16f88df020a097c450818300be0f14392821304120f940ec81fd011e01d2392c99b18b627f21e2c2df15e61e44568899b0411097e0a58725020d043606a81e911ce1efc44f8325021a238c040825f16ba18742a787830f1e25bc495895f166e2bfc4cc83031046200c1e2887484bf0434471859709fa1454280887b1179043619285970c5a035447386410b0204341e0879b12d62d4c30e410d899a0c942cb861f01aa07a4473889f021a2d5c1ec853d131a15b422e87610eca200c3798b610c921eac3d4892b12d60cac194861d01060874577825e96c31efc1818305060e21d4655869096af1604192862d01aa19045ae8b5389fa2bbc41182730bda17ac33a84110c872e5c3f1410d864a187c06a87bf113e190c220898d128627ac5ae810d0f422bbc495832901060874376498d87b214f44c64b378c3e24ac4af83290656020c10e840514f524ee49d88e69623187c132c265162124ee5a988230c2e2cdc30e898512752d3e3ac88e2966f187c44f878312de2c4454642f585ea200a58fcaef1116185c0d38989163e238c30e878f0f0a1b7449e8b3705fa2d3c41f89a702c2092c47481af031a0aac30682b4969f222c59b830310ea2bbc58f88e311562d3c47486690b0a0b84591863e969f222c181887505fa185c577861d0f0a24f43c7895f12561efc44f8b5510060b7c6328af315fe11fc5a7885a95ff222c3df889f15fd2d563608a54969f0b640a58c65169d2cde445861715de187444f8b37151a23a25a7caf3081a161c03083db06b20fb2082c0dd020903de23f847101ed2cde445861715de18743c78b371677183442d4b378cd224ac3df889f13fe2be43388803161220fa591c46f08fa215a58fcb1f18ae227c30b8a8d0c392c7e3df889f0c2e18743c7892b12be2e744c78ce304212c2e2cb887a95df069c25286090c22216c474850d11161efc44f8aef0f1e2a34495895f13122bfe5ce8ce3131d2bbe3208aa70fc52bb655387ee95bb10442948387119a0fbc25f83a515362b8a466c66f11992a9e21d8437154e2b744758b9715b61c8c60788e709fa0e1c208886107de0dbc579849708592b763078aa7886e069c56a8c0f154d2b5647584a50e452a9e553848f08762b543918ae9039632b256ac8a9120e072e1c381cb08592a9e21b80d50c2e219c550c61311d51bbe2d486ee952b0da438d8726950f29a4194832b0882043412a897889570cc408585630f0a1e2c49e86a9183a174c255822712ed1f6e587885a8423184442d40f785b62bcc22a814b0f22316413880f70c22060c10884a50fb6153c56588ea8fb70bc43ed406980d22ff209ec069027907ce03481f2827701a409d438180d20e02541c0691761277e03489de905301a4414479980d21e624e6c06913992666034899894f701a46a74a6f80d230820c4c06903110ede03483b6895701a425549ed80d227b202ac06900a90f9e03483e68b3301a42cc497780d225da532c06919e529560348a868ee301a43b8422d80d208b2524c069198124a603489288a7301a429c4a4380d23402514c06919e128860348be6940b01a4690416780d2059a2cfc0690b3d1ace03486b28ddb01a43764a0380d234224ffc0691779279e0348a28861b01a4186411d80d20472363c0690d8d0976034825c93ab01a461d49bf80d22f424cac06915a926460348bf48d7f01a435f495580d225524c7c069163d25e60348978931b01a45d0472980d21ca2342c0690d091c5e03487168e5b01a4396468b80d21a2a351c0690d451a7e034869e80e301a4038469180d21a42393c0690e4d1a1e03486868f0301a43c0496d80d22752058c8710f9a02c44014967972e2a924b1c40d097d149e0ce852691ff19b447f4961822a12fa46bc87113ee246c4018aff0f9922ee035887510462d5447348579112207e0048007069d201607180c28fbf104c1cf47c195de1e364d0834c8e8b126c50d417782ee0bc43c68b568e3f01a43a387450e3e1c5c1c284c68eab104c09b8092845f0ab4172822e89f3126c25a43f588220fc629483ef870e0e721d8c49b085901a603487c0875f14a443d40698fbe10ec4b0861310ae1d541f880691176235c0e5c52903950ea60238074836f17c40db84f88397104424b838710c216fc1ce406f881a11dc25a406d882e2702034c3b1075e0ea4037806d00d220141f7850f03950fbe1fa83ef103e30e24b0c9610c26215a4b0c75507e222ec4adc387085924e625c8097096924ce24d8baa91ff11f431f48f5882217ca478cb83026e27ec476ca990689238624d865291b714a4468c411119f12fc466c13700ea27ec465c5b10be11e662ad87988723086c1c848bf864a2e8a45ac62512b521ae30f886a844318a411048a3864a2cea018c03119a522761588d48911b102c59b48778cca) (q (ReplayFast.packedGroup 6 0x5ec157827315c21f8c2f985ef11c628dc2cb84c105fa13b40dc818d1a290616312863307b2115456f870b0f7e227c5988b7d0d4625e43a4853d092a191427c88ea8213008c02688750c4a186445e850b0c3a1e1449e863307b20bc44018adf0f1e24ac385878312de266c07d88e70f7e227c20b810910462cc45be86a312f21d2429e84950c8a32244754109882e013443a82af0fc62c9c2dd88ea81f70bc4401804d10ea008c3df889f0ac2018e30c89850f1e1e14495893d0e1625dc17f8a6480bb0c6402e4023809a21d430688e90c4a008c445806311ce1afc22d82630b1e208a031c0631046013443a860d11d218940118631021207a40a680fb11d5053644583030b9903ee13980fb0a22142c45e80fd966a23d207dc5af11ed018e02688750c1a23a431280230c621e6c4b582870d6e23ac2d78450804707fc47382e5170609e4084814d03fe239c011827705ca1834474804d10ea189431887950f361c043ab80fd05fa03ec0c18185094a0734045806281f7084c105808b0359008e13b82e502f60acc3b182131072008c04580fb00c507fe4d082ad05ca0d141a682fd02121afc30688e905ca013443a86250c621e543cd87010eae073404589c1035a127c0ff41cd8426083c0a98185039a238c16282b8829b1834474804d10ea189408483bf07d61afc3b783ff07c2293c11f87c111160b94156814d041e08cc1a247c190ea189412b87c08edf1dbc40183eb0d7e183447480db11d62cd423f84f88edf0424026876f11160b9415689a1077e0d1418b8b2d15311dbe02688750c1a23a431283eb0c621e84495876f0f83208c22d82628edf045c3f1426382f60abc0ce82630a5a190a35fc50f17190fae08488e70f820fac27e86be87d7013443a860d11d2189447381090ede17cc1f585ee8f83102c206843911790fae288860d11d2184429585af11c6208c1f588ea8edf2aec47346bf971a133428a84a5117a09cc51e410992fe1844084458f8c4a18c43d0892b113e229412b8b7111d625cc1efc2fd164904261ef88e30212239c24fc8eb0a1e036a1efc49f07d20f7c28fcb3509f1127e084862d045e2bcc2a384518ca62cd424d422f877a0f1c2c7410993fa10fc471804d10ea189408488eb045e222c228880305e2127c4118b3311be147c4a64451809a21d44fe843f021223ac31286310f4224ac228449f850e22b2228c9fd0fc60a8e21d8a3709323212084c8e3009a21d408480e313d61e8449583eb1046079c4458b270101079e139817b05ca2e0c1518a5915320c5c0f343eb8c2e145c5ae4109809a21d40f4880304f2222c181810884f30bc415687c081f30e1c54f404d809a03e444541ff8ede238a07cc31105b20ab402ec9a1068901364bf804d00ba23ac3df889f0c22238c04080f903fe1c8c3c78785125624f413c8803146e03a417e890f104509e63918785127a187c08284550c5e153c5e3827883ff013402e88eb0c2203e4455808111c60b64252851502f609cc45e81ff100604145b18af3087611c20ffc61f024210ec47a854f12860bf448740f991c6239c28780f8809b0174475804d11ce141c4bf861101f3116406d404d92fe017447582d90f7e227c30f861111c6020428087230f1e1e1449586c5127a013441180e91006052c08284550c5e153c07c88a081d32d5451b404d85b205ec1398451100604841f58a3704260bf402681ff01a22ccc05180e888a3187c16c810508aa18bc2a787a5029622821f5c54f0b0a27ac47440f7926e187202eca77166a126c47580f712fe124402e8b35093e0b0c3d4896b0d6e208c0bd845105b231643f18b97092e2bcc5608409097e0fac68946b78c2e2bbc30e449f85b20bf4164445192fe03dc445811500ba12444e982fd06561c344b782c3063e23aa161c61714d103de02e82d9142103d609b807480bb017407a80f70622222a07bc45112fe1844471849105b223ac24f80f50c3e185c17e82c30c9203dc3d4817b158225ac1058cd113fa239a07ac451093e25fc07a861109220b6435b80750d7e222c47582d9166603de471861701021efc44f8823094a18743c1878512de24f45348b55100603dc08246bf934204dc1a446b785b2316a07ac0f5020a037a02ecc370ca201722a0c55b17221e6c31785f50bf6334448e8bca80bb0b64506805d0306228202ec2d90592114416381df15e6076403a805d141a037c450810511be15041f18abc8a830b6408283e91142060c10942bd887e0c9447382bd06061124084880311d211d414842bd887e239c47588ad057a2cd424c88e711c62cd441f8541087a303c45e8823082209cc570454191c60a2444f87830f1e1e14380892b12be24f45a18a63180e315c3128633124a0f6464286be857b239c21d87bf113e12a4237847111d220a4401429191d218240408291057a12a65cb843b09471044202c49709690a464748609010218fc4bf885b080a200c224829110ea0b8441f44058c12020447182e305ee21d441f843d02d610ec45e83a108222582148c85b0522208c30488e3010205ac09080ab087626d45cb823f11e90af62c18ce685230c9457786170f7e227c42d89ff19b5042630f86171116227c2e689eb0c660f64084870d12de29a4323853d09461ca2084c3d90c3e185c3df889f06560ca404181090c8e101429e821d12f1) (ReplayFast.packedGroup 6 0x8ae08a8125082223d404984bf089a0f920ffc04b10b6079e438894480c7018c0f38c5711c5079e47388750096216c03188e90a0e1efc44f81ff139a079c59a867083ff012c42d80d504b61c5409387e283cf012c42d887501aa239c4c2878f12be27c40b5883f02ba13043c1806311d20a242838b03002a1e2c3548785132624ac38087bf113e273440182f7189e18fc2a7858d09b62bcc21f81e70c5607fc60387e283ff1aac4948b4313220f3412485d883cf0a2406a8baf0d4a0284340867f1aa20aec10f869e80c7012c42d88750512239c2838b0301aa26143c7895f13e200543c2893d12561e0c38087bf113e18941a089a5124a1ad45d783d90ee20bfc031825704b625b434884430d9a2c6a031c8750f7e239c283804b10b60a2406a889f130a1e1449e8925134a0f643b882ff00c61e3c49587830e0218945d78be31606257c4f880150e2a1f8c59a81270e522644221878683bb18743c7892b09560ca20e9c49107fe12d20e6c13300e9042624d84b8811b191c2cb852680971844011c023107e238c025808d12fe18b40e6888b036e23ac3f181ed1046092c59a8109172d06de47186170102269c30f886b0f2a13f4252851512de22f421d8411070e0fbc1d281b715c6165c54d8645092212d20e6c97f011a238c0258023107e1f8c0e688eb0c2e21ac28a88bd08762b720e6c08d009627ec2d78b3509362cbc5d5865915e62a642078ac5026e12ea0dcc5a9035b067427a41098822126c04984b51756045422a810911d20656237847d15e504262b38ae4811b0234011883f11c605845a98b5680a3126c3aa8050811b012c411808d0212065444582b315d6306c03a8b35026d065604688230fc6008c30681ec8213208c135804a81f709fc273408d91d6238c2808619004620fc30e8785127a269c4bf405d8a6a09f44fc405190ee01d2027c16d06c6137a025c04b10ea008c027805106220ab46028347012a2a24142822b05550146025887511ce238c2878023107e157c445851300a2208c58e87750ba6165c61b88eb010210ec084405191ce008c027804b10ea238c287883f00a223ac3918785127a269c5ab4051863e189c487404f809621d447388e3004620fc16e82db05a223a444585131566208c02782fd063e24ec475404f91ce243c55888eb186e195c11a81d28097239c471850f004620fc2af804b00ba093c027888b011a2c7447587110eea2be41ef85d2809f093c0b0850f0abe0b9c174880311d218941a086e909e61e6c02780510eae138c1c78b350f75025e544834a80bb1c9402588e711c6008c41f80fb00ba0ba44748341012e1e6a0bdc49b0cb1017602588e711c6008c41f888b0a26023402e40fb8096239c4718023107e0bf407d888b0a2624fc02ec8eb0fc6208c011883f00ba0bd40f640fb91ce143c011883f0abe0ba4474831901b623aa025c8e3166a012c0bd88e701f6208c0c2ca99026e22720bdc8e311ce2cd40258023107e03ec084831911d5004628780110c3903ee011883f01f6208c0b0897f06822e443cd41098a1e1c8c008cb1d0f1e1e143ba86dd1326004207dc2b3009b2a241a240118abe058412781b509c61764530801107261eea025c8e311ce008c41f888b0a26013419482fd012e1e6c02540978a1e25ac58e861d10461864487404d804620fc026870e811b0c0c49f405d8a1e048419887110e2625ac3548723179e23ac2cb88e0809b24f4025c34112fd008e4bf8023009a21d402582e504f20ab440186110f1a116402e827703ce23ac1a284a50c2e2a644cd813680971844445810905e2012c31680230a9e013443a8459018a03ec2d78a39157624c44d78323011a2aa420b8097162a083c1e381dd0912237c08341098096008c2a7804d10ea200c084861108b205ec062882282f714a40d384a501f623942d784110bd6266c11f83f88213008c45e81090c2211620bbc3e309190426025804d10ea008c2a78611018a03ec2d78653087212644d78417081a2bcc54288ee81f7227c475820515a903160bd82af033a14ac13981c28097008c2a78177104605ec07d861108b209cc1098b330f46042406282af02f6237c02d8195009505de08488bd0a16186402688750c4a008c2a7861d03721e3c3c2892b127a18cc22a83d9030a05dc40141858046013443a8625021222f428586190c3a1e1449e863307b21e3c4958b310f0625bc0dc87bf113e266c3858b7d15be061420686a312f21d2429d853d15e6125432287e3054623aa084c619009a21d431280230f7e227c08488230a1a18743c78785125624f4598863307b20734401870b16fa2b7c0d641cd809a21d430c81091046143401186250c3a1e1449e863307b206e422a878f1256153c0bbc61111c615540bb83db114105de43a8b310f7e227c3f1828316862e7408a8979066210fc11f8176837321d4312850d0c3218743c2893d0c6611543c7892b11ce26c451841ad92f21b045c64109804605ec30881e108b103ee07d88e7021206b43928410835b042407d88e705e2200c30c804d10ea1894011854f0f7e227c0d688230a1a18743c78785125624f43858b3116fa2b7c319868b07b21cb436088e30a5e345a0d6c273144d042607d88e705e2200c30c80230a9e013443a88bd0a1618744cd87830f1e1e143ae896f125624f408481851046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47432482210b3d03963c7895f12561e0c3808b6505ea03944a242f58c520c0c5ac41f1851224ba020c04101232414569860b11cd010656988e7115e1f1c04881f110560efc47c82f50f1e1e144af893d06d2299c2ff8625108e0a5c14c887d02a6028c020880b08c6096431b42f5877e035417a861c86d31f1c4578091077e23e421c8ad313aa18cc318871b08c20da41c984d517ee1faa1c9c0d50c3a1e0c3c283c50a310da607e836883e3069c1df809101aa0a4c45787c711f2080c56183a30c3a16e41ea878f0f0a15544af893d052e03f40df8068828b0e241d8409195a60edc1c98ad311ce0514405847b0fd6035445788f90ea6290430e88470f1e1e14541895f127a21f40a581f10a9e0f84048882a87c3035430e878f12be1e144c98ad311ce059469a8b47053d0f7e051842a87270a4c1c9882b07be0efc47c8ae9158616e21efc39310562b4c47383df10fa183c0a287eb01aa22bc47c8ae9150618721efc32505260e4c15a8ad311ce0514405847b07be0f844238a81026601d40d18c4487c32b4c4738145101611ec3f58a7d087a2da446243df828a202c56988e7017a002c0a588470c1e29f21c9cad311ce0514405847b0fd6035445783df0f1e1e144af893d076e23e45418a6710fa211c44881f10a9e024616f809083e318c42ff83c9053204cc0518a80828b1fac56988e701aa22bc3e380ab02420e4c1ef878f0f0a24ac4af8695127a0cc4603829f053205142ff8631133207c41e643df8c3a183c17a43db8c1e23e21e6cd310cf50e4e0d38393077f2b4c1dbc60f11cd0e8e47c80d51056080c4d48d34868f035430e878f12be26540b7815d068d0e4e41580d5115e1f1c47c820303e61872046c78f0f0a257c02ac93d011a01521c7c25104821a1a1a3c259046901060a582df0016017c0208bff11b2077c560820885eb13f43a9820313ba065c1c3842d05ea13dc43d823900ea011c1d1837500150bd64738431086e126c040890685bb19bc41242d1882217a2162c9a1108d03fe3ea87cd01fe22e215ec7d705661f3a151c96b13ed0136158866d030a0132148c2b104fa0a443378344852319bc0c242858ace0a12143c2b1033a294a142c16b0b7109fe01d8b0c84f3104425f4249815219da119c62d046508d606a861d12461e142ff85fb0c42188c4c9893d1606136c31b8a1d014e0f4c4df86988467035448488b70f9609e4425823304b208d4475826315da187441784fd0a2a14044648249032e1d2a131c78f0f0a257c49e899484b315942aa855b01aa135430e8785127a2b7c09e828d014e2c0a119c90901aa22dc3e5823302ba098c464879904b2241a131c0d50a2a187449187850bfe17ec310862313262c0c26d80a7137d09660b2882f121207a412c82630fdd09e60b585670465098e21b88eb157223f4280843711d610ec0e542599096035445b87cb0c3a1e3c4af87ef086e02ac4758299157217fc47e8999124509260228375070e0e8a0cbc19709ed08d606a80b508ce31ec14f87850d1a134c30e423384660a7c05587ee846716e428a88c90ade332c48389270f36287431b88eb08c6072a115ca99155a01d210bc7ef03ff10dc55041eb8cde20e20dcc3ff0b8e2f620dbc53508220e9a087c52b037103f600c8017053d0236661854480fb1aa449684e30f76176201bc259006e06d2031c04b10ea216c06a87bf113e018c07e88e7011a23ac087882304ae147438a861d0f1e24ac4af8b31065227c4180816302aa01f4093899080fb012c42d810f1046035407e88e70a3a18743c7895f1a06238c4f8815502c6095c495832906020a245988785127a1b743c187db0e2a1efc44f81b7162601f462b86ab16f618945f180a10dae1a843bd41b791c6012c42d87bf113e1a1c62989a30142315c1db86c6821f1f8c07e88e70096216c0ce810f036e0bf421d876483cf096c38a41b78096216c3c7895f180e27c449587bf113e043431283290656315c1248167185a238a087ccd5169e2e5a086c2890f061e3c380892b12be0ae4194832b13e2251460382170286059c00a8682811b239c43a885b051203543df889f11760c0c314808d11c624fc2878cd50fb61e0c3c7870112de257c52289f0811b023428d8afb1179023606a87230f0625bc04640fd966a012c42d80fd11d6043414488ad0b5e012c42d8a3912620bf420b8b010afe20fc4fe85ee821b259441140fd81fa23a431285c30096216c19280d50f7e2c7c1818823021e191c2cb810d0a4e06dc41f410f8606189414487ab0f4e24ac383893d06522d944f28baf124a020c10b81eb0dd903f6025885b0c5a1d1447582910ce21124304808080c7018c2e1804b10b621d414487bf113e079c07e850d181e2c0c3c1878f0f0a1c04495895f127a2cc44f889531a0605544718c570c4a269449283d9021e0ed4222856d1aa21d8436f81d481fb079c031882303fe238c280864311c61f8c025885b10ea035430e878f12be326441f82730b860af44fe80fc83ff200c13586430fc62cd447a83e508e212a20f3c04b10b621d40ff870f1232079a0ffc0630096216c43a80d503fe249c48c879b0f0a1874607850b0a02208c45e88e3045608fc1198251107e160407e422b866209ac1154233904621d438585c30f7e227c11f822b06560bfc376860911d2269456f84690d65) (ReplayFast.packedGroup 6 0x5e407b8b5d0aaa2952359c43710b610f442a843b093610b44e586b30fea048435f46df8c1e217a35fc8550d661fd430c849b10ca2144307885f0a021e6407b886305fa198c32b46b38c32126c216838310ca11ec307885f0a02130430e87830f0a1d7449e84eb0b2e193c33e884d0c4a1ad44318a850cc6196233ec9cf0cb5193e0998413096d18e6432843d10aa10dc42d843b0c2e193c409867d0c1e217c09487f50c72011434fcb7310d61a360e5850f10c518e621e8855086e18e442d412990ca187c30b843d10aa10dc42d843b10a204843cc88630822072c29a85010a22187438a80f70a9e15542b287830f0a08fc183896f127a17b456f85970e2e04a4322467d90ca187c21b885b08761154236847b0fea18cc3d0892b146e0bf455b464f8c8221945538785127a193c33bc4550781193e3208aa70f0a24f43c7892b087a215421b885b10a21ed4307885f134e03a402287f50c73052c621842b06ea09c2315c2770089093e11f824f0692189e169804483a7187c3cd87750f5218bc2e8864508aa074a092c463024917a621b87d289c72a141554125824a2b92189c2d306250fc620884e3155e0d741f845cd85da0112151c8070b9a203431286b505461e6a2e6c8070b9a18343fa45cd8f9a27dc3c7895f19320114176843b00990efe5318c0a84f702ac5e4422b85620c4450882ab033208a41158d4300ea09ec1a180df1522022c1e1817d077d167e16982ed10fd013e21984390982186428a838b162e1e0c3c787850eba257c4c98033009e1c5407b8251087a167a2e3c5671249167e1c487d90fc610b424d86130fde1f4c4c7816b19f9013e28a804e8b1f182c3f144f7844e34320c8c223032102662d78098853b1e3c3c2895f13260a72115c2b104560c446ad44f389361d943aa89c089a719ac23c88d0893f2f1430f872316ba1e3c3c285550aca257c49e829707820f142688d3b0e4d1236668855b0a1e1e14491899317f1114625f864f096d113e331893287cb10dc04043df8cda18fa1e8c6210c461c9a12ec5d304ba17421dcc71f09290e4e290867c866f19bc59b404587720112118c44f068908ae6ae894f0462294a039c33700e608aa112c6b507a21e52022c04508a220c2022c83f09e6089424f8045062220cc17e83931022212c06a83df091a18721efc78f12be1e0c4b787010512035441b87b313e229144a243939096011418888330c520bf406a82fb04ca211c07d84f685f706742968392844b20fc11283df108e011419283e509a6262c2c7883b008a0ac43168293087219bc19b8c4705f5163e02283251316211c3e8854f0876151633788f489a720fc27983df0a8a183c3d988371022210c0f987f309a6127e24f883a89a7011441f884709a615fe337813508f609e224fc43d0fa1123628b849e87cb13cc1ef883f07ca13f42468833124a1e843cd895f12d627c40a98545108e0114192898b05621f440e1843b03320cda2a2c811154e1f4227bc04509a60a42246c49f008a145c28084f687cb13cc42580d516b90f7e279884b008a035441f85450f061e3c3c2878b12de257c4c9893d0d52123442483e51086143c2ad8925159620cc22a857f050e204452d8bcb1852180c1ae83df053515fe30f8045064a1ecc588859d1672044c3b585d30ba2086c12ec08704b915160228adb130a204428dc19d169914666038afc89f329c427c44f389a613ca27ccadf13462f8c39344f7850e2042279c0450cce0c643b244bb8cca21dc07a84ba89cf27ec2f744d388761f42022c7d1008a210c21b83e489132e744c840458fa2122402280d50a2e18743c7895f0f0a264c0b287b3086e12ae21e84a8891b182c41f43eb8cc61fa210ec4110bd90446113821d065101161f58843077220fc3e88111091220dc3d9843b087a20ec2468045092e1cbc21687f3070e182c4148848891b10f441d843b01aa20dc3d9847b08f21fcc4248799108e20a40e54045891a1f441dc883f087a0fac4218111091220dc3d98045108e277c1124045887a20ec21d883f102220dc3d981cb008a0d740f142258c1621220f1c4c10a0210f406a861d13861e0c3c7816f02ba1d744af8c070cfe1c743688385036f13ac11284ee808b20fc21d843d1076072c2608501082214d441a80d50f6606dc1ce8045070618743c1878f0f0a1d744af899309de12a4138818d02a6078a246c3b9107e1f4421e883b08760fac42188110912035441b87b3107a182c2df84770812212421589df0146123446188470f061e3c3c28501098214d43ae895f13262c0c1ce8c0709520a2c1c1816f0cfe13ac27786d1044b08940c844a9852e30bc5f9828b051a03f466c411182220ee441f41118fa2182c088449f8c1e210a088c811109210f441d8833091220dc3078843087612343c781111505123624480d5176a1872244c83107721146309883e832f14b40cb441f8cc61d921fcc66314710fae1dc83e58c1e20fa0d4c1a90ba50f8e332895c866f19bc07a834a81f72a6419b80fa87c30ac411543d586860d1425080f4877f18e410942fb86960d1409a82fa87470ba4026439385622a645448a6a840f09cc3378291040e17ca06bc49908de12ea069c0d701a625e21b4c31f058e0b243b68aa2844313fc260855b0c4a107c26d411d85120c0c31486170f061e3c380896f1256)) (q (ReplayFast.packedGroup 6 0x251437a843d153225bc4628b770c9d1c760848ad311ce241c53f887d05120f6e67683da82131fac084843711cd0426084871b91261c4e02086ad8ca2218a2ddca7f10f904262dd87eb087611ec33381088b7719444318041112604c406085ba8ca31fac31ec4370ba7184c47340c18562174a005c32505aa0adc060814b12b2002a2e9c89300820abc43145bd90c601044494527914601120ecc1d9008902e635680b88a47035428082630c39082610480448a3f08943e941eb83d60112281c4110a5e17ca27cc04b10b513ce1ae85bf09b616b455a44f1886e13c4305888a89e310dc30588eb09e62e5a271c93d09f10dc6203868b0e6508ae16b822a85ef010c176c60b1669093e129850f0e29010e114860d008508a632f866d0fde07c601487d680871f4c30487e703e21f5c01487ef0eca010c3f5850f01aa18743c7895f0f0a264c4a8804500521fbc3d687d905fa2a14191831f14521f543e68b0f05ee12040e6805b145507c60f883710fdd07c602187eb0c121f9c287860b03e21f3c5648adb0f1e1e2c4af86a904521f34438829e845318b409a82ef0902022431f8311049e153c2ec83ff097d07c602187eb0c121f9c30587e3009a32dc158822905da1f343ea804510e207c4480843305f61f72245c2fb12010e3649c823b00e9010e33482a10fde00a43eb80430c1a1f4c1c682d70faa21cc02286090fce05ac24587cf143e1bd437d892d192e104425f849d0982267c5f0841d0b1d127620885291199122e15087ef00521f5c021860d0fa621cc02286090fce05ac1c682d70faa326437d892d192e00a43eb827d0a8a153c5578a6c81f703ec17d438d8c161f8c1c6841115490e3633480430c7e160c636840513e9010e1c680430ae60a843f780290fae19a431e89fb0bde16b407a82a786920a9c1a6438d88221f7423c8bdc854319a41c6841105410e363058669071a147a1d7c9870f0a264c3c7895f0a0210e40b584a8838f067429681c6808711bc02142a185421f72154c49b09750a86154838b07120a84216438d88de11f422789f486e3126c6af42a994360a8621c849a808711f44fa402d8c32185c3f7802d0fd616bc02187e3075e2a920e4caa9008905ee331817a834b198c3a2404381aa3142016c0d50fa600b43ee861317b900b630c81a5000a00b430b87ef054207240d18387055201d432d8043082613c41d242a18c2e1fbc24d81c981aa060c3e941a58c3203543e986170fde06943e78387071a1de45ad8327034213ec3eb85250b2e095c3f382a10ba607243b942a18ab6347a0e4c61901aa1f4c3bc8387064e14943f3893d133a347a0c1c6131669016658e8b20805b186406a87d30c2e1fbc0d287cf16961f5c12b87590fce0e1c1c68779005a31fc0c1801f008a157c58e87751a561762016c619070e13ec30c86170fde0e1c46a85b7005a1944216402d81aa1f4c1558075085a010c24e89f500b20dc4150802c834b0e1c157819d032e14b427181c9038e06943bc438d8c320e343f5850f091625c21c6c6170fde18642d7838d070e1f7428a85210fce149c3e7438d8c2e1fbc30c852312221f9c28b87ce86c7145c3f342598ae6160c42b411d8f0625bc30f85a1060a2a32072c0e5023900a64f180288357045407b40298052262420d86170f5a09643e7850d0c3a1e0c3c787850eba257c4c986130c1e1f4c3f38165035612a469a838d0a0509663f68989145a1c6c3f5871d0ace01141398565005214044c4841b0c2e1eb43ec83630716184c3e9861d093e1e3c146828b12be096407e869884b31eb430b87d90052140424f82890faa159c0228725138609642de87cc86c71c6c3f5871d0ace011413980290a0213341b1871f0c9a1c4c392c567008a153c28086170f5a1f6424f89c30512054c12c87d504260b7c3e6471f8052140438e898906c6159c30b87ad0fb234743e9861d093e270c3c28289052a096463d80ff15550d8e3ee89890836185c3d687d909b20d8c68e87d30c3a127c3c78263051a0a2c4af8b508e3b00a428080da8e3700a428389e30fda2f6c50487e68e2734743e9470b8a0e185c06d8723162215842a987830f1e1e14182830712de24ac49e897716720f0422087288b03160402247078c32291a374c71717751b7e0a5847b19ba1d3a169c3e5094909de13b82d306911a36238868c8d7f158c42946b38012001c1ad4539927a14e234fc4370fcd05fe0bf80448d1b1a3423e88f28d1b0a3c24088008c73104433184b485e7217c28a8854844b10dc42d860b087a215421d8129109e089443382458cce13ca112c43710b61b7c432861f0c2e1904094884f086e216c21e885508761a3412284c1044a218c337841113f6036c2a785450bde204c2cb8aa70f061d744b784eb05e61912112c61f0449091621d843710b610f442a868d10ca187c30b81cb06e6218a094c8650d66219c30b843b086e216c21e88550252183c42f868d0c3a1e1449e878312de187c42882450c7201145ae854f0aaa15942ad88630c66104413985350e5217b42208b848d1b140434646398c2e1a7a122c43710b604a4307885f10ca1acc433861f0c2e21443da881302f22a9c4358b5d0f061e3c3c285550aca25bc495893d048a18cc5438303109a349c31c41298d66219c30b8865086e216c42887b50242183c42f81291026) (ReplayFast.packedGroup 6 0x20c3d787fb13ee1e1450388070f821f32041ca07100e1fd44fb8785127a20e4360883713260814260850110221fec244808309b618dc1e9872881071fd441b88390912281c40387f913ee1e1449e86c10f1e257c3c1875d040a1304280861910221fec2ad85650e521cb438b83c104321b5c3798767013e020c0ae8190891312244fb8785127a281c40382050982186440888030c4618cc22a84430d4a0a5449a89c2907320444e28802906f204440180a3138a12263e68205140e201c28087fb13ee1e3c4af829f160617fc3d7851109b205940f1416393d6187c32382c3088226320aac9f102c605545988b43091120d608d8a7a8283050449447818c32141c12981dc8d8f1b1c35ac3cf0d0d081641782050fea27dc3c2893d0f1e257c40888030c16183c4068a67100d081641787f51022200c1028a07100e182c40686b50a2e14543f888c30ffd1ad64fb8785127a1e3c4af829713b6115414f80a3132620444018935185d08163fc882f0fea27dc40888030ff620dc3f8860b0c1e2034403816f0d6a202c3c089650fee081440747818ff61ebc40587cd13ee1e3c4af8c07185a1da40b7815d0f0a24f440888030c16203436087c10f02203c18f83f88f031e1449e878312de035430f811d13d60f042d188350f011ad64fb8785127a035440887fb0ab61ad4360848d0c6e188c1e9872908722a5241bc82f0fea069c503879281cb20cc072483588821912419c62906060432418c617167d20be40886131005105666184b10a122f8c20a8726905719bc46d482584e623d2408c4370f991fce48c8993127a0a6c6148c790c5d086631989db0c6e1884501829683ff32d4658890903fe085c43380cb043108ce188827683ff08cc0ff88668fd310344c147db80be083a2bfc13505be041a279c66f08da125c25c80f5085a0e240cd43e7932612a2119c43711d6183c21b88eb0c16242447e83e7043322a421d843711d6072c47e850101aa22dc2e182330c3a2c0c407878f0f0a15fc4af893d112e0a7c360821887cf22a421d843711d6072c26085010152104406a80a30156203c2bf847b112e09e425a842b0c3a1c540e684970f0a08fc4c984f2815310dc47588a90876072c06a88b7015224243ed80a30156183c40788fd08f61404520809f085618741ba83e71102052c1ac47db886e23ac3ed8aa70f1e257c528829e8fb710ec0548909115210dc47581cb01aa22dc3e5860f11fa140404f861d16061e140f185ff127a136431847d18e4a0d3a3e0c919180e1f023e2c587049a319440f47c1923224f465c87bb93aa317c1e847b38b1a0bc40ef820c8f4b16342f9445188f6073422846f18fba10dc45e45a589322082255c00b10550d1e280861d0f0a264c26084db0c6e248c1e983d081070354280861d0f1e24ac2608082843305940ae816f0982140406a861d0f061d74019878f12560a340df867f0de21da4368819101070ca407b8219010630aa0c8c5a5032213b204fc0d50a0218743c2893d0d8213043c1875d0066264c3c7895f148215bc4e1829f052e15941a880fd0516027c4f6834709561aaa3d1c5010a1e0314134469f8d3e238a36fc25718d1011636f804484ef09dc0224207840e01122cfc59f00890416082804484bf26bc02241ed84be0112062c0c5008907a60f481ec8e6f1cdc022451383d2144a3c8cac100891e363c680448f0f240c022476f912201123b6c8ab00891dae45f80448ec73374022474b9aae01123a4ca3f00890c4e18980448e8b07a4595418183020112399cb3300891cbe67580448cf319e4022472b96120112392c7a5008907960f481e48e3f2e3c022471d96da01120a5c14b00891c6e5f780448e27242c02246ad989e011231eca0d008918d652580448ba71e4402245bb934201122c9c957008907ee0fd80448b1b2aec022458b959e01122c3cad10089161651180448af7274402243c98792011202dc05b0089015e02b80448403080402241d783ae01120fcc1f90089099e133804483bf077c02245798af601122bac5790089148e0f4859280bf017c02241db83b60112137c26f008908361068044841f083c022406180c20112245c58b00890ede2c680448417082c022421384260112178c57500890bae2c3804485cb161402242e185c2011216cc2d9008905f60be804482e705cc0224187830e0112139c273008909d613a804485bf0bac022424d85be011209ec2f1008904261728044818300ec126400b8016042438982871125002e3f586190016202c45787c7018224141db88f90ea618f443180ab091616ec24f8b5d0e46148c14685650aaa1e1409e845d18f516ee084863d10c60104449843b120e199c52e448b82d62f2453e8634876f10dc1db40c182120304115889282131c6c3f582690016202c32888630156122c307810889172c3c43e43db8ea6230a134cad311cd042615889dd0ea6122a005c7eb0016224c060c041086e174c431400b8d5a0304005890505de1cac09a866d1a91002e3f5843b0182002c134887d15a604241928907026a0f6c022898b15b1002e2dd800b0146042431684a1026a2b4c473847b120e030438e83db85120f6c473471d864a01144c582eb06861f14083400b821218b4250813515a6239c23d89070c3e1fac192861701821c74022898b05d60d0c17e800b10fa))) (q (q (ReplayFast.packedGroup 6 0x301c4958155161e27c4057867a84b30c942de851d0a1e141c4ee8197104d073e287860f11f5068e24d81fe825f105c09984be824b206c0414007800e0492079c5f30bde14dc2d84007800e11bc33484a2815b02b4055885a816313f428088ca80f301e4003846f092e114c33484b9096a10b40e680f308220e242d881a30c7e179c27a4079800e11bc24b8669097224e409c40518556068c03a4007800e0964305860d0cd2001c02881ff025e2c8c31f860900ce02c403c8b1f039e222c02a885b104623d404082e105c608fc0b58c7d010504be02881ff000e1824058812f039e0f9421988868163182405841d193fe1e3c60740b18c1a01440ff80070cd20a942b9860b00ce02c431f848101060a8415285730cd2001c30580b10c7e12040e881df151502c605882e103a102c602881ff00ce19a403c805510b60b8c05889b8854b01440ff80070cd2215c59185830c7e182c03381d105c20b8c04182a180f2222c42d8081015626e20e8c66900f201520e7c88b172e0202033c88f07ca238a003c0670cd2170c00381cf0a022024036857713f6140a0e7c609000e019c0e7866903a2209c56e8cac83a3001c03381cf0cd2145c28a8add1039073e27e860900da134c069ccad103a1454413406d8a021434413400780ce170c0698a1700da160c4698009000e0d6428a83f50e6901b60698a1704fa019c27e866900da17cc304840d02bf074428a8c9481a7019c33485c30a1614042bb806d0c122302033c66900ce15cc305804301a601b45cb40d380860a9c15085cd05ae073c04185730c16183429d8b97044a10441c5805103fe010c30b86690c5a21c44db815f128210dc37a86fb0f7e227c43a87010eba1a3c3148289018227ec28185ef1786165c26082a512aa15a418580d2854f182c5cb812f8cd204ba150c9fb0cd215cc31f82a703eb03d425989ac839f19a424082ef18d904be208852910b901b613e88f480cf010c033806d0cd210dc21e81950c7e0cf4097419588f20652097c963097e104464a406780da19a4033847d081a23fc4b180f5066a0cfc50585ee81a70ae415d81cf01a5035e06b8af2824b010c085c60b172d01b62c180678012001c4d54051893601440338669097601b432b40518c76014206bc433192901460338051082e270420f405180a20a84033860b089e19a408580f501ae0aa423e8195086a3252028c0670cd20142085c26d0f2d019e20f806700f310dc02140678cd20c7c305805580c6222a009c41b00d607fc06a87ad0fb21fb400987eb0866023402a843109361bc430e870f0cc618e420884fd01260454198832b047e0bf435389f880271fb42b182530fb21eb402a870f0ee60ca4198810b061e1e844af86eb09ae330c211869b00ce04940968687043e089c00984010ba9019e18787a112be135c3ec87ad1986108c39886c90f361a4c375825300aa1c3c194833102161dcc2b1841b00ce04bc343846710e2087c1cc842903ea0f5c1c84067861e1e844af84d70fb21eb466184230ed21bac12980550e1e0cc43b9808d0ac6106c0358067189a01e40fa854315e2169a187c2530f5a1f6402a870f06520cc40858563083601ac5f18637068214242588a1d0d0a117c3658709025e019c1874055923201521d4c84f0b1222521c9c0e30d190b4e0be872e8457184c40940bf817e020a0bdc3b103fd026628785150a0212ac40e8099105a0b4c0ff866300ca08ac1d38815047e171c3d0892b06520bf40bd42d38a02143c2558515103a133416940998a1e12ac28a881d0822140427e84cd0cd2217404c82d383960b4a04cc66903fe02641c98a1a874f10441f543938b06169216fc0b51791097627b811304b9085e16f808283ff1fbc65888a9072624243f781ff09560e2c10b8cb511f9085e10b8867116e1f2c4ef439b88f6020a1ccc6050bfa27a414c43938fde07fc483843711d6085c4338cb511fa182c1cd406984ae2e643878919127a338c5f18af700d10a8e49e8414850324642714135826a020a0c9c55f02c21e3c3c286dd13262bd45d9855702ae0e640c9422b8a02143c2d784aa8323340c01f409f8b760d22041c8111006027c4088803138a281c04187930fe2201c0c8880b0a1e27dc3c289930f1e1b744af88110ff61ebc4f7855b190215040ab8bcb07a6180c14d80170f9a1c6433f86990da20e4c68c8219848e064a041c1911016020c50382a30fee0c440c8880b0106281c15187f7100e27dc3c28993050e0ac41158c3f055609bc313819906d20f520c8c08303221fdc10c8313050227cc13bc66f01ea09da140c1910fee0c4404142199072281c40389f70f0a24f43c7895f1022200c533809e832320e40c8880f13ee1ebc3fd878f12be1e1449e8a07100e081441787f4840b185c14489f1124a135424f419181060c64503880703221fc428b80830cca27dc3c1875d147219542608597040a18642768b670fe90816503880713ee1e0c3ae80830cca28e432a85970e0e0e0c56686a710021dfc207828103221fc43c289930f1e257c40888030f262c144cf854f06ba182c2f9880d0a6e1f844f8839f0fee023c13b4191810619944088803032208643ff8acd0d4e081440041918872064210cc3190105081629a85bf08161cec1d483a68323126c1f18082813f184c3fa40839022200c30987f51072) (ReplayFast.packedGroup 6 0x10443778393000e05dc1fa419b917a239c33784110dde127425f800711d2187c208861708aa0f043ca809312de1244226864515e6165c44641558c22042a0a8c5711929042e28e85170a1a148401588c111f2223c085866f15ba072c47c410b88760d8a079c95f0d8d037e2418061176d030e1c98082816314846468007118d02a62398082805707fc286851d0a2e1484192802b00ce230447c81cb012b10ec3f3402b83fe183c015408f954e1f72015c32500d62bba013c0ab122a1c8a002c43b172e0014047846d192a183c460802703fe00ac0a2402788762e5c08588c7048a001608588c7172e10ec44c87bd000a07fc1d883890c260694307851f118a277c4604005972e05145cb8ca90526042c4638641004e00140478b97087613341bf842b01460254061842d071206840548aa719aa1c8c150881d118a13f40cd8c9481531e3c3c2895f127a2514533814b10dd009e0478b970c26183c28f88c101523254015802703fd00ae08588c7087622643de844f13be2312013c08f015232545cb80270856183c1bf802b0c9a0d74309851f1182042c46388990f7a08dc17c878f0f0a257c49e820513be21bc3d988c481532e5c013842b0c1e023c1bf802100560034326835d0c26147c06a88c10216231c21d843f092e114c21680d1071202a404180dd10de189414482a9118a06940ff8bc519da1c042bf82f5110d02a606a810b118e10ec44c87bd01561e6446281a503fe0be4058858d154e1c8c40e84fd12260712013cb970c26147c06a860f1182042c463808f087622643de80a3012a10b439a8389001a009c00e80bd01061e6446281a503fe02a464a843f01622a9c391881d09fa244c13581c481631e3c3c2826312be24f463d815d180e1b0423489288153042c463843b11322e5c309851f0c1e230406a8799118a06940ff87bd046e043c0f9881c812b028c5cb86130a3e035430788c10216231c047843b0922126c24b81ff192a187c11b87830f1e1e144b7895f127a19244a28a6705fa21bc2c381df01be0b3a047cb97194a02c444382a5172e10ec30788c108ee22643de808f1772184c28f89df118a103403784b70cc602a408a81cd045a10b41ad83890296067c0eb886f02a2054c1d0408f972e184c5cb843b011e0ec41c4860f118222643de851f13be0694462408f8162221c0418b97054a10ec30788c108ee07fc30b861f0552231420684b702720254047808b01e60bac1f683790c26147c224886f085a0ae41ad40f3972e183c46080b1110e187c30b82a9118a048444c87bd045a1b6c5b9851f103a0abc3a140b1972e10ec0aa81ff0216231c30784770c3e185c46082a9118a103433784bf13f603d409b80b11246153c1f080f2854b2e5c6528b97028a10ec24d81ff0c3e185c2488b970c1e230421b88990f7a0a4c4ef822d054a23142c682eb10de103415c82d702ca207418785ed0b2e19143d387a9127a25ac4f584d50e450c3e0b284fd0a56248c26c81e285af08b4175861f0c2e0b5c32285970bda13f43a842d78f561e9c4af893d132a34dc04142b98f7a2e5c21d860f1182226428f822d08ee0ef400281db0296020c06180df08560b3c38f82fd02a62afa152c61f0c2e2d04144896f1789066e46087dd11321ef41de846d092e13cc30988870336147c135822d00ea1c6c20b837f078612dc2158a5f0f0d0a863078236848b11b423b8c9508aa183c11b8785127a0f0211bc641154e1c8c40e864b021e27720aac43d0876199c24d8155172e0ec41c48237048a11b423b8c94848b199c49c84b9138203d42db8658846f16d44704155887609120a2c6130a3d050630984f8803318642e1843d086e050428f86130c22227c34f845919a212342b782a90f0a00643118621127a141454a4141887a10ec51d87830f0a1d744b7893d02aa07fc0a0814482ab141c30c861f04ca167406d8b3907820d4c2b0844102260ee20a0ca3b0f0a24f43c1875d0a0e186421b843b093610b41c181410ac60a1431b845b08aa17fc2fd82a5160613ac05585970106193c33e41418876126c216838314761e3c4af87830eba1e1414985070c3218b421e8437027e222c3df889f0c2a277c0aa82a10282115411b8b030c06173c27542378156020c32783c8828324f45f18c070c6631ec31b89db0bf6188c0578561052e0504277413f8876126c21683870c26147c51d8785027e115423d8083015631ea09fc43b048a126c309851f085a0e1c51d878f12be1e0c3ae860f0a0e186411b82b9055204fc44742378c26147c30c8383087617fc2fd8b03052e13ac05180ab02a6165c21580830cb60dd41ac8395046e114215cc3830c32141c51d87830eba131c3c2893d0f1e1a544af82a908b618cc44787c3114e21e42b0800f08ba020c0a58c9306b5003e21b843b0e521c9c09080ab17ee2c0c067800f037d0aa62878372827f184c28f80d5087604fc1d881ff06061b8458888a711862294413413f8512189415b80d5070e141c578845b161e1e0c2ad80a306aa04fc215837506b505563128af10f0625bc59e81ff0f1e257c3ae845b0ac6141c30c8437087618b430787bf113e126c308842d02520e0c0aa89f1054f132466b42a1886e0a8209fc13f086e0a8421e80d50c3a1e3c21b8b0f02aa028c3e187bf16d21ef2152c6250543164443a415592be)) (q (ReplayFast.packedGroup 6 0x185c192814d0c66115406288e3028e145c0d58282828f00a400d885b064a0154320862d0ce6170c43a83030c2e227c3df88230f46187407b878f023a049c08d892b0dda0ca2062c62d00520c9402a88750c52053431986410ce6170c1818617113e13340b187ab1256257c19580cb128a0842012c26909f2198c0ff8617000e23a430f80250a9e17742f2858111c60204318879b12d618745cb850110f5009613484f90cc607fc014885b05b20c9413484f90cc607fc30b80c50c3a1adc5cb84fd1046104413981750bda084c10581df1302184401283f4818b2e5c134800711d213e433181ff0c3e216c3c2893d0822184447180810c660b640ff8785127a1e3c495889f0f7e11540828083024203a451b833110460bf411f853502ea03142c585ed1302082a0a1c66303fd02d61d583b50ad901ee35a8a7a803710ec00d8437087a050c002401b81aa0a4c192843b087a001400d854f0ace15942ad85550b7a10440a4861d09fa145c280807b0f421eac0a3822304e607fc30f837b078202d4183844107e5051e0e589b6816b10441d385ed170a07fa03dc0d50292187428084fd086e10ec21e8005064a0a4c00d855b0b7a01ec0a384110aaa15942b3854f1256257c6038cb9053e27c44cc87270146032c041843f066208fc2f685a90b62207c0e680b508fe03920a4c43701aa10ec21e8005064a0a4c00d855b0b7a01ec0a385550aca1e0c3c7878512de24ac4af8993127a301c65c829f052e12a44ed876907a21c9c065850103ae11041988645047e0e9c0ff407b843e140426087e50065006e21d843d000a10dc00d80411996143c4ef816b01b61efc09f81fe803706cc00d861f034a07fa00dc437036610f4002821f0b86035431889230f42145c495895f0292301c65c81ed04461da40ff807b0222168c1da801a80f718c43d0895f03da301c65c879b0eae1a54495879512de1e7c0d980d50c8e1914182801b088e078c03d422384d60e9a10fc1cb0f7d07b606a86030bf60a5c2678922803724ac0b3832b05fa257c60381b301aa0a4c21b832500360a5c29f815d0d121a7403d81ff03da0f4410f879b12d633542de843b07f1087e06a8c5f0c6e0fe41e9848d008107b65df863080f7035430f877b1789006e4958167066208fc195895f180e1a543b48747036603541498437064a17fc1548631124616f43ca879b0f3e14544b78757087600141d381ff060e263c24a807f00f619142d183ad0035078e3b48c0701aa10dc1d583b503ae191c182898f02ce0cc403f807b0037078c0b780af01fa006a0f1c28b0d32138414a80ce83af04442d141b381aa140426085110c3a17fc3c1878f0f0a2c0c3ae895f127a02940198cb9068d052621b843d000a050c4db87b1039620a4280808301b611ec0ff849b0c71051e0b28437087a00140a184d9028e26dc3d881e30395051e06a84d50c3a1e3c4af8c070f0a24f43c1896f0eba13442aa85650a9e10f400284110b8605740b7816502d610dc0a182730a6a20942f686630b2e07fc30f811d0c8e0f0432283070062110427683f2828703541a8889f091a22bc0e58411148214044e1861d02ca1e0c3c288190eba264c139853506a626cc2cd40d98c46035415480d90089039643a824d03d903661d980d501b2069c12b851d16921c543c7812702360334495895f0dba06d40d98b71180e00bc62982230d0d036621e8005086e0c94307801900d32bec41140458b8603640228879104e01a427e89dd0ea62102034c62301aa187449187850a9e158c49e8adf0106052c12681a10e9d011606c88790d3e1f0c1d980d50b86095c0348ae907ee1c5408a81210106093402240d981ca03640a440e5846e03940ff84490105036618181ff01b21e6c4b5843b03ad036618181ff01b20bfc1da82890c4a03543e188a70c66300422284430286075c3c1878f0e021dec4af82bf028e14620ebc0d50b86187451d81d682930ed4144862513e21afc37a892712321c043cd87850c66111422182bf05762e4c10f814903aa28ec37386a08003039407188a7000227c412289270f362f8a072c0e50d3d0006071862501aa170c3e188a7060607fc06c814300021e0c116414381b21a7c14485c3015e2c0c09f89dc81b310dc06a85c30f86229c129843b0f02075c0ee400185fe0c04000867b02e2029436686cf0d22059c4dd40018e020bfc18082890002050c06c82be848b10dc31289f10876249c3cd8633124a0f6439440d9886e1a0406c86bb0d7a1ae43518a0504b6106459440e581aa0a4c2e187c3114e08dc0ff80e50c3a10ec12c89dd08f6324c13842378c4a03542e187c3114e0434116ca3b0c3a10ec0ebc9dd038b126c4ad41a18f221c920cfc0ab1281066e21b88e2820f041c04141778cde2b720aac31300e9042e156866f11e1037e3cd8ce4816b0db406f408d8aee15f448240498216183c085851d0a1a148401584fd011a222c44386110862224c0d3800708220ea405a838707ea0e941b783770092222424b84b6816b2184449408d82aa147c27e81ff0a42143428e810b166a066c0468ad2816316ec0fd408f816a119c63d408d89fa07fc290850d0a3a042c59a819b005619bc00380b110561ef444c88c7011e023431585810ed617ac2d880f4816319bc28684fd048602c424e841102ee113404941778cde) (q (ReplayFast.packedGroup 6 0x1f401081ff03d21f8a03ec07d0fc5020628780d50316187203ec02311c62cec2af850f01aa05ac0438cd480b3008c471855f0a1e00840ff805902c215bc0c9848f0bea17dc06a8a7509f223a459a865e8047008c3f14069853e338414b4029863e162a011c8e3004623a406488e9004207fc44f87bf04d200a4170843b0cbe13e466a878f00d20bf44e78a29010619c403e86ad0266016c5c58af280d300840ff803b8cbe1d92014c8e9004207fc19280550876197a011c8e3004207fc192862d003613e4011826908b212f401488750c4a116c0e28b96805318b400d84f9064a12f442d82d900520b1c0348c650076174a034c2690a1e006c42d802103fe020c09080691046095c08b87150e1e24f44ce406985b20da4487403b88fe0412014c021004b0c7c0ff402391c6006c27c802103fe10ec3314021804600a447180810036009419280230c5a1904014808111c6006c27c86730cea185c4358b7309fa129428a88bd08220fbc1c38197074a008445040298f7e227c011802904220124034861f08761c2c01d406980d200a421d80ca80d31efc44f80230052084402488230c3e0c145cb80690b421eac3d3892b127a0ca451b89eb047e0904041854f018a05fc2c983c8819709a43df889f004600a41088049099a032c072814702921c3c195832902361bb20a4c61f0c2e246449e863302c61eac495832b106a0ca20a3c2690f7e227c01180290422012441180cb01ca09cc0bf8581018a14c430f861705fa0c1c05a868b0dda020c3a6812106622e5c386870f082225bc49e85ed15be165c3fe40e58f7e227c01180290422012441185310c3e185c0a38307131e1a2c1e786f5124e25bc3cd89eb0c66153c5248441172e191420880e4828f08440118029113e1efc0a3870f023a2f520a3c7bf113e008c01482110092208c298861706560ca451b811b0d8e08fc4af837b08222e5a08ec5590ad6187c386870f12de246449e82c3079e18cc2208726819709a410880230052133430f8617113e1efc09380cb0656250c386870f12de246449e8647058618cc29e844107b2058c1e7872681971efc44f802300520844024882305fa0c0c43a80cb010604742c0817f04e602d208ec0230052049c3df889f0422012441185310c3e185c12883310e1a1c3c5cb896f127a10444f58633148604362a78441095d03962cb826b0bd9032e0118029024e01dc3df889f0422012441182930c82038c0568b9700d210440658251066226d4387816902b2246449e8c7b180e27ac56f8c0907b224a2065c5310b0205fc13986790bda1e2410681df130102d63e2824d0b0901ee30b861f124618743c2893d0c660f643c7895f01960c1c4c7869100f60f3c3a087610e2a02d4090846a8197187c30b861d0f0a24f4319878f12be24ac3c1896f01ee058c51b811b0d8d012630b8641154e01243c7811d1256257c5ce8ce302ce263c07b4025864a008c316864109f219cc2e18675004a0312011c02900462d5c42d88e9028e001c134861718ae238c2878cd502d6157c043c24f01960a7201dc069172d008e4748b3b0076020c4748493052623a40a3800704d2008c30b889f0f7e13342878081024202b438a80870349031e0f381a48077043443a88e905c200ec41181a1018e1e443a440c7821a21d447482e1028e0c9400382690902041442d80c70c2e124c287861d0f1e24ac072814b0076208c44f87bf0ba6215c2bc814881cb043443a869718c901f61db8c40804701f40728361004601f462b808111c623a4320889f0f7e0c9414982490e7a096c0638083015a0692063c8e9021a21d401d882318ae02044718cd50f1e257c06381a10f7e227c11f814d04b60b843a48af30302028c0d2ccd50f1e257c4958a6f180e30b414f41a182e605f41a7414d8af2077c38e81730291031e1498c57010208fc086887511d20c940d0402380fa315c04088e3047e043443a88e9064a008c27c80e5019209a466a878f12be031c0a681a1964619c438e80ad17d1053603e8c57010213e447188e901ca043443a82e1019209a466a878b0d52143c01d88230c8218fc2a783fd0ba216740ce84f50a5a2e5a063cc57018d039662b808111d20c9428980c98876001a03ec03b104601f462b88e30a2a140467d407d91d2124c03e84cd018f10ec040407d8076208c474810d10ea185c44f87bf064a001c134897f10b618743c1878f0f0a1e2c3ae895f13261aa42ec85d70a9e165c2ce80c911c62544170876f00fa2c8c0a481d9018e0bf4507819d09f613d403a835b037606f402b8212818f23a4086887505c2216c01d88230c2e227c3df8a291296020c08a80e50342031a0a4c2e1058e0bf451487910fa2020a064c1fd007725fc01d407d83be153201dc6410092185c62b861d0f1e1b74495808111c6069c086887511d2227c3df832510b60ad40b289ff01060b8c01d82490256309c0a5807d047e095c134872b05ca11d424385d30fb6228203ec641009206bc5198bcc8077190402486170c3a1e3c4af871902ca1e144c986dd12561e2c3df80070082095c21e8a5717d600e401d818d00fa1574517832f01920a6c301828b0d32137a086c10d028f10ec014410d864a0adc02a88e9045223a419282b700aa1cf418186290c2e227c3df860911c6143c30e810d1675031643a83030c52) (ReplayFast.packedGroup 6 0x186c13240c58a2e34d205ac1cb02ed02ce1a88a948133145c04c40a7863203ea046c62b0589021e30f8646810b09f42a2407f8c4e1d2a03dc4cd011901e62e68a0080e3002c1014005887a0012035c3e500190126035800c808b0034445404186ca0dc2018c919054500ae0e680828037020c23d842a803311dc40f4001886e00343078000801f12640ff4001886e003406a8325001e020c0008019003605ac0408041087611ec03c843d118e072c4dc8b471385006621d800f010610dc006847b006221e402285c300920064000802b0482094411f8325008a01e447d85c3114e1f0c007843701aa263c30f807b079e13f437a892712de1e6c52189eb078211042a7843d0c8a23042cb821c80330004015824104a208fc192804500f223ec45387c3001e0354038832b02361b1c48c895f0f0a0062038c02b047e0c94022807911f6000406a8711125625ac00cc61d087a006427e88c103fe10441bd402b864a011403c88fb114e1f0c000802b06521c3c49e801903fe04744f5402b864a011403c88fb006221e445387c30002003c041843701aa01fc03883cf0dea249c48c896f0f361e14015407f864a011403c88fb114e0004007843701aa1c34387871112de24f44b5802b8c3a10f400c84fd005623040ff88270822290c4f583c10c3e0432038c5c3086e003423d87c30662049c4c7804983fe2e6c0978ac6808b000447c8253114e1f0c0078437001a035430588fb03ba2774022808503fd011654e8c0d01660c1418387a1024e03ca018c8a70f86000421b800d01aa00640ff88330606187401888f9153a182c0e74031800210ec21b801903fe0d7c413826b008a2f0a00cc43d118210ec21b800d0c16021447d4001887610dc006800100fe00c2000c437001a07fc000843b0032182c00d8437001a03543e488b3106610f466a861d014e231a00cc00f010610dc0068001003610ec23d807f10fe09340a5877d0ec615ec0e640018876229c3e181ff001e020c21b800d08f601fc47d80490002209c47c82730032011645387c303fe035441983030c3a10f400284fd08220dec043895f175100060078083086e003423d88a70f86012402288270002006643c824d02961d3c02f876305a60732007c437001a01c400c8437001a182c03888a70f860484055843711f610ec21e8005010a07fc00787a113d6302456f83c107b21c9c1e789270e220cac19882511441003e495895f06560cc414f8c07060e05a400740b3981a094c4ba4085801a229c3e18085038a1e0447c4071824210dc00680d500e21c5421e843b000a143c053c501014d01c60558437001a10f421d800500e2094c4dc80a783960102038c43d000a10ec00d8121015610dc00680d5064a01c402080790f9222cc01881cb03fe14040e880f70c3a086c183878f0dda1a544584071887604840558437001a01fc018807103fd01fe21b860b00190066666801911f2182c47d843b114e1f0c09080ab082202140ff8049104e09cc29a807f136a0cc4387871112321ac4603829905160f3203fc1ff0242021c18380490c3e038c06a832504361bb403b807f014e1e843d589eb15be0f0433b898d0c8a124409c84b6814f02ac34a80ce810f0354195892b06f5006621d843d000a182c47d88a70f860c9400c8031118607fc024882680e3035400d850f11661f2406340318c1e10f4002803111f601c4042c49b089e198c31c806f00fb11b440f40318836006c45987c9076207141c1850100fa24140188af10f061e3c3c2875d1256257c4c98707180e12a408885c9185a059c198407d8936113c331863900de11b414740318982140400d88b301aa2414578856f02ca05740b787830f1e1d74495895f0e0e13bc6038111006101c609f8040805300a40ff40658c16018e0068437002a010a01dc65f03fd008e05980a71251008615682310dfd0056218800c801f305c1c7400d966a008c01081ff002a01c418f800d0a62198c566865704d612643f48af2801b09a401d88e90f7e0194031889f0f02008c00a807100fa003424583cb15e21e1449e8be30f1e1a544af817f0a0e00840ff831f0f221f8c05a80d9010621c40078c7a80fb05fc0ed890c801b019401d88e900c62bc43c2893d17c61efc44f87810a0e01f40418a7115be1c9c042800d1141021644f87bf037e235c581407d804207fc00a831f0f8900ee01081ff00760052038c063104614340328293004207fc00a8619113e1efc192831f007623a430e8785056a053c20f82690f020a0402ac24d010500ee18f803a802b018c01184cd004207fc44f87bf064a21d402a86630cbe09a4474801500cb216c3088022802b1894283861905122c3c3c08a3b0a221e0c3c787850f16154c2b087011256257c36e893d0d521dc45d789f1134a0bfc00a89770e52036422184450d4a0afc26481d50dc61b94367807102e2096c51880850b32175c274873880c7190c01081ff166a071202cc2db0105008e01188e3004207fc02c826900ca129403e806311d20a1427c8b350cc5018e01081ff0cba211418f806280fb238c01180651046058402c8269004207fc3df807d075e2d4c27c865d11d1019602c82690046238c01081ff0f7e1f8c0f480070cba13e403183af00c901f602c82690046238c01081ff000e198c4748a4109f1016601180591046))))) (q (q (q (ReplayFast.packedGroup 6 0x26444780d50c3a1454430888681db218404c888f110e03b444a8007085e06ba076c8830f721e1449e878f12be040c533876d10d103ae3cd84fd16dd039e08d80e681af1fb45c0800101ad015e02b83e907ba353410940e781e603940a340d381aa0644060c91b19d101b60ec82c680bb035447d861d0f1e257c03387c900ba01b40e68a130fd901b644a816b04de01b4144887f0b3e0ac45298c05062206641a180d301e901b644a80d50c3a1e3c4af82990fda02ac158806c80f301e41cd8135020e06e402f877c80db05ac03c80d50c3a1e3c4af829906d623a4051826f0f0625bc38088b30f920304069839b026a041c1a1805b00d9034e0a981631a5a231a060c07912de1c0445987c9069a0d14098806d85fa271c522887e80cf019c036886500021fb204cc00103e101b6305806a80cf184c03540338cde001c03d806d08220264474847708da27ec14781f5012600cc4bf88648067001c019839b013223a2019c0070fda019c260882d02c2145c03d84ad01a6185c1e3866f08aa067c05586f50dfa1bec3ae86c30d1e030421e89fb0bde165c2a5803301d621fc1888bc081a719bc07d84e68133001c1b54067800e133403388e9013203cc0358895086602d44634099800e019c266807b03da01ac44a866f03a205a2033c00708ee11b414780670286049a033c00700f611dc236828f0b52026444a866f03a2019a04cc0070c2e0e6c069882d0132092c38a81210fd9034e003847708da043c147407b88aa001c2e1854f027e03e402987c9116601ec38988fb01a6039c44a806b073607c409081cb0c2e14042b7861d01ee1c540ad816d0f1e0c14183825103de1b1434380ed01de027434140e7800e014c3f68053000e039c1cd8b7e81cf03e40298713000e170c03d88fb07d20a3c2a380d303fe20b40b085170a9e180430988650fda067c37d892d07e1035e309886481a7014c036c00700cf231c02ec43d0fd9014e07c813f07d2153c22a861f0c5e1e6c4b5872300a60174033857101a5019e64a8521104101761f480f9027e153c22a861f0c5e1e6c4b5872300a6017400284c3021e057a02ec64b0a160542029c067027e153c22a861f0c5e1e6c4b58723000e183c02981cb0a02223c0f880010c2604a2029c0670c1e10441cd813f0a9e115430f862f0f3625ac39184fd0eae1e84375895f0f2a25bc07c861707d2001c2e1866f0c2627e402e8179047e18ac136806d152e148c07a81f70df2344414f853b0126039c02986050922112c2fc4067827e153c22a861f0c5e1e6c4b5872309fa03e41f480670cde035c20889fb13f1035e1f4813f01f2153c22a861f0c5e1e6c4b5872300ce0c9410e80d70ae2192c1798243021e1292033c0450866019c4438c950ae201aa033c4fd0822002403580671112140443040098ae23504359800906b20e7207cc13f08da03e4337817b8436011207cc46d01f2042e4b3864281f3062c236844d08aa001c08584f9008a23a44388c7b0f0a1d5407c8c0f07c2208a085c13f08da0124003821b086e1fb4121810b0fa5003621b800c827f001c0f6813f089a11b40bd800d041a2e020bdc14303da04fc226846d000e08140f483a8827f07b42f085db027e10440a189f88297247c30e413f82860fa40bd857103e6052c0d1813f021a215a0a5c1f3089a052a0f9c21f01e505ee0bd86f102f600145ee416982d2231a0bdc46d07d207cc17886b302f507ce00383e903e6148a10fc38902f505a621988e8821719bc2088205021614bc436410b8c260fa4003821102161d143008168843b19bc14981410836259a106c5df0bc2151c2ee85db07d2153c22a86370f4224ac106811518e2052210dc43703e10816003820507d2151c3088522840b0814108c109021508162c08204841b10cc049844d13f23252102c0070a8e17741f4854f08aa215c236804b0d3e2a3c5c0843700d600b407986370a0224820f5c0f503d5080e09a81690699046e08d807483ff14d4208866f12f5052e0a1814a833b14ac0ce81c283fb2d7c3f341f38286151c0d241ed828606920a7ca99062e0ccc20b814f0be107a6086814883cf04340a341e385da001a0eec529072d076e44980071129075e02d808283ab016c08341d18a520b420e7c437008907363c7878512be0f9a0e2c51703e61c8a018c0d5091e00c43c241bf834612d20dec0bd0eed06ee0128146837301540ed873701ba0b320d9c025029906be305804483570a7c14b80b7051624a2093c127034b068c0a541a185e2097a09cc139029603ec0378888827311b4007814b1272041403a41038f1e1e144af893d0409038e07181388107040c04141018202020a09ec13d010504ce0998082832f1204041419388fe020a0c5c4710105016e02d808280bf017c04140bd817a020a05dc0bb010504c6098808283031214041417785aa020a0b8c2ef010505a6173808280c3018404141678906020a06ec0dd010503c6078808282c7190425041598c8219ca0a7c6410b81053632d81fe8297194c0ff41498cae07fa0a3c65503fd04fe32c81fe825f199c0ff41278b6a07fa08ec32103fd046e18d81fe822f0c8c0ff4111862a07fa086c31903fd04162d981fe81f716ac0ff40f38b5e07fa072c66503fd036633081fe819f05943f940cb8c2e127a064c5cb037100ce0198954818f) (ReplayFast.packedGroup 6 0x24c427408b81160074013807f013600ec0a188950016143c1428c82813701fc1cd809a8117022c44a860b00fd022e08e807f004e1ee4427808b0126038c449406f81aa01bc30e40938ab6143c665815d02de08d202cc19900b1022e03f80270116224c0a181a30271022e42780d50ab633443c2893d124a21a40dc8055073615ec03a805b02661ddc05e810680ff2a3c022401d803a01fa03ec001045501be020878504c624f40ae816f15be1b044948023051a2c0a017c57910410076060802f003a009c3098092803300b43ea86250551003e208800f00de01f425a400f801e006404540ed8b2e06ea049c09300520004073c60b10c9024e04985bd01c7050c06640938996147a020c4690aca052a017c0c1008a10dc013801d005e1fac28b84330de210440a181a30126045401680ed01ed00be21b802908ce145c21982570ab61b7c0a58637149a048c08c85f50bee1e843cd897312561b743ab8b71005e136c113804081b3183444a40c1804e007408e8094811709e420880e3001e022c06080fb10ae16fc17583ec819b068c037813b10ae11b425c893901c503060d081c910ad0256427816501aa1f5c05580c1053d007600e807f902e1f3c000822b136d007604a8027003a01fc0148437008a184c000822480ff092c28b816100fe34fc38786d9184e03340da4095812a225401d81970137068c0d2838d029102563eb801d012a050c0e7839b024210440df409591260fdc427843701cd00760138117003a01143098027003a147c036c51701aa0594000861d142a1f643d6878f0f0a07344af899318a900a602187ec803b145c20d843700861f643d68b8100521fac0a380d90fa604f400e8115026601d410a806d0faa00b430e80f70e2a1e1418082550a71007609e8283037202542c6805b082e026c083801d069d03660b280d8828f10dc01487eb0286062c0c9813b103d00a620d843700862e042ad84cb0fa604f40a38785127a24943ea809500b604cc01481b9020e02ec1a74029886e106c0218b810ab6051c3c2893d124a1f5426587d3027a062c0c98029103d051e28b802d0c39045e3eb8117007613c209dc0fb0349045e44a81170fae10dc02281210736050c13c8411026612d403a800f020a068412f82eb1111048600287d6822f224c08b884f023b2a3c07341178996009a067c603019d039e309804480ff0584125807f0eb61e8450c40df8286104404984bf001e064c03d881f01f6097a06cc51701aa18743c7878512be264c49e8297053e031421389da812b04f404f407f925606241984027812a009a039c0e503ba039a013c0d911f604ec30f8027035e0ac403f828706220554090827d00e501fe01381af0fce036447d813b028e045c42f807f077e047449380df0109055615883110c4e02bc62380f4823b01fc08b885f004e1f9c055814710f20a241ed8b02804f04ec06c88fb022e217c03f88a70f86209c0d780c711f219bc3f38027033e249c48c879b0f0a0f0439184550239009e0a3811710be036447d807f0276209c3f3843711c6229c3e180c711f210440d7866f0c3e035431580eb096a0474248872301b6009c3c1845d131a2f7a0a3c0050fcd03ae208845508da0f0407589f880a7014c25a413b835e049e097815e818f2d24140878480ff02540d781350fce10dc471839b00fe19bc13c800480ff031c3f380d911f6049c30f807f0242230c00240c7812a01fc08b885f104e036447d81af026a0fdc47c866f0fce10dc471839b018d049e04a811710be049c0cd8097825e04d408682b1012d049e03f80d911f6045c42f8827035e04bc09a869f07361f9c1fb88f9018f09e4666407f812a01fa052c13102a9027e036807480ff045c42f817900fe045c42f888f042e04d4097866f0276238c1cd8147013e21e414487e7018e0c24057882715d2029458180d101460402057c26f15ad029608b885f01b223ec14488f90c3e229c3e18b4915d21e0c3c78b0301b61c044af80a5015e154c15f89d9052d031e08b885f01b223ec14488f90c3e0354063818501a204040518b0315d2049c4ee41858c3e22d415d87050e0625ac3d3861d0b8a021a04fc1470276238c1cd888f026a085c31e809f017a1d3a0a3c13b11c60e6c06c88fb00fe223c097861f026a085c08b885f05fa051c43c82891532016c0e881d6828f085c0d989c68277223c09a80d911f6045c058885e80ff045c42f817900fd027e02a8147020d01fe4478217026a027c447813500fe21e409d88e30736045c42f8289042e061454c882700b6041c0518b03023a2ba209dc88f01b223ec08b885f114e1f0c3b5852711f204ec41341d1820e034405182bb13ae0a6203fc88f026a085c03f88e3073606cc4e3809e8367016c0eb810701ba02f439b874e80ff223c03f821701b223ec08b885f013e0ce40fd41af911e045c0bc885e8337223c0bcc0010fcd05b617e8b1905f5020e06e81d70106271c10082ca82d30c4c6ae831101ea07e41a4415f834607a206cc60b0d3d008617480d90041045e08b87e682a3059c0308106828f017c3a7413f85f6243a093c8c3104d048647c8a7d08b5047628688db1959045e309819a8043043401040f98f1a04c42dd88ec81df04c403a40ed85fa052202cc1170555009602c802503660b1c0f282aa80db0474036409981da)) (q (ReplayFast.packedGroup 6 0x2a00bc51f002e006c013800b0066187c35789a700ee1e84255895f003205ac4f8827b00860a1c3e740338036005c005806703b60244014802704f610f437d892d02d6001c33788c70822019441680330a2e10dc47484bf096a20ac07a849707e2267c4fd854f06ba17bc21585ad100a28941474065804e02142a78aaf0169006600580270d5e02644d387a112be05ac17c82df053e0d7402280a3085611dc2368856802f147c0058027002e187c03b84ab004e002c30f843900ee10ec35780650031005e00b81e3009d005e013816b0016185c02c87c70872005a00dc01b0a3d015e62380ee8037002c01380570c3e01dc039801b004e002c30f807709561abc03480b5000901a63d680688037009c00589a70f42257c0b581f114260be414f804506ba028c00d4069804e159c0b5800b134e1e6c3ab8d110f42257c17c829f01fa109403440778a2e29ca039c00b00ae009c21c843b0d5e12ac01080658f9e29b43ee40578016009c033805700ca076c0488029026a069c00380330cde09e46644071886e00a2032c431009e10ec2c740578016019c255805700e2001c014889500ca20b2038c057095600840f1882d0fda01965368cc880af12ac005806700ae001c0148895105a04d4337827d05220ac41a580a71991015e01385010956002c0b580210ade153c02b805d1059015e0b8866b0c7e060459a40218016006621d81f0801f0c2c343400b80fe01dc01080270a2e003c0d3801900160c943e987d90f5a2b2406a806f021a187410b878f12be27c43ea81b9011601cc13a805b02620eec0fd80570fc603fc0834021801e019401380210fa61f643d6806e80cb003c00c800b004e026c03280e509561f4c3e7826f00e202743ea4071842e04440388342813b189406a82a88137002c15887ce80e70b2416380dd03be27d2038c1310115008600c800b004e140428a805900421f72032c21700e209bc3e7406180c20fb2007c00f0c1602ca007cb35001d0086079862b00e5006604e8027001e0064050800f0042013a00cc0190ca2003c032800b0136226a059c0770fd90276007809d08761f3a010c0210033006428f40a18a2e058458e85410eea129c549409d80ca002c086851a80330064013800f013a145c142804e813b009c032800b013a0204255409d81e603940f3409b81e627ec039406580ca01fe0c1800e80e30d14038834c8043008400540718262046a032c00f004e006428f8a41009f10ec3f6401985da003a00bc61d08620732005c00f184a01940388017001e009c03f800b013a035c0c1856700320df428f401981e61edc04d800102562154027801881371f4c3ee8515050901fe0138071001e02040c1851e80e302740328070803314ac00c4071801e10ec3f6809d002e003c013807100fe14543ee800b0a0203cc3db407f802a002c139843901361f643d6807f00de314203fc41b18a21eb43ec854f01aa18743c1878f0f0a07344af893d02a61eec1e2862500fe1f5204dc41b18a203542dc861d0296248c0b7878508c2115c2fd86210166300a03fc0550426016c0454071813a003c01385c3097a005420d8c510f5a1f64287855b01aa01bc2dc861d091a248c04d807102de1e2c311862108c21f54354807f01650276612800e80ff100c07685d0805f0edc0174017801e10ec17b801700ef10ec0074017802e1f3a038c5b902de057406a82890c4a24943ca87a10e0224ac4af8baf025a0a6435580a1013a279a00bc7ed00e2184c038841b001e009c3e9851701aa059430e85b90f1e1e142aa856512be264c49e8949053e30bc600828d13b6005c1a8872d08c602e2038c0450862003a01ec12f151200f202cc0270a1e01c2023c26f0075010e01f884c807b04d40bb8348807704d410b8348805b00f458382190361003e093800e804b068c09787550236052200ec0e1045e084a007c0250c1600ec0078001028a0092007c02518a2009c00e803b004a1fb40078081050a290400584fd003303cc0d6400f98a21eb43ec8019012601bc00585010a2a050c087800f0fb900663ec802d056e0e0400c87dd0016037c29a841104e6050c01581050be100b61cd87d501fe0154045805b0266041a012c045086e010c01d8045086e0074013807f002600a43e984330de2068c01682af00b2305403a81e100ee104c0e38047001602ec12984c10a0210dc01680290866159c3d687d90056009425b87d508aa171c3128221149a1e6c4f0836506ce1074203815b0c0e237439840bb88ce009c260856704a613fc48b8a4d0f2a1e843cd879d0eba24ac3ab86a909b631241b28597019205341c182fd09de0cb469481190b2901fe0228437003a068c014807f001609cc0a1809f80a6259a03fc045086e009c00e802d0052170c03f8175055e01643c88075013e04f4015805b0e66084c10480bb045e15243bc89f50372064c07081d6813f10dc014802d00fe0abc2ad850f08ce18dc4b387950f36011c0e3875d0eae070426084db031a0d7427783830fbd01fe21b87ad00fe1f4a029c41100a623d203fc50f0ab601fa04dc50f0ab6052a045c055013d01fe30e878f12be330c3c289930b362fcc0a58923185a11941e8403b803a009c3eb808b00fe00ec0a18895001610dc04d804480ff01fc305807f011600740138895019a002c04dc6130f72) (ReplayFast.packedGroup 6 0x2274416402b800a04d40088217000200ac416819707be00bc04180888057002c013850f0e461e0c4b78005026a004410b804d015e0554014887f02da3322011c00b043600440118038803b004409e826f02ea02bc54c805b003a075a011c00b000201ac0388433086e1f3c3d687dd008e04fa002c001004600dc42d8871004e00ac0118001006e216c00587bf113e0714474800711ce2b6c3c289930f1e257c0698011000a17340b285170536180c18884dd0b16153c0ca83de806f008c0008005009619b4474866f11ce002c30b802708b200ac28b8ce90f161aa43c1875d001e2b2c22a801102120ab401f80408057008c000802b11d2208c44f87bf000a009c01b885b00de140428a806500b100de0058023000200ac474861f000a185c013804b0cde0aa4473403582aa21d2015c0050022000401180751045008e0028001002200d401b8071004e00ac28b8022808318d409b8050807f0c4419d8282806f0844134402b807e01c40028011006a0424005800100d610dc3e782bd005600da01fc00112cd00e610884aa806f12ac19b81eb047607fa01ac027006a01c4005861719d21e14047851e806b10dc000807112ce001401584ab0022009c3e787d90f5a1f4c293806f0a021272015c0270a1e008e0058a35004d0016005817b0003009c0008023000a106c0368144800b008c0088005006a009c0058617000233a444187b90c26213c081886900aa1e144c9803711260e6c28b81b9037a10ac027835d005604cc614826703b226f42a780f1041d008e0008005006a002c0f88617004e33a43c7892b0f0a24f44af89930046184c0058027012a21443da80e8806f009c0348035800a0172007c0270a2e002c2ce856f03522b9a002c1450002009c28b800b0c2e106c0b280050e461e3c3c2895f132624f40078023006a01dc1c587c7039900d601380010016185c00285170e461e3c4af8785132624f4011816513e20044007808d006a1fac3ea866f062200ea01ac011011a00d421e886e806b0044188803b0cde333a011c1650a2e0314020829f052e2b7c360835101560a2c3d68022801f0004013851700161c8c3c289930c3e05942ad80cf1795001600780050c16241403b8005001e00443058905082219bc315838b0052009c00081650a2e002c30b8325015600dc0c8803f0dea1bec144875d0d1e24b405a83f10982267c2a7835d0bde165c2768707031e0e0c1c2839f0e4200d437986f70842047c130403786220c4c13b400f8052009c00081650a2e00440058adb0f061e3c3c2870112de257c36e89930e320d5c2a88005006e182c1cd8217026a1f2401c887f0c520a24418829b0a7e028c215810106ba034426f8997098a2d1457e868304fe003c16040398c1601e40dc807c806f0e2c013800100162b6c3c7895f0e321e144c986dd0f0625bc0b285170c2e0c9420d80ab13e2182c14d87c90bfe180c1458bcb09be157434c80370072091c2e486470c8a044c18640018016009c000804300fe205c029806680ff010c11580430022182c41687b10002009c04e8093102a0e6c10b81350372020405e873e8087010c03f80010116002c2e1862d02b2009c2ad850f0c2e1c8c4b581d30b2e16743db408b8086017600580671921010e021805c8103041c215805f06b1017600080270a1e184c02e80e680ff010c002407d817a1df2002c00500510176005801100ba01d62e6804c80d3002c029c6170c3e0aa2027c10700be1dda023c0270016185c668878b0d521e0c4b7875d0a1e156c30f801109821674588825d1671010e00080338016187c30b82a9004d000600087cf008e12ac019804300021ec440c822b00ee19bc008862b0822002c013806f09fa140407588ce808f01f440b40338002327c3e740018956014c0238043002200cc00581f1000e013c0008128809f009c0e58501098214d4208800b0c2e004413988830f72213c037861d07361e0c081875d12de21a402a804f05fa162c034838309de063438d81b906b5013e00586170c3e004404386490b2e124425b802b0332013a034c42d073a125c2df4053808e014a027c31d009d014e005800503e1013e0ec823c808f12ac337801104e6002c021861f0c2e011c04281ff00a6153c2cb849117ad011e0238613000a1f4a023c0430956001433780270fba14543d687d900160044013872300de040c1cd8047042e04d43ea80ff03aa271a021c4ab000e002c03381db105a001c3f6800700220ac421e88c7082214d41038d2c806705d40f0401b81de02ba00bc07503b20b2a008c00b0022005c2e18059004e157c06d4011802e002c30b80270066006c01484370021006e00d80430066006c0278029086e25f2027c01b009e00cc1d1404f8036002c03380d88067013c306801b8a3e005c04080268033187c5858646802f005c3288019000a00cc00d80690016009c5b980b480ef19bc09a839b04f101ce33782b304fa080a00dc01b086e006601980170526006433780730fba10cc0a040738066006405a802700e61f3c0b0806903fa002a039c033003219bc00b8293028200cc00c802700d2002c337827d134e1e544b786170c3e106c21987dd03fe165c3228491013d01a600b897f086e00cc014406594da22f2021c60d105900ce21d80170c2610c43f1401b808a184c00b401983e2))) (q (q (ReplayFast.packedGroup 5 0x1efc41180c711cd010641183f711cd009e0c581930186090c579401f87ee2e1a004c01f004e0024579403f8cde104431580190be500f60d1895a801305dc0c58008802f115412189a510e9002606e80830262271c00b40018012000201dc7e9000100e60c38000806f05fc00040338a060002017c525000100b63ac8000805715c400040278aea0002011c52f000100861bb8000803f122c000401d89ca000200cc581000100463088000801f1824000400b86de0002003c5330001001630780008007044401e4001801e000c00082ed0002002c0028027087610e43f687ad0fba07140378bb50f9d000e001800718a10016002802100010016002800f800210ec3ec4005800a001e21d8000800b0bdc005800f004e004410b800500021f8c3d687ed0032140430987cf0fa60ac407c8163000e0a2406540078562085c3ea80ff003a015c003401d84de085c1e382f103be1cdc105817d0ef1003e17b8011042e0004005800f00321f3c13782b101f2058c3a1819d003e05cc3bc40198fda004401385170032028c05f80ff161e1f4a00cc00b0c2e1eb40088217004e184c3e98ce902061f54188858b014a001a007c0050fc5001e0038151020203744fa400782ce02a44fa40058836000e59a8001804e006428b80050002001c0228135113e1efc00580110fc6007401788e90e461e0c3c787850f161d744af86dd13261aa401588e708b22b2c007815708aa008c0b2871918522f2c67a86030a7e000c34c86d50059008e42d81b90bc6008a017c2170cda065c0b483de803b009c00c8517000a00040038045026a227c3df800b10ea007447487230506040c22a84f9159619bc22c401d808a04d40cb82828033001c00088230032004400e4023808a085c083805f114100760aa80448033000400388230fc600bc005802311d2001402281350022085c44f87bf0c2e009c43a801d10b60274081892509561c8c21e879505ba13f428088bd12de0bf400c401d8002001c411802f004623a40228005026a002c03980591596115400e402f800e000401188e9000a0114008821705221162011c0050002001c0228011042e0132003c00b0436001c011800104d200ae0028135002219bc1194007804601c40058027000e145c391878312de001409a80110c2e0004141826900f618ac337803b05fa2bfc0434023806601c2003c00b0436001c00281350022085c011802b09561dac14888128057002c0038005026a00440118027000201ac28787230f0625bc01580b1102500ae003800b000a04d40088217004602bc0aa8527109a05b42198854800f001409a8011042e00ac25580070cde) (ReplayFast.packedGroup 4 0x16744b489eb07fe1e544b78645092212da001c01b00060014411401b826a0c9400d80050162208a015c023007d000e0058619026a00ac25585070ac6036c49180030c4a001443a402b810a1044337807b097d001e00582b1000e0214148866f04fa00ac0a7834a804f002c42d887507f6287a00dc217000e09bc01b82b10386312c0cc8a990035005e18881771391002e0078011000a002c00b8045166a00f44b340178016008409340098012005c141400b800a05ec00e800b00420014013807111d1009e461802f000a147c438802708ce023c21b83c1128e1e143e787a10faa21ec0168b4912be0c4411c87eb128209da013c02f000a010c411866f007e10444a089270f36011c1e0400b800a002c0bd401f800a05ea005c00b003b0014085400b804204d4461800b003a147c00280710092090c1418b86803b00bc00280490c2e23a442d88230c3e0a0c00b879512de2212005c0050092009c03888c3005e04d400280490016090c058801f086e1fac33788d0801704940bb8311005e00746318859001610241f7401d82ee0072013c1770622230c09a800511d2216c00480410cde2722004c12502ee0c44004858b15e6009c005840900c100860028b34803b00bc4e5887b005a0c9c3af8021003a00e40f28d5c808f11544674043913e)) (q (ReplayFast.packedGroup 3 0xc000800b0a0e29e2001c0010c3e00140108269082219bc01183c10f2a25bc004800b0cde186c25a849113f62e142f8400180160014010800308aa119c3f1885b015a000447380430a0e036c5818563051200d2000c023004219bc20884bf13f62f4c202803b0001000e0088002801301ec4fd80328007000c003c7ed000a2dfa001c0210006069c003851f07ee00243f58437000a0102004c135064a10443378009048612fa004c66f000a04d400b8026800f04d428f8007064a02c2003c02b000a04d419288e716921e1449e800880070084192851f0036000c1218b870016186409a80970c3e001c25585070ac6) (q (ReplayFast.packedGroup 2 0x18643ec87ad0052141c0188a3b0f061d743c7895f0f0a24f45f18509001212c43744009801612c439386d3198606ac15389ed016e33e40db40038002001c0028063002a003402285e9002616f408580030286006401184110f49001e00087d7000a073a001c01f0003007400780070022000401080248003) (ReplayFast.packedGroup 0 0x88001000e001400a800d008a17a400184330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457980 : (runProg 6 (evenMask 217) (s2457980,get4 s2457980 0) p2457980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h75 h91 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2457980 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1112,Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z341 7),Z4064,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,Z2371,Z3321⟩,⟨⟨Z701,Z4160,Z701,Z701⟩,Z1556,(R u60 Z2649 60),Z3589⟩,⟨Z904,Z1763,Z2792,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),Z2126,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z396 1),Z4086,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u122 Z1330 122),Z2435,Z3385⟩,⟨Z770,Z1594,(R u60 Z2667 60),Z3651⟩,⟨(R u91 Z958 91),Z1867,Z2824,Z3879⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,Z1184,(R u37 Z2278 37),Z3211⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,Z1473,(R u57 Z2490 57),Z3452⟩,⟨(R u1 Z814 1),Z1649,(R u37 Z2710 37),Z3742⟩,⟨Z1017,(R u101 Z1895 101),Z2858,Z3925⟩⟩,⟨⟨⟨Z293,Z4029,Z293,Z293⟩,Z1206,Z2343,Z3294⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4133,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1535,(R Z2566 u58 58),Z3519⟩,⟨Z877,Z1726,Z2767,Z3810⟩,⟨Z1064,(R u101 Z1935 101),Z2889,(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1123,Z2048,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z360,Z4069,Z360,Z360⟩,(R u57 Z1242 57),Z2376,Z3327⟩,⟨⟨(R u7 Z707 7),Z4167,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1568,Z2654,Z3610⟩,⟨Z914,(R Z1814 u67 67),Z2796,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,(R u91 (R u75 Z1384 75) 91),(R u44 Z2448 44),Z3397⟩,⟨Z776,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2679,Z3666⟩,⟨Z971,(R u37 Z1873 37),Z2833,Z3883⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4015,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1191,(R u37 Z2291 37),(R Z3234 u64 64)⟩,⟨⟨Z557,Z4113,Z557,Z557⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2503 57),Z3471⟩,⟨(R u1 Z830 1),Z1656,(R u101 Z2736 101),Z3754⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2863,Z3935⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4050,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1213,Z2349,Z3304⟩,⟨⟨(R Z673 u30 30),Z4138,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1539,Z2607,Z3531⟩,⟨Z881,Z1734,Z2772,Z3821⟩,⟨Z1076,(R u101 Z1939 101),Z2906,(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1127,Z2054,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2382,Z3336⟩,⟨(R u7 Z720 7),(R u91 Z1580 91),Z2659,Z3616⟩,⟨(R Z938 u27 27),Z1830,Z2801,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2235 44) 60),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z456,Z4096,Z456,Z456⟩,(R u91 Z1425 91),Z2475,Z3434⟩,⟨Z798,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2686,Z3691⟩,⟨(R Z994 u28 28),(R u37 Z1880 37),Z2839,Z3899⟩⟩,⟨⟨⟨Z264,Z4020,Z264,Z264⟩,Z1196,(R u101 Z2317 101),Z3257⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1527,Z2548,Z3500⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1666 1) 37),Z2754,Z3773⟩,⟨Z1038,(R u37 Z1908 37),(R Z2880 u64 64),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4054,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2359,(R Z3311 u124 124)⟩,⟨⟨Z680,Z4149,Z680,Z680⟩,Z1543,Z2627,Z3547⟩,⟨Z887,Z1751,Z2780,Z3826⟩,⟨Z1089,(R u37 (R u7 Z1971 7) 37),Z2910,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),(R Z2086 u43 43),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z370 71),Z4079,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3352⟩,⟨Z761,(R u91 Z1586 91),Z2663,Z3632⟩,⟨(R u91 Z948 91),Z1856,Z2807,Z3875⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,(R u71 Z1174 71),(R u60 (R u44 Z2240 44) 60),(R u122 Z3195 122)⟩,⟨⟨Z462,Z4102,Z462,Z462⟩,(R Z1469 u30 30),(R Z2484 u108 108),Z3443⟩,⟨(R (R Z805 u76 76) u79 79),Z1637,(R Z2699 u124 124),Z3708⟩,⟨Z1006,(R u101 Z1889 101),Z2853,Z3909⟩⟩,⟨⟨⟨Z286,Z4024,Z286,Z286⟩,Z1201,Z2335,(R Z3262 u123 123)⟩,⟨⟨(R Z621 u5 5),Z4125,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1531,Z2560,Z3509⟩,⟨Z869,(R u101 (R u65 Z1692 65) 101),Z2762,Z3780⟩,⟨Z1051,(R u37 Z1913 37),(R Z2885 u64 64),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4059,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1224,Z2367,(R Z3316 u124 124)⟩,⟨⟨Z688,Z4154,Z688,Z688⟩,Z1550,(R Z2645 u123 123),Z3566⟩,⟨Z897,Z1756,Z2786,Z3830⟩,⟨Z1106,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1115,Z2028,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z342 7),Z4065,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1229,Z2373,Z3322⟩,⟨⟨Z702,Z4161,Z702,Z702⟩,Z1557,Z2650,Z3591⟩,⟨Z907,Z1765,Z2793,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1146 7),(R u44 Z2130 44),(R u57 Z3111 57)⟩,⟨⟨Z440,Z4089,Z440,Z440⟩,(R Z1335 u89 89),(R u44 Z2436 44),Z3386⟩,⟨Z772,(R u91 Z1597 91),Z2674,Z3661⟩,⟨(R u91 Z961 91),(R Z1868 u108 108),Z2829,Z3880⟩⟩,⟨⟨⟨Z180,Z4011,Z180,Z180⟩,Z1186,(R u37 Z2281 37),Z3231⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4109,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,Z1487,(R u57 Z2493 57),Z3456⟩,⟨(R u1 Z817 1),Z1653,(R u37 Z2716 37),Z3746⟩,⟨Z1018,(R u101 Z1898 101),Z2859,Z3927⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4030,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1209,Z2345,Z3298⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,Z1536,(R Z2567 u58 58),Z3521⟩,⟨Z878,Z1728,Z2768,Z3816⟩,⟨Z1067,(R u101 Z1936 101),Z2894,(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3976,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1124,Z2049,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z362 71),Z4070,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1244 57),Z2378,Z3328⟩,⟨(R u7 Z713 7),Z1569,(R u60 Z2655 60),Z3613⟩,⟨Z915,Z1818,Z2798,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),(R (R Z2165 u105 105) u108 108),(R u57 Z3123 57)⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2450,Z3412⟩,⟨Z777,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2680,Z3668⟩,⟨Z977,(R u37 Z1875 37),Z2834,Z3886⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4016,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1193,Z2299,(R Z3235 u64 64)⟩,⟨⟨(R u44 Z559 44),Z4114,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1497 u125 125),Z2511,Z3472⟩,⟨(R u65 Z840 65),Z1657,(R u101 Z2742 101),Z3756⟩,⟨Z1022,Z1905,Z2865,Z3937⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4051,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1215,Z2351,Z3305⟩,⟨⟨(R Z675 u30 30),Z4139,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1540,Z2615,Z3534⟩,⟨Z882,Z1735,Z2773,Z3823⟩,⟨Z1080,(R u101 Z1940 101),Z2907,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,Z2055,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1288,Z2392,Z3337⟩,⟨(R u7 Z725 7),Z1581,Z2660,Z3617⟩,⟨(R Z943 u27 27),Z1831,Z2804,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4001,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2237 44) 60),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z457,Z4099,Z457,Z457⟩,Z1431,Z2476,Z3437⟩,⟨Z799,Z1634,Z2689,Z3696⟩,⟨(R Z995 u28 28),(R u37 Z1882 37),Z2841,Z3901⟩⟩,⟨⟨⟨Z267,Z4021,Z267,Z267⟩,Z1197,(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z602,Z4121,Z602,Z602⟩,Z1528,Z2553,Z3501⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),Z2755,Z3774⟩,⟨(R Z1044 u5 5),(R u37 Z1910 37),(R Z2881 u64 64),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1221,Z2362,(R Z3312 u124 124)⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,Z1544,(R (R Z2641 u113 113) u123 123),Z3551⟩,⟨Z891,Z1752,Z2781,Z3827⟩,⟨(R Z1098 u30 30),(R u37 (R u7 Z1973 7) 37),Z2911,Z3961⟩⟩⟩,⟨⟨⟨⟨Z61,Z3986,Z61,Z61⟩,(R u7 Z1137 7),Z2117,(R u57 Z3010 57)⟩,⟨⟨Z386,Z4080,Z386,Z386⟩,(R (R Z1312 u28 28) u58 58),(R u107 Z2414 107),Z3375⟩,⟨Z764,Z1588,(R u60 Z2664 60),Z3635⟩,⟨Z950,Z1857,Z2808,Z3876⟩⟩,⟨⟨⟨Z158,Z4005,Z158,Z158⟩,(R u71 Z1175 71),(R u60 (R u44 Z2242 44) 60),(R u122 Z3201 122)⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,(R Z1470 u30 30),Z2485,Z3445⟩,⟨(R (R Z806 u76 76) u79 79),Z1642,Z2700,Z3710⟩,⟨Z1011,(R u101 Z1890 101),Z2855,Z3912⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,Z1202,Z2336,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z625 u5 5),Z4128,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1532,(R Z2562 u58 58),Z3512⟩,⟨Z871,(R u101 (R u65 Z1698 65) 101),Z2764,Z3783⟩,⟨Z1054,(R u101 Z1932 101),Z2886,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4060,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1225,Z2368,Z3317⟩,⟨⟨Z689,Z4156,Z689,Z689⟩,Z1551,(R (R Z2646 u113 113) u123 123),Z3568⟩,⟨Z901,Z1757,Z2788,Z3833⟩,⟨Z1108,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1119,Z2031,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z343 7),Z4066,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1231,Z2374,Z3324⟩,⟨⟨Z703,Z4163,Z703,Z703⟩,Z1562,Z2651,Z3593⟩,⟨Z908,(R Z1787 u43 43),Z2794,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),(R u44 Z2132 44),(R u57 Z3112 57)⟩,⟨⟨Z443,Z4090,Z443,Z443⟩,(R u91 Z1372 91),Z2444,Z3388⟩,⟨Z774,Z1606,Z2676,Z3663⟩,⟨(R Z966 u67 67),(R Z1869 u108 108),Z2830,Z3881⟩⟩,⟨⟨⟨Z183,Z4012,Z183,Z183⟩,Z1187,(R u37 Z2285 37),(R Z3232 u64 64)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4110,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R Z1494 u89 89),(R u57 Z2497 57),Z3458⟩,⟨(R u1 Z819 1),Z1654,Z2722,Z3752⟩,⟨Z1019,(R u101 Z1899 101),Z2860,Z3929⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4032,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1210,Z2346,Z3299⟩,⟨⟨Z653,Z4135,Z653,Z653⟩,Z1537,(R Z2590 u113 113),Z3524⟩,⟨Z879,Z1729,Z2770,Z3817⟩,⟨(R Z1072 u69 69),(R u101 Z1937 101),Z2896,(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1125,Z2051,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z364 71),Z4072,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1245 57),Z2380,Z3333⟩,⟨(R u7 Z714 7),(R Z1574 u27 27),(R u60 Z2656 60),Z3614⟩,⟨Z917,(R u44 Z1820 44),Z2799,Z3863⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u71 Z1163 71),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3158⟩,⟨⟨Z453,Z4094,Z453,Z453⟩,(R u91 Z1421 91),Z2463,Z3420⟩,⟨Z778,(R (R Z1630 u30 30) u64 64),Z2683,Z3670⟩,⟨(R Z991 u28 28),(R u37 Z1876 37),Z2836,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,Z1194,(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨⟨(R u44 Z564 44),Z4115,(R u44 Z564 44),(R u44 Z564 44)⟩,(R (R Z1498 u89 89) u125 125),Z2541,Z3488⟩,⟨(R u65 Z843 65),Z1658,(R (R Z2748 u113 113) u125 125),Z3757⟩,⟨Z1023,(R u37 Z1906 37),Z2866,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4052,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1217,Z2356,Z3306⟩,⟨⟨(R Z676 u30 30),Z4147,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1541,Z2616,Z3545⟩,⟨Z883,Z1749,Z2776,Z3824⟩,⟨Z1083,Z1957,Z2908,(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,Z2056,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R u71 Z368 71),Z4077,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1296,(R Z2404 u43 43),Z3339⟩,⟨Z758,Z1583,(R u60 Z2661 60),Z3619⟩,⟨(R u91 Z945 91),Z1845,Z2805,Z3873⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u71 Z1171 71),(R u44 Z2238 44),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,(R (R Z1446 u76 76) u124 124),(R Z2482 u108 108),Z3439⟩,⟨Z800,Z1635,Z2692,Z3701⟩,⟨(R Z996 u28 28),(R u37 Z1885 37),Z2843,Z3903⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4022,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1199,Z2329,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,Z1529,Z2554,Z3505⟩,⟨Z866,(R u37 (R u1 Z1677 1) 37),Z2758,Z3776⟩,⟨(R Z1046 u5 5),(R u37 Z1911 37),(R Z2883 u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4056,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1222,Z2365,(R Z3313 u124 124)⟩,⟨⟨Z685,Z4152,Z685,Z685⟩,Z1545,(R (R Z2642 u113 113) u123 123),Z3563⟩,⟨Z892,Z1753,Z2783,Z3828⟩,⟨(R Z1100 u30 30),(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),(R u44 Z2119 44),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4083,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1313 u30 30) u58 58),(R u107 Z2420 107),Z3382⟩,⟨Z768,(R u91 Z1590 91),(R u60 Z2665 60),Z3644⟩,⟨(R u91 Z952 91),(R Z1865 u108 108),Z2811,Z3877⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,Z1177,(R u60 (R u44 Z2243 44) 60),(R u122 Z3203 122)⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,(R Z1471 u30 30),(R Z2486 u108 108),Z3446⟩,⟨(R (R Z809 u76 76) u79 79),Z1644,(R u37 Z2703 37),Z3713⟩,⟨Z1014,(R u101 Z1891 101),Z2856,Z3915⟩⟩,⟨⟨⟨Z289,Z4027,Z289,Z289⟩,Z1203,Z2339,Z3292⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1533,(R Z2563 u58 58),Z3515⟩,⟨Z873,Z1712,Z2765,Z3784⟩,⟨Z1056,(R u101 Z1933 101),Z2887,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4061,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1226,Z2369,Z3318⟩,⟨⟨Z699,Z4157,Z699,Z699⟩,Z1553,Z2647,Z3569⟩,⟨Z902,Z1758,Z2790,Z3835⟩,⟨Z1109,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1120,Z2033,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,Z2375,Z3325⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,Z1563,(R u60 Z2652 60),Z3596⟩,⟨Z909,(R u107 Z1799 107),Z2795,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1149 7),Z2135,(R u57 Z3117 57)⟩,⟨⟨Z446,Z4091,Z446,Z446⟩,(R u91 (R u75 Z1373 75) 91),(R u44 Z2446 44),Z3390⟩,⟨Z775,Z1614,Z2677,Z3665⟩,⟨Z970,(R Z1870 u108 108),Z2832,Z3882⟩⟩,⟨⟨⟨Z186,Z4013,Z186,Z186⟩,Z1189,(R u37 Z2287 37),(R Z3233 u64 64)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4112,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R (R Z1495 u89 89) u125 125),(R u57 Z2499 57),Z3469⟩,⟨(R u1 Z821 1),Z1655,(R u101 Z2729 101),Z3753⟩,⟨Z1020,(R u101 Z1901 101),Z2862,Z3931⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4033,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1212,Z2348,Z3300⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1538,Z2594,Z3525⟩,⟨Z880,Z1732,Z2771,Z3820⟩,⟨(R Z1075 u69 69),(R u101 Z1938 101),Z2897,(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1126,Z2053,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z365 71),Z4073,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2381,Z3335⟩,⟨(R u7 Z719 7),(R Z1579 u27 27),(R u60 Z2658 60),Z3615⟩,⟨Z924,(R u44 Z1829 44),Z2800,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),(R u44 Z2234 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z454,Z4095,Z454,Z454⟩,(R u91 Z1422 91),Z2469,Z3433⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),Z2685,Z3689⟩,⟨(R Z992 u28 28),(R u37 Z1879 37),Z2837,Z3897⟩⟩,⟨⟨⟨Z261,Z4019,Z261,Z261⟩,Z1195,(R u101 Z2311 101),Z3247⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4118,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2545,Z3491⟩,⟨(R u65 Z849 65),Z1659,Z2753,Z3763⟩,⟨Z1025,(R u37 Z1907 37),Z2872,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4053,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1219,Z2358,Z3310⟩,⟨⟨(R Z678 u30 30),Z4148,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1542,Z2618,Z3546⟩,⟨Z884,Z1750,Z2778,Z3825⟩,⟨Z1088,(R u37 (R u7 Z1962 7) 37),Z2909,(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1132 7),Z2057,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z369 71),Z4078,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2409 107),Z3341⟩,⟨Z759,(R u91 Z1584 91),(R u60 Z2662 60),Z3620⟩,⟨Z947,Z1848,Z2806,Z3874⟩⟩,⟨⟨⟨Z153,Z4003,Z153,Z153⟩,(R u71 Z1172 71),(R u60 (R u44 Z2239 44) 60),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4101,Z460,Z460⟩,Z1447,(R Z2483 u108 108),Z3441⟩,⟨Z804,Z1636,(R Z2697 u124 124),Z3706⟩,⟨Z1002,(R u37 (R Z1888 u5 5) 37),Z2850,Z3907⟩⟩,⟨⟨⟨Z285,Z4023,Z285,Z285⟩,Z1200,Z2332,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,Z1530,Z2557,Z3506⟩,⟨Z868,(R u37 (R u1 Z1678 1) 37),Z2760,Z3778⟩,⟨Z1050,(R u37 Z1912 37),(R Z2884 u64 64),(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z334,Z4058,Z334,Z334⟩,Z1223,Z2366,(R Z3315 u124 124)⟩,⟨⟨Z687,Z4153,Z687,Z687⟩,Z1546,(R (R Z2644 u113 113) u123 123),Z3564⟩,⟨Z895,Z1754,Z2784,Z3829⟩,⟨(R Z1102 u30 30),(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),Z2124,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z395 1),Z4085,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2432 u79 79),Z3384⟩,⟨Z769,(R u91 Z1592 91),Z2666,Z3645⟩,⟨Z956,(R Z1866 u108 108),Z2815,Z3878⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,Z1182,Z2276,(R Z3208 u125 125)⟩,⟨⟨Z485,Z4107,Z485,Z485⟩,(R Z1472 u30 30),(R Z2487 u108 108),Z3449⟩,⟨Z811,Z1646,(R u37 Z2706 37),Z3733⟩,⟨Z1016,(R u101 Z1892 101),Z2857,Z3921⟩⟩,⟨⟨⟨Z290,Z4028,Z290,Z290⟩,Z1205,Z2341,Z3293⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4131,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1534,(R Z2565 u58 58),Z3517⟩,⟨Z875,Z1724,Z2766,Z3801⟩,⟨Z1058,(R u101 Z1934 101),Z2888,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4063,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1227,Z2370,Z3319⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,Z1555,Z2648,Z3570⟩,⟨Z903,Z1761,Z2791,Z3837⟩,⟨Z1110,Z2011,(R u57 Z2925 57),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457980 ok2457980)
