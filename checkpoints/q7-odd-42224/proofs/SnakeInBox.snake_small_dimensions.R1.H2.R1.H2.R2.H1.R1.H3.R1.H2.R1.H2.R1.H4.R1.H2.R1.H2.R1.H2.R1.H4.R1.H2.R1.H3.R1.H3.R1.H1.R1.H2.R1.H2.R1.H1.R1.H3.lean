import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2288878 : Store4 := (node (node (node (node (node (lf 286725) (lf 8560118009301034123428) (lf 51133398294557) (lf 17047224446)) (node (lf 2951695242168969035784) (lf 104465886920854) (lf 130857454854310) (lf 2951695242168969035784)) (node (lf 3246879172297385738248) (lf 1153027620231053472) (lf 141304359002337) (lf 3246879172297385738248)) (node (lf 123708011454621) (lf 1008921229322190992) (lf 1474567) (lf 123708011454621))) (node (node (lf 11074084997) (lf 1433647) (lf 69825498701911) (lf 139652204838996)) (node (lf 1220629) (lf 833265998702641304) (lf 140203773452463) (lf 1220629)) (node (lf 102815008792731) (lf 56630687899719) (lf 3178761) (lf 102815008792731)) (node (lf 1315073083908046852) (lf 4353854988144777773126) (lf 12886147096) (lf 1315073083908046852))) (node (node (lf 22541666164741) (lf 1450033) (lf 436900847076180048) (lf 22541666164741)) (node (lf 99516339626117) (lf 69823216705583) (lf 549504032302579762) (lf 99516339626117)) (node (lf 1302559) (lf 128107668971721) (lf 3178785) (lf 1302559)) (node (lf 56628540153895) (lf 5973401673) (lf 1474732) (lf 56628540153895))) (node (node (lf 95118293049477) (lf 1499191) (lf 811043) (lf 95118293049477)) (node (lf 118207768879251) (lf 140200551866543) (lf 8255135803) (lf 118207768879251)) (node (lf 14966579351) (lf 663631) (lf 3260747) (lf 14966579351)) (node (lf 26940786647049) (lf 119311441666201) (lf 14362771542) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 163830319898658) (lf 139103322218715) (lf 14362894422)) (node (lf 11879587985) (lf 3825655833) (lf 130857387475110) (lf 11879587985)) (node (lf 88520954929289) (lf 581699) (lf 141304291885280) (lf 88520954929289)) (node (lf 123708011454609) (lf 6107619411) (lf 1572871) (lf 123708011454609))) (node (node (lf 13221666949) (lf 4228243495) (lf 52232909938719) (lf 139653010145376)) (node (lf 46731190542357) (lf 4501284810151336165402) (lf 909361) (lf 46731190542357)) (node (lf 981871590655615122) (lf 127008023060679) (lf 3244303) (lf 981871590655615122)) (node (lf 99517413531813) (lf 122610110881943) (lf 11544002588) (lf 99517413531813))) (node (node (lf 79790579942186610048679940) (lf 106114751783085) (lf 436900846807679008) (lf 79790579942186610048679940)) (node (lf 7822230220957885309060) (lf 11732412989545260630046) (lf 1040503) (lf 7822230220957885309060)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 3162411) (lf 2080595991)) (node (lf 100616656707747) (lf 53332287332377) (lf 14228488276) (lf 100616656707747))) (node (node (lf 385055) (lf 2287648496959042666518) (lf 6644342821) (lf 385055)) (node (lf 118209782145171) (lf 9371810785588483047582) (lf 69827243532351) (lf 118209782145171)) (node (lf 53328528793625) (lf 1712335) (lf 3277149) (lf 53328528793625)) (node (lf 252227970163589128) (lf 1008925627905638600) (lf 17047126142) (lf 252227970163589128)))) (node (node (node (lf 1597603) (lf 129204227498147) (lf 123709890863261) (lf 17047249022)) (node (lf 1543675923) (lf 101717107974297) (lf 16040943787) (lf 1543675923)) (node (lf 7969822186296669536392) (lf 1630403) (lf 3219847) (lf 7969822186296669536392)) (node (lf 3615787041520735256611) (lf 51132995510293) (lf 14362001415) (lf 3615787041520735256611))) (node (node (lf 319495) (lf 12819243183) (lf 123710025195735) (lf 319495)) (node (lf 86321931657363) (lf 12752216234) (lf 1007735) (lf 86321931657363)) (node (lf 18143888236565) (lf 1646665) (lf 3277077) (lf 18143888236565)) (node (lf 810742502202319010) (lf 118761685827734) (lf 13087506460) (lf 810742502202319010))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 141302345490641) (lf 110511187370117)) (node (lf 47830433718291) (lf 140200686117051) (lf 8523800679) (lf 47830433718291)) (node (lf 6375858207) (lf 1925325) (lf 3244349) (lf 6375858207)) (node (lf 127005875314855) (lf 6510288969) (lf 12483723322) (lf 127005875314855))) (node (node (lf 927837191354318982) (lf 4353710855362368028694) (lf 61029808365639) (lf 927837191354318982)) (node (lf 1253401) (lf 141300197744825) (lf 572024230268092478) (lf 1253401)) (node (lf 53328528744465) (lf 1712209) (lf 3318163) (lf 53328528744465)) (node (lf 128104447402149) (lf 6376104027) (lf 13087719478) (lf 128104447402149)))) (node (node (node (lf 4630585349) (lf 96768634470564) (lf 8265136760400524181660) (lf 2064463)) (node (lf 10134659219) (lf 106115288703145) (lf 7449927727) (lf 10134659219)) (node (lf 32437673631771) (lf 5704818693) (lf 3285391) (lf 32437673631771)) (node (lf 93469629776035) (lf 414377900465750036) (lf 17046757502) (lf 93469629776035))) (node (node (lf 1368199) (lf 16040452267) (lf 140202833862815) (lf 1368199)) (node (lf 86321931657349) (lf 1564735) (lf 1007699) (lf 86321931657349)) (node (lf 990879889489084564) (lf 396360752573235208) (lf 3326231) (lf 990879889489084564)) (node (lf 30239321546787) (lf 5973401685) (lf 12080971816) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 3691405331) (lf 9445746397716005191840) (lf 110512261243017)) (node (lf 47832447049751) (lf 140200686117039) (lf 7986798647) (lf 47832447049751)) (node (lf 10671579287) (lf 1053962173398220994) (lf 3227975) (lf 10671579287)) (node (lf 8486322024707362447494) (lf 123709622509781) (lf 13423247432) (lf 8486322024707362447494))) (node (node (lf 5435957257) (lf 104465954168998) (lf 531481387455791142) (lf 5435957257)) (node (lf 31338296188951) (lf 141300197695649) (lf 140754603065534) (lf 31338296188951)) (node (lf 106113677910169) (lf 6510223377) (lf 3219847) (lf 106113677910169)) (node (lf 97318121808009) (lf 14967070875) (lf 16912957498) (lf 97318121808009))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123400) (lf 53332555767837) (lf 13423370312)) (node (lf 9731940489) (lf 1515577) (lf 1071984270166769830) (lf 9731940489)) (node (lf 3246879176145877778440) (lf 9445602264933327044768) (lf 141304359002305) (lf 3246879176145877778440)) (node (lf 106113677861009) (lf 5839167571) (lf 1474695) (lf 106113677861009))) (node (node (lf 10000375941) (lf 4228259887) (lf 53332690001951) (lf 16913186902)) (node (lf 46730922074131) (lf 1531963) (lf 1144045712696983758) (lf 46730922074131)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 3211529) (lf 102814874558611)) (node (lf 95119098552483) (lf 4353854988144777773078) (lf 116558433779736) (lf 95119098552483))) (node (node (lf 22541666230281) (lf 3288719401) (lf 3579091739248066953248) (lf 22541666230281)) (node (lf 7822122132367603810436) (lf 69823216705567) (lf 2072789) (lf 7822122132367603810436)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 3309861) (lf 2214846487)) (node (lf 56628540137507) (lf 5973401625) (lf 12215222326) (lf 56628540137507))) (node (node (lf 112711552966797) (lf 34638441930775) (lf 6913024035) (lf 112711552966797)) (node (lf 100615985504407) (lf 140200551866527) (lf 17181941980) (lf 100615985504407)) (node (lf 1318945) (lf 647239) (lf 3342667) (lf 1318945)) (node (lf 2066251531580122365960) (lf 123709622493337) (lf 15033860192) (lf 2066251531580122365960)))) (node (node (node (lf 1335431) (lf 163831125229611) (lf 123709890977949) (lf 15033172035)) (node (lf 14027071633) (lf 3825541145) (lf 128108608430249) (lf 14027071633)) (node (lf 119307817394327) (lf 680003) (lf 141304291655872) (lf 119307817394327)) (node (lf 1335331) (lf 5839151123) (lf 13422362631) (lf 1335331))) (node (node (lf 13221798021) (lf 7449468967) (lf 69825364418591) (lf 16913317990)) (node (lf 46730922074117) (lf 4501275802401721630746) (lf 7449747505) (lf 46730922074117)) (node (lf 981886983952629915) (lf 7896134315035445444742) (lf 3260687) (lf 981886983952629915)) (node (lf 95119098552453) (lf 122609976533143) (lf 12080873500) (lf 95119098552453))) (node (node (lf 79791760605864921497911300) (lf 106114751783081) (lf 436899747296051232) (lf 79791760605864921497911300)) (node (lf 1237015) (lf 106115691405495) (lf 974951) (lf 1237015)) (node (lf 6375596059) (lf 181425459019842) (lf 3244331) (lf 6375596059)) (node (lf 127004935774371) (lf 5973385289) (lf 2064556) (lf 127004935774371))) (node (node (lf 9961593105864873607174) (lf 4353710855362368127014) (lf 565285) (lf 9961593105864873607174)) (node (lf 118209782210711) (lf 9371806279240076607646) (lf 572024230805094494) (lf 118209782210711)) (node (lf 18143888220177) (lf 1695943) (lf 3211615) (lf 18143888220177)) (node (lf 252227970163572744) (lf 977398781112287384) (lf 102266795671606) (lf 252227970163572744)))) (node (node (node (lf 873787397950718084) (lf 129205167038635) (lf 139103322218653) (lf 116561655005256)) (node (lf 1812111379) (lf 106115288719529) (lf 15973834922) (lf 1812111379)) (node (lf 7969822190145161576584) (lf 1613893) (lf 3227907) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 414379549934633028) (lf 14362402902) (lf 11208532131))) (node (node (lf 581639) (lf 16040468655) (lf 140202833862875) (lf 581639)) (node (lf 99516071190675) (lf 12752216218) (lf 974931) (lf 99516071190675)) (node (lf 51131384569883) (lf 44535120453701) (lf 3211543) (lf 51131384569883)) (node (lf 810740302977712260) (lf 122060220711062) (lf 13892812828) (lf 810740302977712260))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 141302345474265) (lf 92919001391241)) (node (lf 30238650343447) (lf 106115691372719) (lf 8523800663) (lf 30238650343447)) (node (lf 3468267126628559306774) (lf 1794243) (lf 3277119) (lf 3468267126628559306774)) (node (lf 127005875298467) (lf 53332287234073) (lf 1573044) (lf 127005875298467))) (node (node (lf 1187857) (lf 105015777091735) (lf 61029808136231) (lf 1187857)) (node (lf 18143619768341) (lf 141300197744817) (lf 572022031244836926) (lf 18143619768341)) (node (lf 10625473221738958618640) (lf 6510223433) (lf 3285391) (lf 10625473221738958618640)) (node (lf 101716705222823) (lf 6376087579) (lf 16912924726) (lf 101716705222823)))) (node (node (node (lf 4630683653) (lf 96768634470540) (lf 1826911) (lf 2064591)) (node (lf 10403094675) (lf 106115288703129) (lf 8523735087) (lf 10403094675)) (node (lf 50031738724379) (lf 117111478853765) (lf 3293443) (lf 50031738724379)) (node (lf 1351717) (lf 414379549934518292) (lf 85772107743256) (lf 1351717))) (node (node (lf 1630343) (lf 12819226791) (lf 140202699612319) (lf 1630343)) (node (lf 99516339658901) (lf 34638576148527) (lf 1007667) (lf 99516339658901)) (node (lf 990879889489084556) (lf 396360752573218824) (lf 3195163) (lf 990879889489084556)) (node (lf 56627600613411) (lf 48934106603545) (lf 102265856147496) (lf 56627600613411))) (node (node (lf 1155085) (lf 3959840803) (lf 9445746397716005126304) (lf 1155085)) (node (lf 84023517438318590189256710) (lf 140200686117023) (lf 7986667575) (lf 84023517438318590189256710)) (node (lf 12819095707) (lf 14027432133) (lf 3342663) (lf 12819095707)) (node (lf 1384489) (lf 119311441764505) (lf 1474639) (lf 1384489))) (node (node (lf 3288604689) (lf 104465954168982) (lf 531485236082032678) (lf 3288604689)) (node (lf 18143619751945) (lf 869299194036617376) (lf 140754602934462) (lf 18143619751945)) (node (lf 123708011454623) (lf 12396644407632502259728) (lf 10470088732) (lf 123708011454623)) (node (lf 128104984289445) (lf 1810525) (lf 14228652116) (lf 128104984289445))))) (node (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 1567305453124927516) (lf 14228676692)) (node (lf 10805715085) (lf 31339772715033) (lf 127558852591782) (lf 10805715085)) (node (lf 3246879176145877762056) (lf 1153027619828400288) (lf 141304358772929) (lf 3246879176145877762056)) (node (lf 123705863905425) (lf 6107603027) (lf 12214255623) (lf 123705863905425))) (node (node (lf 11074117765) (lf 4228243499) (lf 69825498701855) (lf 139652339056726)) (node (lf 46731190509587) (lf 4501284810151336230954) (lf 1076488969238724782) (lf 46731190509587)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 3162383) (lf 120409073885339)) (node (lf 99517145063587) (lf 4353827965996922093590) (lf 123155503644696) (lf 99517145063587))) (node (node (lf 40133852274697) (lf 3288670225) (lf 436900847076180000) (lf 40133852274697)) (node (lf 7822230220957885309074) (lf 69823216672815) (lf 2072757) (lf 7822230220957885309074)) (node (lf 4228128799) (lf 8560226109437932765320) (lf 3211559) (lf 4228128799)) (node (lf 56628540203047) (lf 53332287332425) (lf 12483657786) (lf 56628540203047))) (node (node (lf 253969) (lf 34638307680279) (lf 811077) (lf 253969)) (node (lf 118208171548823) (lf 140200551833775) (lf 2089087) (lf 118208171548823)) (node (lf 18144022470681) (lf 778319) (lf 3211601) (lf 18144022470681)) (node (lf 252227970163589156) (lf 119311307448473) (lf 15436513382) (lf 252227970163589156)))) (node (node (node (lf 1335443) (lf 102816082665643) (lf 139103053766813) (lf 2064451)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 15638249672) (lf 7674638256168252833928)) (node (lf 6789122479188201341064) (lf 811075) (lf 3162371) (lf 6789122479188201341064)) (node (lf 2617548835) (lf 1744981) (lf 13422878792) (lf 2617548835))) (node (node (lf 73735) (lf 7449600047) (lf 105784551419033653416149022) (lf 17047715966)) (node (lf 46731190509573) (lf 4501284809600976371738) (lf 663601) (lf 46731190509573)) (node (lf 981886983952621714) (lf 8486430125394151096454) (lf 3293455) (lf 981886983952621714)) (node (lf 99517145063557) (lf 122060287959238) (lf 100066027552796) (lf 99517145063557))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 141302345490653) (lf 92918464454789)) (node (lf 17044108140563) (lf 106115691405487) (lf 974935) (lf 17044108140563)) (node (lf 4228112407) (lf 1679555) (lf 3309867) (lf 4228112407)) (node (lf 100617059377319) (lf 48933972287513) (lf 17047060606) (lf 100617059377319))) (node (node (lf 1302673) (lf 4353710855362368126998) (lf 6577225764) (lf 1302673)) (node (lf 6715326495144419672198) (lf 106115691389105) (lf 572024230805094462) (lf 6715326495144419672198)) (node (lf 53328528777241) (lf 1827023) (lf 3244383) (lf 53328528777241)) (node (lf 97318121824421) (lf 1008925627771322520) (lf 12886392886) (lf 97318121824421)))) (node (node (node (lf 1409359877) (lf 1053944578930204834) (lf 139103053652125) (lf 16913072200)) (node (lf 3422724115) (lf 106115288719513) (lf 1957999) (lf 3422724115)) (node (lf 7969822190145161560200) (lf 5704851525) (lf 3252619) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 414379549934632980) (lf 2064391) (lf 11476967587))) (node (node (lf 1122439) (lf 11745452199) (lf 140202833862871) (lf 1122439)) (node (lf 117108257235091) (lf 12550750362) (lf 974899) (lf 117108257235091)) (node (lf 3394345040695296950284) (lf 396360752573235268) (lf 3227927) (lf 3394345040695296950284)) (node (lf 810742502202318980) (lf 1777753) (lf 117658213859356) (lf 810742502202318980))) (node (node (lf 110511187435657) (lf 3959873587) (lf 141302345441489) (lf 110511187435657)) (node (lf 47832447000599) (lf 106115691372703) (lf 8523800631) (lf 47832447000599)) (node (lf 10805829783) (lf 1925315) (lf 3350935) (lf 10805829783)) (node (lf 127005875364007) (lf 6510288921) (lf 1474627) (lf 127005875364007))) (node (node (lf 2214731785) (lf 105015642742935) (lf 531485236082262086) (lf 2214731785)) (node (lf 13745439023113) (lf 141300197744801) (lf 140203773386943) (lf 13745439023113)) (node (lf 10625756950164884652048) (lf 53331750363153) (lf 3252619) (lf 10625756950164884652048)) (node (lf 97318121824393) (lf 4501428942933745877018) (lf 116560715481146) (lf 97318121824393)))) (node (node (node (lf 4630814725) (lf 95119165653132) (lf 53332690034775) (lf 117661971955796)) (node (lf 10403111059) (lf 101716973658265) (lf 140203773485287) (lf 10403111059)) (node (lf 10404224882845128286226) (lf 954875284410613892) (lf 3326211) (lf 10404224882845128286226)) (node (lf 2751766563) (lf 990910679573102740) (lf 12080840728) (lf 2751766563))) (node (node (lf 1122313) (lf 16040583343) (lf 8265145767599913156766) (lf 1122313)) (node (lf 99516071190661) (lf 34638576148511) (lf 811091) (lf 99516071190661)) (node (lf 990878240020267148) (lf 128107668906183) (lf 3244315) (lf 990878240020267148)) (node (lf 30239724216359) (lf 53332287348809) (lf 12886278184) (lf 30239724216359))) (node (node (lf 95117487743109) (lf 3959840787) (lf 9445746397715736690848) (lf 95117487743109)) (node (lf 84023517546408279781031942) (lf 105015911309487) (lf 8523833435) (lf 84023517546408279781031942)) (node (lf 14966579355) (lf 14832771277) (lf 3195211) (lf 14966579355)) (node (lf 26940786663461) (lf 123709622509769) (lf 1695924) (lf 26940786663461))) (node (node (lf 5436088337) (lf 101167352037526) (lf 131407143297191) (lf 5436088337)) (node (lf 31338296188949) (lf 1153027620231119024) (lf 1153061708313116862) (lf 31338296188949)) (node (lf 106113677893785) (lf 123709085524113) (lf 11274616839) (lf 106113677893785)) (node (lf 101716168319113) (lf 53332555817045) (lf 15033958496) (lf 101716168319113))))) (node (node (node (node (lf 1335429) (lf 1400875) (lf 1567303803656110108) (lf 14362001475)) (node (lf 14026940557) (lf 3825655849) (lf 1071984270166769830) (lf 14026940557)) (node (lf 88520954929301) (lf 565315) (lf 141304224555201) (lf 88520954929301)) (node (lf 123708011454617) (lf 5704933395) (lf 12214919222) (lf 123708011454617))) (node (node (lf 11074183301) (lf 7449468971) (lf 69825364451415) (lf 16913268832)) (node (lf 15944596496389) (lf 4501284810151336230938) (lf 1144045712696787118) (lf 15944596496389)) (node (lf 102815008776339) (lf 98531217821735768159698950) (lf 3211535) (lf 102815008776339)) (node (lf 99517413499043) (lf 4353854988144777674774) (lf 16912678936) (lf 99517413499043))) (node (node (lf 40134926082057) (lf 97318524526761) (lf 436900847076114464) (lf 40134926082057)) (node (lf 7822230220957683957892) (lf 69823216672799) (lf 1745077) (lf 7822230220957683957892)) (node (lf 6375612447) (lf 8560262138234951729288) (lf 3309863) (lf 6375612447)) (node (lf 88859811120685952352403462) (lf 6510288981) (lf 1597612) (lf 88859811120685952352403462))) (node (node (lf 385041) (lf 34638307581975) (lf 811045) (lf 385041)) (node (lf 118209782161559) (lf 140200551833759) (lf 69827243663423) (lf 118209782161559)) (node (lf 53328528793629) (lf 909391) (lf 3178845) (lf 53328528793629)) (node (lf 252224121671548936) (lf 123709622395033) (lf 2064564) (lf 252224121671548936)))) (node (node (node (lf 1597587) (lf 102815948431523) (lf 139103322218701) (lf 2064579)) (node (lf 1204243) (lf 101717107974313) (lf 15638003880) (lf 1204243)) (node (lf 7969822190145161576596) (lf 1614019) (lf 3195139) (lf 7969822190145161576596)) (node (lf 2886000675) (lf 46734814781461) (lf 14228185172) (lf 2886000675))) (node (node (lf 188423) (lf 11879702695) (lf 105785658223678075989245982) (lf 188423)) (node (lf 10182728842672787832836) (lf 104466155389082) (lf 7382630448) (lf 10182728842672787832836)) (node (lf 1286173) (lf 8486466157489704943750) (lf 3326223) (lf 1286173)) (node (lf 99517413499013) (lf 122060287959190) (lf 102265050841116) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 123710025212065) (lf 92919001325701)) (node (lf 30238247673875) (lf 106115691405471) (lf 974903) (lf 30238247673875)) (node (lf 6375596055) (lf 1794253) (lf 3178813) (lf 6375596055)) (node (lf 127005338443943) (lf 5973385241) (lf 12215287862) (lf 127005338443943))) (node (node (lf 1433745) (lf 4353683833214512447510) (lf 1892455) (lf 1433745)) (node (lf 7896026205551489900678) (lf 106115691389089) (lf 572024230804963390) (lf 7896026205551489900678)) (node (lf 53328528777233) (lf 1958095) (lf 3277151) (lf 53328528777233)) (node (lf 92919941079177) (lf 1794139) (lf 12214362166) (lf 92919941079177)))) (node (node (node (lf 2483101701) (lf 1053944579064422562) (lf 9298167940976811344076) (lf 15033172047)) (node (lf 1812127763) (lf 101717107875993) (lf 8523735143) (lf 1812127763)) (node (lf 1269787) (lf 46734143692805) (lf 3260675) (lf 1269787)) (node (lf 11476983971) (lf 396363501956268052) (lf 2064519) (lf 11476983971))) (node (node (lf 1237127) (lf 12819226795) (lf 123710025162911) (lf 1237127)) (node (lf 99516339626131) (lf 21206900764) (lf 1007715) (lf 99516339626131)) (node (lf 720662262378037388) (lf 396356904081195016) (lf 3277079) (lf 720662262378037388)) (node (lf 1368103) (lf 53332287348821) (lf 16912711708) (lf 1368103))) (node (node (lf 110512261177481) (lf 3691405347) (lf 9445746397716005191888) (lf 110512261177481)) (node (lf 47832446984211) (lf 140200686117047) (lf 7986798679) (lf 47832446984211)) (node (lf 12819112095) (lf 1925339) (lf 3211591) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 5973286937) (lf 1597620) (lf 8486285992611741450374))) (node (node (lf 3288473609) (lf 855785096552431766) (lf 531485236082262054) (lf 3288473609)) (node (lf 18143619768329) (lf 141300197695665) (lf 140754603065566) (lf 18143619768329)) (node (lf 106113677910173) (lf 5436416017) (lf 3187075) (lf 106113677910173)) (node (lf 128104984289447) (lf 14967087323) (lf 117660227125306) (lf 128104984289447)))) (node (node (node (lf 10000343173) (lf 96768634421388) (lf 69825498701915) (lf 16913170516)) (node (lf 84672462880915) (lf 106115288604825) (lf 140203773485231) (lf 84672462880915)) (node (lf 10404368998033204142098) (lf 1630279) (lf 3350935) (lf 10404368998033204142098)) (node (lf 2751766533) (lf 1761367) (lf 102264782405656) (lf 2751766533))) (node (node (lf 22541129293829) (lf 8781505959783715651750) (lf 1843297) (lf 22541129293829)) (node (lf 117108257235077) (lf 69823216705591) (lf 679987) (lf 117108257235077)) (node (lf 990879889489035404) (lf 119310502125705) (lf 3277083) (lf 990879889489035404)) (node (lf 56628003282983) (lf 6510288983) (lf 16912810024) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 101167217803412) (lf 843875) (lf 95118293082253)) (node (lf 100615582834835) (lf 105015911309471) (lf 8523833403) (lf 100615582834835)) (node (lf 12819095703) (lf 14832738445) (lf 3244363) (lf 12819095703)) (node (lf 26940786663433) (lf 123709622509721) (lf 14228553812) (lf 26940786663433))) (node (node (lf 5436219409) (lf 855785096552431766) (lf 130857454854342) (lf 5436219409)) (node (lf 3246879176145877778452) (lf 1153027620231119008) (lf 140203706269886) (lf 3246879176145877778452)) (node (lf 106113677893777) (lf 1008921229322191048) (lf 1409159) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 53332555816989) (lf 2064576) (lf 6789194545579406164104))))))
set_option maxRecDepth 524288 in
private def p2288878 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11c0f54603850a041407f80430d1517c602081e689670f2421f828502da12ca2ebc3870729171e008800f001215d218bc317067516c6001854d0411166604b811f0c9e036a2c9c2bf09aa095414284a70b1e09aa2aec011001e1572259c0a9020a03fc02080430b26100c225839b06c20c1c2c784b304d5164e30586170c5216342c7c1bd03721a2a297c3630a5e0c9a2c6c4d504d5161e165829505f61bb435c457f849a0a7c17d404d809a0232157c24904a20aba2bdc46109810abe16782af00e1144601785108af3136c34040138b2e004a2bbc5870aed15d62c185748ae7163c30245718b2615ca2aec57b0ae115662cc855c8aab15fc2ac436b8b1a15521acc36b0ca90c4601d8310865f0dac197432b86d60caa196c36b06590c9e1b18326864b0d8c192432386c60c8a193c309064d0c96184832486470c24191401180220d62004c00906b1003e00783588027183c00945778be2004a2bac5d7002515ce30480128ae316c4009455d8c22004a2acc5c700251556301801286a70d4c00943118622004a1a6c34d00250c3e18780128a3b155428e45398aaa14e2035c57100d5000e2b880028a2f15cc28b45358aea14d22a4c5750ab114b62bc855c8a1f15e428745258aee1492294c5770a9101ae296806a8a4b1494035451b8a5201aa001c51b0005145e28b80028a3b1474001451185121442199c3bd06651a2e01786bc8d0b0ee4358465d85161a721a4c65d0691148601685208d030eec383463189b218c2028c3e500a119561888684894f0954340442f852619520e3c031038d10b61b2842e87030d94216404b805a012a024c02d00910c9e0198326864b00cc192432380660c8a1bdc36106f5037601780dc81b700bc06d436f86de1a2a1b4c36907010dfe1b4837e81db00dc07640ef806e03ba0ecc03903b1075e01c81d6894b0dbc25244a386de128a21ec36f094d0db61b6843c865f0c44197432b86220caa196c31106591ba63368505087213f4374845a8e1f0dc4257470d892e1c2e22f84768e13141421a84588e0f0e0c06a83a28d830ca4360452b8a5601aa343c0db00061a1c2994553870e1302164c5530591143e2878002866f0c5419b4705892e13b2381c30d09811c0624a84768dff106c27f46fd887e1422118c08904611bee074827a8df3048c15946f7841e0ac229ec2110331144e08f80030a2614f237ac41b07591bce075827a8de30a5413d435f86be086a334c2970cd11bbe01b803904ed1bb6071827a8dd71b7c1c945418a8201aa199c44106660e820b9c06b02e6150629285770a811ba61b88495095d120e0db84950905154e2a9806a8a5715cc29546e785420bea2d2c3c7079e169218ec30f06391b960b183008dc719b4038824906011b8610982b08dbf12f41c7846c8cd309ec13c80e30cd11b7606f810c8db7073413c40c7804e031a36cc3f7075918f624a863c8daf0b5416980708ca7094c32942e785ca0b9c03846d581ce044a259c4b307291b4e1c183a48da300f40f341e3807a078a367c3cb0d591b3610781988d97015c10146c9871210741d0450d8aee143400146c780b2080a362c0cf0201196e149865a8d87093417e45638532097a1a5c5630695196613e827b04761962360c059068d11fe194847e8d7f12e41ca46bd81a6033c31a46bb81aa136c13642af82420aba35cc251049201c2293c52700d51ade22f847482bb057409646b583a209e2359c40307291ac61c183948d3f03a413e455f8abe0d2a04ec09d0d3d1abe20183c48d5b11b425e8396878b0f14355c31507351aa6073827a8d4f0c4c1cd46a5879a011c08246a380c604fa350c10903fd15860e482788a330d2c28c85608a23095406780d3099e000c28785110a4e01ac15dc1bd057609aa34fc15902591a7602383d702011a6e109821c8d33039c13e469789b207041354695805e00c41374693838207920dac2cb056506c60d8800703691a460c18253053e0c0a2a9c52b0ae6154a347c0e5075d1a36071807080a3014418d83468d17022411980708d13125c21084b08d0f15e42874685865e122c19544f387060e8a278c33700f20cd2258c4f3096213c2341c4b5097613ba33ac24d0ce91a0626a82bf04d90b7e33e807102420b7c159467d841a19f233fc329076515762ae834a8cfb0b74158467b898a17fa33cc2e105c601c233bc2bf0c0119d60d181fe8ce7083c15a42cf859a0b3a338c20d059a0ac2337c42109dd19b616c82db00e119ae1018193040919a60e680708ccf083c10c466586520ec2331c1c904f9198616b84f88cbf004c32ec30f06220d1a167c2cf00e1196e0e68656846308c432cc15700e1195e16982768cab092c0e682028ca7092c038435b88be11b21a4c349068e0d6c18e465186521212327c5330a7715e429d464d849a06a414c81fe8c970f9405a81108c93100c1e3839a8c8f0a7414f85d28c0b181400945fd87060ee41cb45018a0217f22dec29b053a16f2322c4c50c87131c30f4641857e13ba31fc06b0696149c2bc855c8c7b106c275452180d6012c29285770a4118ee09082b28a5f156c28fc06b0a3e14ba31cc313072d085e10f821b032a085a31bc29905f918d6001806b0a1e15e429345158006144e28a85128c67000c1a585130aea157a1aac355002518c60e2849908ed18be1d184bf04d9) (q (ReplayFast.packedGroup 6 0x97c155828d04aa17ca00ec6190b2a0f3c26482c1003a149c26f85ff0e720ae415f81c680b717fc2d3828b0c3e18b40a0818f014202a42f385b7027e046c2f9825500ce016c09a837a80cf165c30d824106021d0c2e5405b8bce02a42db811b0be6028409f805b0156028c0a0828b0c3218342ca87310a2a019c2a081190c4d063e30f85a70bfe18b40a0828b079e063c2f38135023603fc2f9814504aa09b20c7c62d0bfe169c30f818f04821cdc1228243048217fc316814105160f3c30c860d0e2a11a414683010c4e17cc15c825504d61aec13681df0c46163c384843507ba116c30a8371062d063e30f85a70bfe18b40a0828b031e189c2ff81190b4d046e16b811a838f1d1417f41198b2e186c30c860d0b96071c039825106020ae416b85f304aa09b413581190b1d071e37486e2831f179c1e782f10c5a1d1c2ff4141899e17cc16b84cf0be6179c08dc28d05fd0466020819f03d502760f5818d03d101ae28f851b0a2a1c74270834a80d3071c0f440658002179c00080650b95019e12a84cf0516146c28881bd04dd019600085a70516187c1e785f90c1a16542ff806500d2019c31684c909be0b0c259871d09de02a405180ab0a2a052c2a5855104120adc15440678c36165c0a086b9079e141409a862702d203fc05080a90b6e04fc02f866d05f60a3430240658bfe0f3c2fc86190c1a1654032862d0a12132426f82c1087e019c12082450e9618fc28d84ef0d461c92033c28b09920b0426f85ff0c3218342ca811900ce028405480a301561c742db85150272152c2a8851b022e082415b8043055207ac3a5819b05ee097a032c5ff05160f3c2fc86190c1a1654282862700ca090c12285250a36149c2a78469014202a405180ab0b6e145409c819d022e14b427083fd095a063c07d844a80cb141431383cf0b2e17e430d80650e8e0fbc270838507fa0bc4004869d072602842db8139027e045c04e805f07ea19b420d841d09fe188c24a849d076618ac18f8465099611d2033c38505160f3c26482c109be007408d8067072e01ac27584ef08d611942a38497057e0794260825b038d1d2e15c82bf05f61d1614685f28d47028c055871d0a2918162f984cf04aa0dee15e826c826b032c06986050be501961e785f900ca0e14178869d01421a8c2db411985160dec1e7874480cb0a2c2cb861b087e14243a3814102d21ae4066874b0336019410f85b700b602a4201811902691d2e14586190c1a16540f281eb036e01041a5851d03721d2a066c3cf0146033407f40658c36165c0a086b900ca01a414586190c1a066c0cf819d043e017c33682fb051a17cc2678255057a1a2c13647478516186430685950e8e07940f581b7008614b429381bd0e9717cc146874985ae09e23a3c3cf0c3218342ca8745833e06742b24605851a159e16b827a8acb11ac1a5851d070e028c1cb437b8c0a07940f580430a5a1594293837b0acd002630d80110012003c009400180021d023a1c05f0cd91d0632285de80030004271473f808605ac082473d899a13ca39dc04303d51ce6393872109de1c942964737860a0c0416b82a08e6b133c2e7400180021cba399c2c7058a149a398c1b904ae09bc07a81e88e5f13142e8400180021cb6262859c8e5705bc22547038e4a10141ca462983ca005c0f445ef8e0609542f7460188c611e2000c4c50001140628085030a0e18a2280c5010c011ca6121822908d60792383c34b0a3a15ee12d857a8acf08ac2574469879e0a2c35885270e4e1c1a202c5190ad21012033c7250a4a14ac2b3856f07020e0c2028394803b0f3c14584c90086041403e807b0c16019c39384b30d6207a425781eb092e063423484bf04aa09741cb81c7003a143c2a24469831a1c9c26f84690a8a15ac39481c682370e1408d84010e4a0fd2394c4df057e1aec277872507011c9e1858307072d1c8e12081e480030004040c5e90a06174a000c28b0992137c39087230002028405480ab0b9e17542d584a70b2603cc2e985070bc604fc02d808080030f3c14580010c16174c28385e280030f3c14584c9000212ce26f81470a2603fa000c3cf0516132435884df0e4213942e785d50ba6095415f84a70b26141c277826b019e00042f18725037a12cc08f4725870a0fc41ca472384c2132426f83cf05161c842c085d50ba6141c2f1871f05821c8c2998527008605c41bc860b02061124051842101b91c8e38380a301561c74287470785e214b22a0c17101010fce1c283fd083e0fd20c7c25b03ce063c15b82aa812f0fcc04b451389be053c3834147828a051c27741758a8205d204bc0970a251c861b3836509d51c0e18587028103010c122837901011c7612d871c8e3f137c21287068e3b067423086df09810b0626f82c10e37126c2764469833a067c2878387098211a41cb4719892a120238bc1af04bd1c5612083048e270ae417d4711892e134427542f1870a0ff41ca428184fa0bc41404707858613ba382c16901fd1bb618282ff05aa1ae235ec3cd0a7d1ace1c1869c8abb00242ae46b1805e00b408045c78bba171a34ec3c901521aca340c4df0c9d19be26f8616846708cc2524655862a11b2327c4d30cdd185e26887048c23146c2a483248a7f0c54356411f80d614ac2a6853f0412047c156460f883e109431f460b808618260b881048c0b) (ReplayFast.packedGroup 6 0x1fc2244607834a06b42b94481874212e425e84ef0e9e11e2185c3090616181c21083a0874f00bc01983a6806b00d42404771898a174a3b7c4210a5d1bae33d85d28c230ae413c45fb898617ea1bac16f06e90d8e1b186108b2300bc01986d30b210f1618a86eb07891db605880b90ae10abe15785e88e630b5c14a86ef0739195e14a82e703aa195a379c1d10de50b9e0c1817900e10396087811501ca014c0384037852e00dc1738654890301540384135879e04d21acc48906b212021cec5030e610c6e18d839c8e631cc4330476b8a6603723b4c14d02051d3e0db872b857209da0d0c44b07e210b2005c1a10015194e0d086528de706843a746ed83421bca286c1a10a19046e0d0811a8daf0684376400f8342003a35cc1a10d71161e0d085868cd3068436b4231834208c2173c1a105cd19560d086688c37068432a42cf83420b3a038c1a100e117761bc872a8ab70a2435d451d8a3a156a2a1c17d0afd06862ee84c50c35000e001854303411d9e31a826e8e1b07043864765852a1cf60be82fa8deb05b422246cd89721c4233cc0bb04bd19ce23081908b1b032c1d340238356008c10f45638352158a25ac09104dd0ba612c80cf04dd09c612a858c84d309c425a8268855f134c2f040118c721c4418f86f48017002c1078011043a069c2e9400b8016083c00882af04350b7e26380fc8023004437b423d83961b32008c20f001619cc031805f00220b3c33c82b502b60b7c174823d0925163615f858c8ce7049433947338156096a2ebc0a30bad1c8626285f28e33066c12f47138706108426983a0845b13bc11684ea8e13010c08141af834e06bc00946cd83461b32383c1b70e311c0e14f805302190aae26a82aa8d47010c384466d8e4e19b2289c3090a251a06183870685571c84155466d86ca1c0a02dc28500b5010601680408a9b0d9c336436186c2153232cc3650d4518be26d862e8c6b00c431a442986ca10a2307c3650c1d144e1b285128003076c0004655806e19621f9c4dd07e514be1dc873c867f00cc297403b80760cfa1acc03b06b10cbe01d832e865b00ec1964509870a0e1c319404180860104284455388be19521d5c21305690ea61d583a9068513ce190855307490e5e18a8396867b0ecc19e83ae81f30a2c2dc87610506176c2ea84c90ba603e42ec84f301fa177c2e0824d0d02108428985e10c721794328c1d109161942340c5dd0b0613ac25884b909be0ae434e85d105f616ac33e87328a27108420f851289e7125424b85e503a2122c24043ed83da0bea07cc0f902b3177c07ec4c30bcd03e61b9833107aa160c21f80f1071a0fb407c85e101fa11bc19681590dea11220acc37307aa1d8414585b90ba603e42f080fd092e12bc12085dd0b060a0c0b1816d0b5605642e887130cdd03e61ea84c9084213cc07c816081fb0dcc2ea85db073e1a04193855701fa0ff42964681862a0cd21e9c2b90d0103f61e980fd08950cae01d832a8de71b5c37980708ec70b2c13c42dd839a0b7413c47618512173a3acc4970eb11d7e05486ae86eb0dd4224475d86ea0cea0afc27d02be09e207ec0fd078900e606586d2806f00dc01c827c85cb073417282788eb706ac102463d813209ea18bc31707490566165827b04f207343ad825300e205640da447f865211fc31e83ac8eb71ccc17d45b389a21c320e9c1d304f906ce087801f02250016002800d03650cfe19f832a8abb16cc2ae47598642134c2108475096e13aa243c48b0652121a11dc237047606623abc1d104f91d5606f827c8ea70dcc2204751892e11da3a7c29f04a6092c36b807104ff038c13f474d81be192a3a5c0e707b60ec23a3c3fb09c50ffe1ff841f08811b3e18a86ce8e870a5c07181128e7304540aa81108e6f0c542fe473382fe05dc038473185ae0bfc17e869506dd1c6e03c807508911c5605486848e1305c40814635837a06e431a45098a12149a374c4bf07491b8e08086b7814602ac28746a581460402351c423083a18fa34ac15504f51a361fd83948cdb126c31f465d836e11ea31cc4d1092e1ada0b0c373089103b61d883ad02c2026407646138c2e12dc23a460587060e822c9c4970c1e12c22c7c4dd0c7d1496236803d0a49154e25e84748aa31374275454d86f218fa064c4b909fd031606280050191151e12983048a83155c191452586260d0a289c3230a92157a053c041014e0412288c4bb09d9143614a86d704f209ec0ea868c8853157c214851a8a13095c12c850e89ff134c21084ea88d303a4332442b857e1a021f7c143029e111212ec25d0aa50aee12a82ba86f70954069837a87af19740a186a4862f12f423c42c38abe118428a42ab8a5a1ccc38d863e85530e1c12c84c084b70c640cf86ac831f09540c741c7857e13b20c7c2bf055905060b480d3020504d61eb861282370bec37986b882330c2c1838392822f1a542c2406b8d621c9c31f4067814218e2032c0010b7e007626285b880030194000801d0bf1016e135858f04d900762d3828b0c3e0f3c02d84c909be007416185130e3e051c27786270206106c215804708b2188c1ee8614803b179c26485ff05161864306801d014202a405585b70272045c03382450e2a164c3a24067815202ac05180a10582137c2ff86190c1a1654035871d0086143400181eb0a9e15340cd82b70412))) (q (q (ReplayFast.packedGroup 6 0x1b1a070c3e101c1071e26a81c68a3b135428e4375852a0dd21edc29307b510fe03786b886370f9418d43e9887e0fa220cc43f0831105e21f84168a1710fc2854369887e0da21bfc43f06fd0db621f836c88bb11742f1445b88b6178a22cc4590bc5115e22b85e2830b06142f141898312178a0bdc17b0bc510c621885e28817102c2f144098812178a0c3c1870bc50f661ec85e287bf0f7c2f143dd87ba178a1f3c3e70bc5115622a85e286fb0df42f1444f889e178a21bc4370bc5114622885e2887310e42f144338866178a21ac4350bc5113622685e2881f103c2f144138826178a229c4530bc50f8e1f185e28a0b14142f141818302178a283c5070bc51bce19484848dab0afc36a424f85361c5a123c24f048e01c2350c2e7039a1a8432d4637849a18da076c32901d91b1e0c1878a88ff122c23f4679852219e42f2827a8c4f0a7c36340e1865203822f1c5e3098a189a376c65305f51b76173811282230444196874a8daf0b3c159465d836e09e2179c29f05e609fc329446f892e0c8432e846e8d9b0ddc19f458385f60acc0908652845f0a5c35a417981c601c2044c2ff045e05540448070829b192c0a681790c01002e006820f00161dfa1edc58307b50dd62c183748673160c19c410b8b06042a325c5830c9518ae2c1862a8d73160c3cb430f8b060c3a0a6c58302990e762c1839c8cd3160c36642e78b060b9a072c58301c9195e2c186568ca7160c329465f8b061bb2286c5830a1919562c186d68c03160c35c43538b060d4a2f5c5830cbd0d562c18354869b160c1a645878b06161a2f2c5830cd108c62c182308b87160c32a436f8b060dba167c583059d01c62c180708b5b0c8c30044f38bd6170c2d644d7884a051c222446f8642125c26b80cb0e5613ca119c46f046508e62378238836306c42f246d58e0e1792241c4830bc9101620285e48a2314442f246d38eae179235ac6b50bc9074e0e985e48d9b1bcc2f246578cae1792360c6c10bc90d661ac85e48ca319442f2467f8cfe179211ec23d0bc911fe23f85e48a1b14342f2446988d21792332c6650bc907560ea85e4839f073c2f2447d88fa17920e5c1cb0bc90ca619485e4894312842f2449d893a17920e8c1d10bc9122e24585e483b311bc0ec41d788de075a244c4890bc9121624285e4894711bc251432f88de0cba246c46f09190cb6237832c8b2f0c0417f824d054101de0f2807703cd040e0b881028b07160c262859687ff0a24069870482bb026c0ae437580b2039c331865b05cd0ce62c3867d05cd088e03a833882cf0dcc1ff842108920dd40b3854d044612ba085c2e70216196a331c3e10da9192e18282ff04a20b3a315c2cf0c551906165876486930b141a440218042023228ec4df0c8105ae0b5870889a7034c0b280fe87b70c1417f82d50ca50ec605986dc81a30e8c1d080d10a39044602c83db052e039c3a586630c9604420aec3f902b9038607083b0829b0c1417e8183059d036e137826b029a036a0d8c1b103260d6224cc4d30d9911ee24c81bf08f51aee12281e8838f137c0e343a5864a035c36941bd81aa0e0c1d2857904de1aec0dc81c1037a05441b1832500861b8c2ab476784aa0dec3b343c58e660f1429f80a30c751c3e04d82b28d270914121863e868b1c3c1a244a989521a4a3cdc3b9070614bc1d080d70a391e661d183a101b20d8a308c5b30c2e06dc308422389d612c4111858e8f2f0b9c3754795851a09e23b4c1450ed11e4e06a86228dd309542ad463b87fa0e441614429885215e2315c63b00e1179631584c50bc912962f084c50c45124626d86e88473124411c84a48f230e141ca44118b6e104431344cd899a1812161c2c308d9170e00585c28f1f179419485e0838b09ac13681c503861a2a374c0d50dd11c1e26a8706835f06bc2e546e98dd21aea241c0d50976120c134431b817e0c6a187c02b061d1e260d687888f1b00cc01884788f0f01d40f547858c46039c2d34307860e0c342364757851e1ad2288c28f0ead12ee26a85110d75050e0a18147097609b21a4c49b037a0d220a5c14b02921a0c1364759831a000a243c5e5090e1762389c4c50b9d199e26c8666876f0edc38946c189161b02377c35d09c50d961b2878482371bbc08d461389a21d62279c4d10c250b0e18682c289af135c27946c187c21b02386c4d10e191c0e148878686c700cc1b1467983061c0a2d1c43f0b4512f614d8678873312f41cc44058b9606a414e823d04be02f605e80b30025030626e840480d3027403440b78b6e02dc060478b80a604523c4c1a5002515560d481a5035a15523c3c0df04f51c1e138870709d9030606085b681d303a41d740c18182004a2d2c239042d101620286be82071c6c08145a387aa16942d14753816602f42ac4613892e184a1b3c3c707890d961b3836509610ef621083bd0ea51dfe158877f05691d6624b87588f0b15342c784ec8f0712c427784dd0a991e061c1838701b51dfe0ad81288e2f02f438b466783821c2a1a4c51104d5069e0d38666868f0d2401583468eeb067c3ba477d805e00c4134477b850e17b228ec51d06491de628b8531015d01fe03d807e8eef0c641c94775863211b23acc477096e1c42325c64b017e0c42366c6cd0745120619084808b1b1d641b544818b1a12023b9c14d07451d3e38d81e880ff) (ReplayFast.packedGroup 6 0x196c36e4267852e196c173810c84cb00dc14b81ef00a6179413b4263892e185c25b8476820701641f38112806f00dc08183da840b16342ac41ff84ca1d4c2f4410382061a820d8c3c10642132c18b4037836207340ff80370362073417382970226014c2f285c283ff0b9c14b80e304ea1bb20bcc2e7052e178c0bc810e83eb014c0f1c5e505f506c614b82f3036207fa05fc3bf0842126201bc3b502de0a5c01b83df0a0a0f9c28381e28103189433785f6806f042c0b7829701020814329825305e6038c01b865f039207d408683e9017e07da102c16f0102042c14b82fb0bca014c246820483ef0cb43a58262810305bc1ba832f07ca016408583b5052e099c120865304a60bcc0718037036e07240fb810d01420204312861d0eda125c2da834508061a9a040c6fd098a05bc04086fc84cf0dd402c816f02160a5c17d81ff05ae06dc37e84c504ce0206132808084cf16cc31242658842184a117c507045d098e05a857106d612042ac424b87ee0db2117c5670dfa0f8c30f41e38c5a185423786228363014c2f286a105f505be14b81d10cd205bc0ff80530a1905be0e882970a1a01bc0d886d30cf206940d6869905ae05ba0d8c1d1052e08bc34c82b905ae078c0d181b1092a0abc134822b0bd1078e0e882970d3208bc16b827d01be0ae4286806f04d205bc0d581e3092a0abc2e6822b89da137c2e241e383a20d620b7c355087a0d6206cc29705f5035e0c2837d08b903260e586f280ff0e2c06b83a2803b0364210816f003a098c297401d884205bc2bc80d9057e032403f801d057214bc06582670bfe17e42db85a70df212f40be816701760a6c3c4819b021a09040f185be82df1914064407f8192191426783bf0842036413283a7073e0c2c16282c70706100c266807f02e60e842c784c082cf0a6c39e410384960b9a064c01d0bcd01fe0b9838307260ccc0a2401d877e133c081822b01b20b1416382bf057210841cf84e5019201cc03f817306f20fec2578449092a058c0b78389003a0d8c2cf859b056218ac11a8358803b059c00e43898a16138a1b1c29f06c60bec2bf87570b510d8e2d785430b8905ce352844482cf133c1df839f050e0c2c081822b01b20b14163842101920e641bc82670a5e0e8c1c485190ad20eda064c421074e0e7c185816706c60514364854d0191059e21083a7073e0c2c0b38172876f1104224816f080d040e21080d5099e0efc14480d9074612e427f82c7074e040c1c4839f06161532132c4bf04ca0e8a1d0c4b708e213fa115c0d908420efc24c82670c250366344822b080a0edc2ec84cf050e0a241d0859d0b72174c2c085d505061084297842b01b217441de8783080601cc2d582cf02fa160a1dbc40507421754198864f09ba17c41db440584560a1c144864f09be13142df85a7080a17e21d0c64502b108ae21083bf073e133c3be830b0c5e193c258868301b209ac115858f0842133c1df864f09ba1df41cf830b096218bc06c868304d608ac25c83a108e60d8422084490cba1c6c0b7833b0a3215a418a84068d4b01f4220465d88420efc1cf830b0c9e12e426e83a10be30c942d6c52d0aad05ce0b98160873310843a7807f884201fa174c65d0b6501d607f807502010a1639085ce84d30a4c0e8876283d70354069851b0d1615242d641278dae049c03841e1815a0c641cc87748283050431a4151833e17c207dc3c9050a133c39980fb03ca0674174851503d61aec28d8151070a0bc41fe80f507261ca413441518792159207dc285099e07ac35d83c90e66090c0f086a501f60bc41ff869281f70f2414280f501f618ec1378269088a054402041eb850a1aec1e48733028207ac0f4819d04861a2c37185268d77010c35d46a581460bc41ff806a83d705040f581e7048609140dc868b0d4a18d232fc5e50db6197a3abc65304a6048436b4663870e18ca21fc66301ce10fc30d472b898a18b233cc0b301be19e201fc245007e07aa292c52503d5071603981c489030f042108480846f0a6417e82ff02f6194a042c21f043202140abc157046d16962d2821a8db30ca436c414d8536053234ac2cb051a192c17e86950c011c5e0bd818900e108de11b80708e13039c14a818702261c1e02a85e50d51115e108821882eb145428d407580ea05d20b3c45702cd157e22b855e8d27115c34946b988ae1ae21e2c457078918ee22b863a8c67115c31942c388ae0b0a0e2c4570389030622b80c08b1f115c2c742c988ae0b220b9c45702e5142622b85088083115c020459388ae164a31ac4570c69159622b856482eb115c0ba405b88ae016a31fc4570c7d1a0622b868080d7115c035451988ae1462296c4570a590d2e22b834a8a3f115c28f452b88ae14aa293c4570a4d146e22b851a8c07115c301411f88ae047a345c4570d15148622b852083af0a5413e86f105a6075a343c271094e10ac0dc868683af064c0eb46c78a0e1b1a382c1890bc9186628384e28bb70df41a1428f885a115c296856a82bf0df40c4845c80af0a3c0d281c90ac2057c2f2865300ae07fa22bc5db0c31022e22c808b08ad1b1e20784e28bb713142ed41bd850a06f235cc2850ecd136626d879a838b13640e2448189a21202237c4d108dd051626d8798828705140a1434989aa0d220a5c4d502951a8614f86a08d2b055c34a45e3853e)) (q (ReplayFast.packedGroup 6 0x7041438697057203dc0c281170dd608542db81670bcd045e0c280f701e2133c0e0822d035609541438697057a0ae4130811704de09c415d866703d60f1c2018161092a1bfc2018445088204c41b081ff09c20fd20b0c3c702c1080e26185de83d707a42fd8223030907a632285e6830b070414382710325058634282f1072a1e0429b85350a5615b4216817281ef0704143827101ee18b40e0828704e2061407bc255050e1a5c15c8667092a03dc2d082030b4d03de26781c10356095414386970572098408b826f05760a8c333849503b60f540f584fd083605840b180f703d212ac115844107f608120b0c1c1045a05820f5c28704aa1a5c15c8667092a1bfc0d583d5050e133c0e0822d04aa1a5c15c8261022e09bc15d82a30cce07ac1158160845b0c241868478845717fc1ea866703820a1c130816301ee07a412081db095611041fd8001098e1b9a0f5c5030ee105860e086bb08920584255862903d5088e12a82870d2e0ae410ac667092a080e28184f8835709541438697057207041388667092a06ac0c984cf050e09541378271040613f421a8215086a0954267828704de1cb406a84a4842b1e4c2d34205898601920d5c1c1050e095434b82b904e2199c24a8205042a18b40d585e883f307e405f42058572081433b4215850e070413882550d2e0ae43338495040b13e4101c5010a0a17fa0ffc3850f0207ee29c834a83f3180418041a1834211220b3c4bd02ce066c39141f7892e135431c817b0b5a0c8a0fac5ad064d07c62f282fc83a30954260415386fa0faa0a5c49706e60de40bd814b0c2612c427581bf096e12e42c784750a5a07442a0414b86e60de4307851308f5050e21282c707de052c0a181528013102c00441ed81aa0eec08041418d4605020f1c34d06a6105a004c009081e1042004c009082615720e8c4230ee501f603e822282b30f3c0ac41cf845a05cc29341cd88c606ec3a841b18caa02fa0d6c047079a0cdc366833a83570a6c0c3850705fd069626285aa832b0a4c1ce81938e5617a20c2c4c50bd105e60bc844a82f7107c2a8417987e211220b7c3fd072505562848392828b0e14200839282271d842ce411189be1b52085c2f10c65042620e84d8820f18d41374103839e189a037c169058e01ba073c3e7030e0452064c17b06de0bf2063c659028901be069814b084a054a033c2590969015627584ed058e0e02015c38307ce01bc02a802b00ce045205fc5cb098a170205ac63d04bd022604482fc81030554038403583a2122c01a404f85d21ad201cc1b70e16074201bc48b019100d614982d50bca194c365402b80e200d40c285db02260c7c01c4025809e1d6a003c037000e07e414b8265021207d2003c29700561a64015829701b2194c0128037010209a406580df016a001c05f802706a615c43b785590026140c16240bf8102178c14b811502fa058c0bc803704d2037c003830f004a02d41e3816f065e00ac06c8653040612341a1837106d20d3c1a8834d025206ac05f82c50a06112c20185b6817f0b4c251823f0dae0852003c0b5010205bc197802b052e03643298025071a00dc0038195017e031c0bc85e305a60b9411f84a306a20c741b48342818f00ac14b80d90ca600dc0d281a3004a020413480df071a05bc08380c705f6190415c82d7045617a205fc02b052e0364329827d040502d605a80bf030e0f6a05fc037034a141c2f340b5806e020414b8187022a009c13480df02de0cbc01580d90ca600940cd830f0aa60dac1a1837d03c50206015829701021d5405a4081806e0694085802b052e0364329820302de12341f382fb05720b5c16580810d1217a205ac037016a15542ba40b5806e01460d681ab0b8100ae01582d7057206dc0b784cb00a2098c395405185960b5c15c816f0bd219bc2e8402b852e00dc0e682e707d9009614b80bf085e0b9c0818051004a15cc06f82670226159c05a802b04ed02d6310816f05720b2c185402b806e07b40db82970ace05bc35483030c3a07fc1174025817e014421782e7006e05bc14b8027004a099c0bc80e301ce194c0388203009a09d4348845500560fa2028c103006e05bc14b811100a202d40d6802704ce032c0718653040606dc2f081b10bb1040e01b8297032619ac32980d985aa09fa05ac0d907c6014405a816f022200dc1aa8571020607b411982f30cc20812081c05101b20f8c14b8203036e02d40b781110ae20dac14b81b10196099c2b381f681b3014405a816f022210bc173829704d21d0c06586530cd6080c1b58571036e06c2028c16f02220cbc05a842f05ce0a5c1f280510e8617ac329866a817f05bc01b829703f607c413e8375065e00ac08183e50e9a0abc1a1826901960c6c18b832101b215c405f855881b300dc0b781a301b20ae416585cd0457132c24b822a81b3060c06c43218bca0da42b0834c863705bc1ba832f07ca0d0c14b837d0bca09e2134c29704d10c5e14b8748855f0c4c0b7803703360d6a081c29702de00dc13e8375005607c430e8103006e0a5c30f85c90672068c2fa85730e62037c31083d304ed040e14b803704fa061c08180df0c0e177a015c32f035a00ac01385df07ca0c6c15785e306860d741b4430b8cde17d2162c2d7052e13ec181836d030d0abe0c383e3022902d606f80b504cd09f6246816e84d3) (ReplayFast.packedGroup 6 0x179a064c0c90dd6016c1a182e305b10326375805b0532179a044c05f02b6057409f407f81920bfa02dc6eb0686016c04485e680b70b842df86eb068617cc03f805b06a1045e31183dd07b2185408e861e80b7133c145860d06860ae416882d90bf201cc08b82550ab6188c02d826d033e06b406582330c3d01fe2f984cf0b7e0a2c306834308360d14186821f0c460f0c06a862f00fe0ae41c58301026205ac0b185f9014e1ae2098c343060204c438b4117876a057c08b438b83020c02170c6eb052e0b842f3438986720d3a170c343030e0a6c1c5414785a2051a16ec29503e10a760c2829d03a5087605d85bd04bd07ae30a83cb062a16541fd815480e304c4170807083c70a4c165838905ba1c5a071c0e3043d008602f813f026e04940918417043a00840f581e287170c1417f82db043d0e260e7829305f50d961a88301068a087a190c2b90cde00d2013c05f02fe0d6c0318027027d0b9e15c85e500e60d9215ec2d1069d0566204818702b1089e19983f9043e056c16c8300841b0d7c27140f583621c14106404181ea0102093c29b029a093415182e7024e0b4415e414782620b8410f807102fe0c02083c321069d01060218041020d01d603a814701fd025e1138096870b1b5c090807081130b5c04441f1836205dc0bf821f03e10e060bf8070841b0bf417f820d0e2d0b8e0c4854684a7094c16c42e185c60d72098c2e102610d7609082b285630b5c1a741d38176097a0d9c52b0d46010c0678517037206740f3405d861a0d42010c05d06ba00840d3410f835e097a041c657052a074c0d8810f08a6020c009810d80c202e409f40838cae0a54058810d027e020c286410f821e06cc1c0413182620ac21c0c0b10025040e08182e686fb017c03082cf045a004c09186d686df0f9c1ee836f0b4d0dd6186819286df1c5431142d985b60b64038436d85ae0d421b5c5b9050e173a0dac125036904b614f817d0609001609b81a7000a04b21abc35b09c5025e26f82ad012e13ba119c3d9061a0eba0adc05f0275006e20d80cb0cfd005600d8015058904a6102835704660ac40ad8128856b07ac005812505690da6091823286c70ce40c98489061a0caa0d2c32709e1018e03181a6825f04bc20c40c3825e030a094c12f025104ae097812a818b04bc0624137826e069209dc13b034904f609e81a486bf104c0d2417782ee069202fc05f0349018603081a4817302e40d2417f82fe06920bec17d034902c605881a4817702ec0d2406380c606921adc4150349049609281a4824304840d2412382460692175c4e505d50d4e272843c832713dc0c9435189f6064a1a7c4f903250d3627e8192868b10e40c943438a0a064a19cc49d03250cce21d8192865f127c0c942e185c2064a171c2e303250b6e16d819285b30b640c943218942064a168c2d103250b5e16b8192863b13d40c9431b8a06064a068c3a701a1050e26a814282ab04640aa40758d6201d20dec4db0379015626a805483e70f241e241a3834607ca0ebc00703ad0c5e1ea83fe861f132c23b42e585220b920e6c4d1039905be1c2816e816b0a3405a407f89b601fa118c3e70e11035e1f380d6810b08c404240d9852a0362113c2270b61091e219819281d703ac21b83ae81130a343ca808904f501b6036824700ba01440d3414982921662186c4350325092603982cf0492069420185dc81270ff404942798512120a0ecc1d9039e05820ecc1eb049a07640cc413f827e069209cc139034904d620681a4801300240d24117826a03c4263811682b310c40ac41d58152177a040c27904f60754040430b836e1b42184c3df086e1a3a181c3190d010bce20485c6801304bc004403b821e00ec08642e9814202ec342840303490b96383843e85ab073c18241018a42040201bc3e1006d06060c081a485a716ec14c85d084d30a7c2de85b883e709a40f9823e858b0dcc1e8833a857b05cc17d40378916016401b80e10bd504260848632855f0a441d8402b80da00aa0d2c1a50b6d0a8e27286fc83bf199c14384a882f70a540d882e705a6083417e414b8516132c24b85b3029605ec0df84af048a077c2c987690c7d0a5e39685a684ff14540b4851a84fb07fc2494277870e02941ca42758d5a11b431d846102a906b618c80ab0d59047618a81ac817f047405f4025804a02fa137c5a5017d09a622b80be829b053405f42678d2a02fa042c085017d093e12780be8017002c05f4247848e02fa132c637017d08f611e80be84c70ce405f42598b2e02fa128c64b017d093633880be8493150c05f423f8a7a02fa119c3ab017d08be2b180be8047008c05f421b843602fa116c6f7017d08ae36180be8237046c05f42238afe02fa10fc601017d08761af80be8433161c05f42178dc202fa10ac69b017d084e33e80be842319d405f420f8c9a02fa02fc05f017d017602e80be841b092405f4205842602fa0ffc211017d018603080be83d7083c05f41cf849a02fa0e0c217017d06ae10e80be80c7018c05f41a9843202fa0d3c21f017d068e0d180be830b06a405f417384a202fa0b3c0a30d8905860d380be82b30f7c22c4131841a02fa08ec0b30ac501ee1bc84af00f6111a049c385083e137426484eb09360fcc26b81cf05e205bc0b984450a3614ec00d8131012614542bd811c822f05642ce40f784aa)))) (q (q (ReplayFast.packedGroup 6 0x188c12186590a5d00861c6828b036e0f540a880f103b618342ca80a1016e03fc0c582b50a12058c3468064802b0114321860d0b2a0e3400a85f9056a01c405b817302fe0082020c28d0be60104022c645051605b41ea80a70c1a165420180a90bae01ea020c28d0be6010417b82f90c8a18342ca838d002a17e415a8071016e0082020c5f3028e17e42ca860d0c8a005614584cf06f60aec12a83d50e66005407d81b3037a15bc01f80a30082050431a80f3009500fe30582f100d5005639982bb062a07cc023819d02ce1d7434586b8801b001426280190dd6016c2d3829b098e187c0068287002900363758005098a169c02d84c70c3e0a6c00680158be60b5c37887030f0a0ba4087400d80b61bac00284c5003200542d384c70c3e100c0f0824f0536133c022800d0026049c05985f904be0aec0cd8367007d00362d384c70c3e100c1e38277053618342ca800d0316043c28a80a105e2157a022c261000a1314375805b0032169c12780f703be17e40cd812703b2004a00ac5a7098e187c14d80bb03a605f408781270bf2005414385f305ae1c0a00ac08f03360f1c306859500ba17cc26780f7057600fc18a86cf002a09d201fc3c7011e18342ca861501c2188c1c180c700ee00fc0dc81088033001426286eb00b616fc0e7822f030a0284263861f00fe169c00c875f0c2a011414485f305ae015c05a802300250116201816d078e183407f86b30dea053c178828e8033001426285bf00fe169c375822f0532016c05b80450be60a2400c404585ae158200cc5bf053208bc263861f031602840c281cf0c1a165400c81cb041e080401e848b03da022c30a4019862e0f1c178845f0c62011400c81ad002e1824035407f80b6001426286eb045e131c30f83c7014218342ca829d049e02fc20180130316192418c85090729012e1bc81a0800b03f4002401987aa00640b8868b0191006607f80cf0d1614541bc81790abd00162f385df000a01fc02d85a30dd60c6c201804b00b6100c00c85a30226046413b81e10b0216742e781d500f71cfc269863501f500662ef805b0b461bac18d84030032012e396836d08361bd200cc05b0806168c3758113003216740ea816d0e2a1d7c37a80ff0bc2006c2ec401982261cd420185a30636117c3c6811904ee16742e781d502da1c54082875f0d3a134c32482f1003212fc025807b0a1e0d3c0e1870080ff1bac18d800500b605ec05c80b10b0217542ef85cf078e100c0f08277018a021c2ef83c70806177413b81e10baa16041b382750bb201fc23285e10f1e138c1f083ad0db2106c09784410dde12b429240c58dd60c6c06240b18dd616e414f80b081730c6c0bd828306d602c618d82d50456060c16c4005800a179a03dc2b9038a0b6203cc1cf02590016375831b00f2076c002807b01620a8416b836d0712041c05c831b026a040a05cc3570b8d02c618d810102e6035c10f407b80b600142d180790bbe117c375831b00b616042ea859d0e6603142e782b106da125420d830f037e06ec3a385d700f609fc222400580f20454375831b02fa076c085813506b6171c1c48339000a09f405c80b106a9042e08586ea822b1bac18d817b00f203142e740058dd60b4416d82d9043e017c00240c58dd6199c07b8495057a174203cc6eb00b601e408a85b90b46177c0ca85cf0636065439a811302160fec08c835b026a16742e380c507120ce42e882b905b6064c12a86e904d6092c08ec08b036e121a08ac05b00f21bac2dc81950b460c6c0e7810102160fec08a841b088211141b8816304b20b6402f808d03fa069a08ac31b03260d4411c82d900be086a085c31b09c501e637580790b71040e11383330701016602c848b022a1ce4329810281af0b640bb80d682030bf4182817f05b103be20180a904ee042a06bc31b05fd01e60be829f06360bfc129812c8097148c2b5804b085a01e422140c987aa0c5c08040c5856a027c1b48354813f01840288214808b0f1c18a816f058a011431f408b878e0c541b9816f011307d419a4087833a1454235816f0abd01fe26783c707060424063825703721ca4135406d824a04f202ec291033606bc157830b0ea9016e02d86eb00ba0d0c03f834e80bb1bac1a182d90312016c0b9830480b7016c37580870686138c1a1808900ba0b6416d82d105720c34261829f05260a640ed828306be102420782d3018a04ac03687350e26095413680cb0b8e0ecc04f81a3062102261a1829f05260a6404482590e2e138c1a180d7069a0cbc08e40898686130c14f829305320b4416d82d905de03bc04480c50192022c14f834309860a6416882d905de0224062829305b603bc204812b023a01b404f81a306a9032616c82db05a20d0c123831d0256138c04f806d023a09f41aa408986be0224045c08b02a6116a043c0870dd60d0c02d82d706da035c271408780b6021c06440d786860d1422781f8810f1bac043818701ad047620782f281af1bac1a18364810f016c04380c9898a0a82043c6eb0536016c1a182ed05de0b6416882b90506174406480d7091e173c08e83df06ea117404383ad04de0cb423e8362823b064c24a87350656095413581b70b72199c24240c98572106c186831d0b9e130c3a085d104aa1cd42f083b904d618140db831f0b721a5c244405b8dd6016c1a180c9046e) (q (ReplayFast.packedGroup 6 0x24038828d098a0bec1be821f024204ea00cc015000e0a5c005818105be00041fd835f0bce17e414680f5089a114c00c8331000a137c1468595079e175c39984c9003e028438e810f02aa18cc074838f0c46109c38880d0803f001426482c1079e12cc1cd879100d61a4c235873a8033001426f800b06be0fec00383cf0e66132403d81eb0e3a00aa00ac00b0302001c0ed80190baa179c15080150a0e094200cc019098a183200cc2970016060400a84c50be61654005837d000a001c1a4870d079e1ccc00c807b003e00241028369035e06aa00fc00b06fa001400383490e1a060400f813f01420f3c26480c100e9007e06580d301aa045c332862280330c54023833702ce0cec2568377013a008428a8428802b00140038297079e1ccc00584c905be00041fd835f0bae16542f985f9094e09c415f825506f6071c0dc8096800f001c2e980070016179c009c5070419001e003867a802300140db85b30395001e00584c50302001c14b85bf039e08bc14c818505f602dc0088289050a08ec15a85e50392017c11f81c08023001c14b8005079e002c0c084c90b2a18342df81cf045e0a640c282fb014202dc15c80c10316185c27684ef047a072c022849509361c9433685f90402122401e84bf070e12cc245831f020a047c03e807a80170b7c3a0801900160a5c05483cf00261c9c375801100461afc342839b0f220054189801f051a1c8200fc4c505be00141b786230be6184407a84690cca0ca408780c3075a007c22883a880470014005829701520f3c009828b0e4e1bac00883fb08021864011874508020fec002800b052e02a41e7801305be0a2c39387330dd6008c2f980f5006a00dc00082fb02361d8c1208623036e079423585fc806f10041e780a905161cfc358871703120884040863f039a016201ac2cb05ea0002011c73f0d620d24269863e8033002c14b80a9002201ec015800b052e02a41e7801305161c9c35887330022100403d86bd033a1592009c6eb0022002c14b801305060a2400c807b098a001401185be8033002c14b80a9079e0c541cd800b052e004c144828301520f3c3758011000a13142df85f3039e06140f185f909be06a40278397040e0ae425f82ad02660a92009c011098a00442df800b052e02a4009802b00f60f3c3c8801880570f3c3554013802213140098401003216fa011c5f303c617e4190804e803300440c286eb039e0a64117800b052e02a41e780050e4e132416f855f0352008c2a480c30132006c01582fb057200dc1408019006900de14b8005066217cc01b84970c7212ec19140378be60a5c00282df0916010401b86228057058c38b8105046a00f4107401b830a073c14c8265010a0c12009c01100f60c5420083fb00160a5c05483cf0dd6004400284c905be1c9c39b83970abe12e430c85490b7e188c1178299039e008c0618099002617cc34f85110033125c01c40138a5a15ac35884d300aa0aac24b81a48023002c14b800500260a2c05483cf00ee0e6c18a87910d7e1a1439386eb0bce17642f0850707ba00542e780f501d6004410f8665019609cc37280fe802b0014145873f0d62134c155401380ee002c14b80a9079e001435f80130d0a13242dc85e107ba004423f401380ee002c14b80a9079e0e6c18a85d88017012c00280190dd60a6c0c384c900fe01ec00984c500160a1c2f982e50c460ee401586850bca0284381810e80171bac00c804b049e0a6c03f807b002613143068595030e002c31181e107721a1413b80a104be039c0cd805d007a17cc0f381b900b5004e00c86eb05360014264804b00fe01ec0c384c500260a1c2f982e50c460ee4015801480271bac00c818705361314127860d0b2a100400284c9009601fc03d800b0c460ee40158065002617cc00ac5e50de2038c17d4013800a1c342af83b9000a13242a483a50035002e1f38005046217cc386832901c200541d680130bf210c4005407f87960c54032807f07360e4c05087190dbd01fe18a83fb080218642ca860d00fe14fc1cb819d0cc501fe05080a504be066c161407b898a1852025c0190dd6001e26285bf030a061c111822f017a08ec15c81cf000e00140b081a90bf20bac0cb81ff0cde0c241a983588033012c0ed86eb00320dac2f3850702f5006602586eb000a132403b81e10bce17542c0850702f6173c386834900f6176403f8383077209dc00d854b00b611840ce82570372064400c820a80b70014386805b0c65006e1dc8383000a13242a48515064a118412b81b90036181203fc50702f6173c00285e102b2038400a85d10d8e04a42e3407b83c20f2c18a8277028a0b0c0ce863280ef1bac1fd80718c32179a025c04b0dd5001e0c38007052a16fc28381b08097061c2dc85e70c8e012a032c0ad04b5016e21384d880b30594066863280af13cc2bb404b8a0e0b52022c1cb042100de1e7828909220c7c13c40298c8e1b041f0803700520162020c48b07ba0ca407686f304be07bc1a3403f807e05a43014021864e0cfc2ab86b707ad006e26084e904d5006626f81d0802b147400d84a6801b032c3b78784800b1bac02d8005098a006400683d50516010400a85f305ae09ec065802102da03fc05486448043191414580150be60b5c3ca81b707aa010413d80cb0d4618342ca802104be043c0cd86fb03ca) (ReplayFast.packedGroup 5 0x8200ac001078e001400484030232024c13b83730d5e005c1b380ad08be125c3ac830e802309a40008005054616fc2f381cf045e06141328305017a060c0ab80110331003e00a800f052d005600284c900020f1c00480650806177408c82770b1217b43bd80930029003e007802380321652007c00f098a00041e38005099200242018119012601940ed85dd04ee173c1b58015803a00ac0a1834902e9003e0028001078e00240328403023209dc15185f30bce053414385f902861a1a004c6eb052e0024000800505ba0a8c26285810baa00142648001078e002414a82dd054605f410c872f01260b0438f82e705f605cc10f80d9036e16cc28640098dd600540028001050a0024264800f09be0b0438f85ef0a3a0afc30b841f0e5a0014000801d098a16040108361002f00041e383150111003e004872d001213142c08015001213142dc81cf02fa174411182cf00a6017c046837100020f1c1248285001e1c9c178852d0a46008418a833b0d5a005c0244021800a000400e81f70b72178401485d8801f00540be800500020a1400e80090142007c010808f004a04e41fd835b026a003c011819b043a0da42e8402380020f1c36f877700450096091872e804309a40be8001098a16e42e885e1039e088c01082cd059e0184028804d004a0394031834106fd008e0028001078e024c05785190a61005614280150002001426482c109be0074143825504e2147415f84a70372107c0a4818f054e082415b85290a9d00560048771001200142648001078e1cb400a825b0e4e0bc40118285003a00ac00c8632805707ec14381b904ae036a011c17d011e0e1c1ca83fb021a1cbc010c2b5098a15d200ac009002a00662628580802b0024396801f002a06740cf87790032023c2e7824f00ad007e26285d4803300142648001078e0a1c1a4819d033e024c3bc80950122019c13681dd058e0d84257846709ce0aa200ac015005a00c42c2828703cd0056142817d00020f1c36f80a1002a0e4c1fd813f00be001c3974015800a00041e3828706920c1c04983910696050c28f83610d261e1c22540138dbe0c0c13a4009800a00042ff82a30b4e17cc03c817d0b7e0a1c00c8008801705fc09b4007849a0e12000c2df0e821bac003800100160a0c1438285051603d428382970bce02ec0e9810f01be075c0414001801606040038001002a004c00cc5e706fa0a6c05d81370246043a00ac00b0302004c004c00503b6179c2fc829b0176074c02e85f30e1a129c138851d038e044406581b708361254247833d00761222000c00b0302001c16f80150012000400c835f0c1900260c082cb042e))) (q (q (ReplayFast.packedGroup 4 0x125424b811c800f00542628015001a002400284c90002173c2dc80f90ba2007403785e1056a002c050800703360144367857503ee176404d80990e1e1b5c33f82b900e6106c3c14007801a16e40e780068017073c005806100a2027c03185c7026a01b2005c2b5001615d2003c1a700be001a00ac001000a003415185bf0036179a006c6eb001e008c006400f803e1832006c00f04c2001400083c700120a2c049800d002a005c201827702da02a435986f50a5a03fc212876a802f13142e882cb0426085c159835d045a06d41c28123043e15d401385c6802b000400282a30bce099c2fc400f802a006400a84c5001d003600284c900020f1c004814b01260a2c160871f001a14b42a2852700860914034400d800a00041e3809300121ccc1458271094e033c006400b82461b5c02f800a801f001400083c700121ccc14585d5001e173a00ac00500020f1c00487330516165430685f3001f024c037834901f606e400680a3007d00360dc863280130a5c375800f001200142648001078e0034131872f002a00cc01685910b020cdc172858a802b00142648001078e1c7c16084030bba0464008c0930c7d00360078295000a0004151800d0362060c30d400f852e1bac00780110032003c008800500020f1c004840302320a1400e8015098a) (ReplayFast.packedGroup 3 0x98400480f900060054008837902e2112407f855f08ce108429a8012802300142648001078e1c7c1608010802b00142648001078e1c7c16084df0126001c13080090a5a1ab403583610a6605c422480ff08ca1084009c25d01b9000e00685b9000a132400080070016005c26f80090156028c0098003031a15ec2d983830116178432885d88027002405180ab000a137c00083c701261324009400b800e00340008005054616fc14981f0800f1bac0078023001200142648001078e005400384030152177435f84d70e26000400283c701260aaa003c015000e13140028001001a00242e785b901f200740e382710bc2)) (q (ReplayFast.packedGroup 2 0xe00084c50405000600786eb000e003400284c900020f1c001802f006615f42c8876f0c721944045858a8007001c1308009000a132400083c70126000c20180a90d3a19242ee86bf097e0c6426b80110a9a13b41648229044a03bc23586728007002c2628005099200041e380070016005c38f84df0126) (ReplayFast.packedGroup 0 0x1800103d1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288878 : (runProg 5 (evenMask 217) (s2288878,get4 s2288878 0) p2288878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h50 h54 h56 h58 h60 h64 h94 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u60 (R u56 (R u50 Z2658 50) 56) 60)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u56 (R u54 (R u50 Z2754 50) 54) 56)
  have u62 := (R u56 (R u54 (R u50 Z2764 50) 54) 56)
  have u38 := (R u56 (R u54 (R u50 Z2765 50) 54) 56)
  have u22 := (R u56 (R u54 (R u50 Z2766 50) 54) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288878 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1018,Z2336,(R Z4078 u32 32)⟩,⟨(R Z360 u136 136),(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),(R Z360 u136 136)⟩,⟨(R Z570 u140 140),(R Z1656 u94 94),Z3293,(R Z570 u140 140)⟩,⟨Z800,(R Z2061 u120 120),(R Z3903 u26 26),Z800⟩⟩,⟨⟨(R u65 Z64 65),Z1129,Z2388,Z4139⟩,⟨Z440,(R Z1444 u124 124),Z2850,Z440⟩,⟨Z628,Z1773,Z3351,Z628⟩,⟨(R (R Z885 u22 22) u26 26),(R Z2191 u171 171),(R Z3945 u32 32),(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z155,Z1182,(R (R Z2456 u64 64) u176 176),Z155⟩,⟨Z483,Z1568,(R (R (R u57 Z2929 57) u58 58) u185 185),Z483⟩,⟨Z705,Z1861,Z3469,Z705⟩,⟨Z926,(R u60 Z2231 60),(R (R Z3999 u22 22) u26 26),Z926⟩⟩,⟨⟨Z290,Z1341,(R u57 (R u50 Z2497 50) 57),Z290⟩,⟨Z523,Z1594,(R u57 Z3124 57),Z523⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),Z3666,(R u71 Z749 71)⟩,⟨Z982,Z2258,(R Z4026 u26 26),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1046 u5 5) u22 22) u53 53),Z2358,Z4088⟩,⟨(R u71 Z368 71),(R u60 Z1404 60),(R (R Z2646 u113 113) u123 123),(R u71 Z368 71)⟩,⟨Z577,(R u37 (R u1 Z1672 1) 37),(R (R Z3311 u120 120) u124 124),Z577⟩,⟨Z804,(R u57 Z2076 57),(R Z3909 u32 32),Z804⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1146 7),Z2395,Z4152⟩,⟨Z453,(R Z1471 u157 157),(R u56 (R u54 Z2863 54) 56),Z453⟩,⟨(R Z647 u69 69),Z1799,Z3385,(R Z647 u69 69)⟩,⟨Z901,Z2203,(R Z3961 u22 22),Z901⟩⟩,⟨⟨Z162,Z1210,(R (R Z2460 u64 64) u176 176),Z162⟩,⟨Z492,(R Z1574 u32 32),(R u60 (R u57 Z3000 57) 60),Z492⟩,⟨(R u7 Z716 7),Z1869,Z3517,(R u7 Z716 7)⟩,⟨Z945,Z2236,(R Z4008 u22 22),Z945⟩⟩,⟨⟨(R u7 Z314 7),(R Z1362 u155 155),(R u50 Z2551 50),(R u7 Z314 7)⟩,⟨Z535,Z1604,Z3227,Z535⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),Z3746,Z765⟩,⟨(R (R Z995 u52 52) u148 148),(R Z2270 u124 124),(R Z4033 u26 26),(R (R Z995 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1056,Z2370,Z4102⟩,⟨(R u1 Z389 1),Z1423,(R u101 Z2742 101),(R u1 Z389 1)⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),Z3320,Z596⟩,⟨(R Z833 u145 145),Z2135,Z3923,(R Z833 u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1163 71),Z2409,(R u7 (R u1 Z100 1) 7)⟩,⟨Z467,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2919 57),Z467⟩,⟨Z653,Z1818,Z3417,Z653⟩,⟨(R Z912 u114 114),(R (R Z2220 u105 105) u123 123),Z3967,(R Z912 u114 114)⟩⟩,⟨⟨Z182,Z1222,Z2469,Z182⟩,⟨Z497,Z1583,(R u57 Z3010 57),Z497⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z3601,(R u7 Z725 7)⟩,⟨Z952,(R u60 Z2240 60),(R Z4018 u26 26),Z952⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1366 u155 155),Z2606,(R u71 (R Z333 u69 69) 71)⟩,⟨Z546,Z1639,(R (R Z3235 u64 64) u191 191),Z546⟩,⟨Z776,Z2011,Z3756,Z776⟩,⟨Z1000,(R u37 Z2278 37),Z4037,Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1124 u94 94) u118 118),Z2377,(R Z4128 u62 62)⟩,⟨(R u65 Z415 65),Z1431,(R u56 Z2813 56),(R u65 Z415 65)⟩,⟨Z602,(R u50 Z1732 50),Z3324,Z602⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2142 u58 58) u170 170),Z3938,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1171 71),Z2418,(R u71 (R u65 Z126 65) 71)⟩,⟨Z477,Z1553,(R u57 Z2924 57),Z477⟩,⟨(R Z701 u94 94),(R (R Z1843 u52 52) u164 164),Z3430,(R Z701 u94 94)⟩,⟨Z919,(R u60 Z2226 60),(R Z3981 u26 26),Z919⟩⟩,⟨⟨Z187,(R u57 Z1251 57),Z2484,Z187⟩,⟨Z512,Z1588,(R u57 Z3014 57),Z512⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),Z3645,(R u71 Z742 71)⟩,⟨Z968,Z2250,(R Z4022 u26 26),Z968⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1389 u89 89) u123 123),(R (R Z2618 u52 52) u179 179),(R u7 Z341 7)⟩,⟨Z552,Z1651,(R (R Z3259 u123 123) u125 125),Z552⟩,⟨Z790,(R u56 Z2031 56),Z3868,Z790⟩,⟨Z1008,(R u101 Z2317 101),(R Z4063 u62 62),Z1008⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1021,Z2342,Z4080⟩,⟨(R u71 Z361 71),Z1394,(R Z2643 u113 113),(R u71 Z361 71)⟩,⟨(R Z571 u140 140),Z1657,Z3294,(R Z571 u140 140)⟩,⟨Z801,(R u57 Z2067 57),(R Z3904 u26 26),Z801⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1137 7),Z2389,(R Z4145 u62 62)⟩,⟨Z444,Z1447,(R Z2853 u120 120),Z444⟩,⟨Z631,Z1787,Z3352,Z631⟩,⟨Z891,(R Z2193 u171 171),Z3951,Z891⟩⟩,⟨⟨Z158,(R u56 Z1189 56),(R Z2457 u176 176),Z158⟩,⟨Z488,Z1569,(R u122 (R u121 Z2978 121) 122),Z488⟩,⟨(R u7 Z710 7),Z1866,Z3495,(R u7 Z710 7)⟩,⟨Z932,(R u60 Z2233 60),(R Z4000 u22 22),Z932⟩⟩,⟨⟨Z293,Z1347,(R u57 Z2503 57),Z293⟩,⟨Z525,Z1595,(R (R (R Z3208 u94 94) u118 118) u125 125),Z525⟩,⟨Z758,(R u37 (R u7 Z1971 7) 37),Z3670,Z758⟩,⟨(R Z991 u148 148),Z2262,(R Z4027 u26 26),(R Z991 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1047 u5 5) u22 22) u53 53),Z2359,Z4089⟩,⟨(R u71 Z369 71),(R u60 Z1414 60),Z2683,(R u71 Z369 71)⟩,⟨Z579,(R u37 (R u1 Z1677 1) 37),(R (R Z3315 u120 120) u124 124),Z579⟩,⟨Z811,(R u57 Z2080 57),Z3915,Z811⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),Z2401,(R Z4160 u62 62)⟩,⟨Z455,(R Z1472 u157 157),(R u56 Z2869 56),Z455⟩,⟨(R Z649 u69 69),Z1813,Z3386,(R Z649 u69 69)⟩,⟨Z902,Z2214,(R Z3962 u26 26),Z902⟩⟩,⟨⟨Z164,Z1213,(R (R Z2461 u64 64) u176 176),Z164⟩,⟨Z493,Z1580,(R u60 (R u57 Z3001 57) 60),Z493⟩,⟨(R u7 Z720 7),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3521,(R u7 Z720 7)⟩,⟨Z947,(R u60 Z2237 60),(R (R Z4015 u22 22) u62 62),Z947⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1363 u155 155),(R u54 (R u50 Z2560 50) 54),(R u7 (R Z317 u5 5) 7)⟩,⟨Z538,Z1605,(R (R Z3232 u64 64) u191 191),Z538⟩,⟨Z769,(R u101 (R u71 Z1997 71) 101),Z3752,Z769⟩,⟨(R (R Z996 u52 52) u148 148),(R Z2273 u124 124),Z4034,(R (R Z996 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1058,Z2371,Z4105⟩,⟨(R u1 Z392 1),Z1425,(R (R (R Z2748 u113 113) u118 118) u125 125),(R u1 Z392 1)⟩,⟨Z597,Z1712,Z3321,Z597⟩,⟨(R u65 Z840 65),(R (R Z2138 u58 58) u170 170),Z3924,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1165 71),Z2411,(R u7 (R u1 Z101 1) 7)⟩,⟨Z469,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2921 57),Z469⟩,⟨Z662,Z1819,Z3424,Z662⟩,⟨(R Z914 u114 114),(R (R Z2222 u105 105) u123 123),Z3970,(R Z914 u114 114)⟩⟩,⟨⟨Z184,Z1225,Z2473,Z184⟩,⟨Z499,Z1584,(R u57 Z3011 57),Z499⟩,⟨(R Z728 u143 143),(R u101 Z1898 101),Z3610,(R Z728 u143 143)⟩,⟨Z958,Z2241,(R (R Z4019 u26 26) u32 32),Z958⟩⟩,⟨⟨Z334,Z1373,Z2613,Z334⟩,⟨Z547,Z1641,(R (R Z3236 u64 64) u191 191),Z547⟩,⟨(R Z779 u32 32),(R u56 Z2028 56),Z3823,(R Z779 u32 32)⟩,⟨Z1001,(R u37 Z2291 37),(R Z4048 u62 62),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1126 u94 94) u118 118),Z2382,(R Z4129 u62 62)⟩,⟨(R u65 Z418 65),Z1432,(R u56 Z2815 56),(R u65 Z418 65)⟩,⟨Z609,Z1753,Z3325,Z609⟩,⟨Z864,(R (R Z2143 u58 58) u170 170),Z3939,Z864⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1172 71),Z2424,(R u71 (R u65 Z127 65) 71)⟩,⟨Z478,Z1564,(R u57 Z2925 57),Z478⟩,⟨(R Z702 u94 94),(R (R Z1844 u52 52) u164 164),Z3443,(R Z702 u94 94)⟩,⟨Z921,Z2227,Z3983,Z921⟩⟩,⟨⟨Z247,(R u57 Z1253 57),Z2485,Z247⟩,⟨Z515,Z1589,(R u57 Z3015 57),Z515⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),Z3651,(R u71 Z745 71)⟩,⟨Z970,Z2253,(R Z4023 u26 26),Z970⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1390 u89 89) u123 123),(R (R Z2619 u52 52) u179 179),(R u7 Z342 7)⟩,⟨Z557,(R Z1653 u94 94),(R (R Z3260 u123 123) u125 125),Z557⟩,⟨Z794,(R Z2033 u38 38),Z3898,Z794⟩,⟨Z1009,Z2329,(R Z4070 u32 32),Z1009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1022,(R (R Z2353 u38 38) u62 62),Z4086⟩,⟨(R u71 Z362 71),Z1402,(R (R Z2644 u113 113) u123 123),(R u71 Z362 71)⟩,⟨(R Z572 u140 140),(R Z1658 u94 94),Z3300,(R Z572 u140 140)⟩,⟨Z802,(R u57 Z2070 57),Z3905,Z802⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1143 7),Z2392,Z4146⟩,⟨Z447,(R Z1469 u157 157),(R Z2855 u120 120),Z447⟩,⟨Z635,Z1788,Z3382,Z635⟩,⟨Z892,(R Z2194 u171 171),Z3953,Z892⟩⟩,⟨⟨Z159,(R u56 Z1201 56),(R (R Z2458 u64 64) u176 176),Z159⟩,⟨Z489,Z1571,(R u122 (R u121 Z2979 121) 122),Z489⟩,⟨(R u7 Z713 7),Z1867,Z3500,(R u7 Z713 7)⟩,⟨Z935,Z2234,(R Z4001 u22 22),Z935⟩⟩,⟨⟨(R u7 Z304 7),Z1353,(R u54 (R u50 Z2547 50) 54),(R u7 Z304 7)⟩,⟨Z526,Z1597,Z3211,Z526⟩,⟨Z759,(R u37 (R u7 Z1973 7) 37),Z3690,Z759⟩,⟨(R (R Z992 u52 52) u148 148),Z2264,(R Z4029 u26 26),(R (R Z992 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1051,Z2365,(R Z4099 u62 62)⟩,⟨Z386,Z1421,(R (R (R Z2694 u114 114) u120 120) u124 124),Z386⟩,⟨Z593,(R u37 (R u1 Z1678 1) 37),Z3317,Z593⟩,⟨(R u1 Z814 1),Z2117,Z3916,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),Z2404,(R Z4167 u62 62)⟩,⟨Z458,(R Z1473 u157 157),(R u56 (R u54 Z2875 54) 56),Z458⟩,⟨(R Z651 u69 69),Z1814,Z3388,(R Z651 u69 69)⟩,⟨Z904,(R (R Z2217 u105 105) u123 123),Z3963,Z904⟩⟩,⟨⟨Z179,Z1219,Z2464,Z179⟩,⟨Z494,Z1581,(R u60 (R u57 Z3002 57) 60),Z494⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),Z3524,(R u7 Z722 7)⟩,⟨Z948,Z2238,(R Z4016 u22 22),Z948⟩⟩,⟨⟨(R u71 Z320 71),(R Z1364 u155 155),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u71 Z320 71)⟩,⟨Z540,Z1637,(R (R Z3233 u64 64) u191 191),Z540⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3753,Z771⟩,⟨Z997,(R Z2275 u124 124),(R Z4035 u32 32),Z997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1074 u69 69),Z2375,(R Z4112 u62 62)⟩,⟨(R u1 Z395 1),Z1426,Z2806,(R u1 Z395 1)⟩,⟨Z598,(R u50 Z1726 50),Z3322,Z598⟩,⟨(R u65 Z843 65),(R (R Z2140 u58 58) u170 170),(R Z3935 u62 62),(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1167 71),Z2414,(R u71 (R u65 Z115 65) 71)⟩,⟨Z470,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2922 57),Z470⟩,⟨(R Z674 u142 142),(R (R Z1839 u52 52) u164 164),Z3425,(R Z674 u142 142)⟩,⟨(R Z916 u114 114),Z2223,Z3972,(R Z916 u114 114)⟩⟩,⟨⟨Z185,(R u57 Z1248 57),Z2478,Z185⟩,⟨Z503,Z1585,(R u57 Z3012 57),Z503⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z3613,(R u71 Z736 71)⟩,⟨Z961,(R u60 Z2242 60),(R Z4020 u26 26),Z961⟩⟩,⟨⟨(R u7 Z339 7),Z1384,(R (R Z2615 u52 52) u179 179),(R u7 Z339 7)⟩,⟨Z548,Z1642,Z3257,Z548⟩,⟨(R Z782 u32 32),Z2029,Z3854,(R Z782 u32 32)⟩,⟨Z1002,(R Z2299 u173 173),Z4056,Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1127 u94 94) u118 118),Z2383,Z4132⟩,⟨(R u65 Z424 65),Z1434,Z2843,(R u65 Z424 65)⟩,⟨(R Z620 u5 5),(R Z1763 u114 114),Z3327,(R Z620 u5 5)⟩,⟨(R u50 Z868 50),(R Z2165 u105 105),(R Z3942 u26 26),(R u50 Z868 50)⟩⟩,⟨⟨Z141,(R u71 Z1175 71),Z2430,Z141⟩,⟨Z480,Z1565,(R u57 Z2926 57),Z480⟩,⟨(R Z703 u94 94),Z1852,Z3445,(R Z703 u94 94)⟩,⟨Z922,Z2228,(R Z3984 u32 32),Z922⟩⟩,⟨⟨Z285,(R u57 Z1254 57),Z2486,Z285⟩,⟨Z519,Z1590,(R u57 Z3117 57),Z519⟩,⟨(R u71 Z746 71),(R u101 Z1933 101),Z3663,(R u71 Z746 71)⟩,⟨Z971,Z2254,(R Z4024 u26 26),Z971⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1391 u89 89) u123 123),Z2639,(R u7 Z343 7)⟩,⟨Z558,(R Z1654 u94 94),(R Z3262 u123 123),Z558⟩,⟨Z796,Z2055,Z3899,Z796⟩,⟨Z1010,Z2330,(R Z4072 u32 32),Z1010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1023,(R (R Z2354 u38 38) u62 62),Z4087⟩,⟨(R u71 Z364 71),(R u60 Z1403 60),(R Z2645 u123 123),(R u71 Z364 71)⟩,⟨Z573,(R u37 (R u1 Z1666 1) 37),Z3306,Z573⟩,⟨Z803,(R u57 Z2074 57),Z3906,Z803⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1145 7),Z2394,(R Z4151 u62 62)⟩,⟨Z451,(R Z1470 u157 157),(R Z2856 u120 120),Z451⟩,⟨Z637,Z1791,Z3384,Z637⟩,⟨Z895,(R Z2195 u171 171),(R Z3958 u62 62),Z895⟩⟩,⟨⟨Z161,Z1209,(R (R Z2459 u64 64) u176 176),Z161⟩,⟨Z491,Z1572,(R u122 (R u121 Z2982 121) 122),Z491⟩,⟨(R u7 Z714 7),Z1868,Z3505,(R u7 Z714 7)⟩,⟨Z943,(R u60 Z2235 60),(R Z4004 u22 22),Z943⟩⟩,⟨⟨(R u7 Z305 7),Z1358,(R u54 (R u50 Z2548 50) 54),(R u7 Z305 7)⟩,⟨Z529,Z1598,Z3226,Z529⟩,⟨Z762,(R u37 (R u7 Z1974 7) 37),Z3742,Z762⟩,⟨(R (R Z994 u52 52) u148 148),Z2267,(R (R Z4032 u26 26) u62 62),(R (R Z994 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1054,Z2369,(R Z4100 u62 62)⟩,⟨Z387,Z1422,(R (R (R Z2699 u114 114) u120 120) u124 124),Z387⟩,⟨Z595,(R u101 (R u65 Z1692 65) 101),Z3319,Z595⟩,⟨(R u1 Z823 1),Z2126,Z3922,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1161 71),Z2408,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z461 u26 26),(R (R Z1494 u89 89) u94 94),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z461 u26 26)⟩,⟨Z652,Z1817,Z3390,Z652⟩,⟨Z907,(R (R Z2219 u105 105) u123 123),Z3964,Z907⟩⟩,⟨⟨Z181,Z1220,Z2465,Z181⟩,⟨Z496,Z1582,(R u60 (R u57 Z3003 57) 60),Z496⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z3598,(R u7 Z723 7)⟩,⟨Z950,(R u60 Z2239 60),(R Z4017 u26 26),Z950⟩⟩,⟨⟨(R u71 Z321 71),(R Z1365 u155 155),Z2594,(R u71 Z321 71)⟩,⟨Z544,Z1638,(R (R Z3234 u64 64) u191 191),Z544⟩,⟨Z773,(R u101 (R u71 Z2000 71) 101),Z3754,Z773⟩,⟨Z999,Z2276,Z4036,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1075 u69 69),Z2376,Z4118⟩,⟨(R u1 Z398 1),Z1428,(R u56 Z2811 56),(R u1 Z398 1)⟩,⟨Z599,Z1727,Z3323,Z599⟩,⟨(R u65 Z849 65),(R (R Z2141 u58 58) u170 170),(R Z3936 u62 62),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1169 71),Z2415,(R u71 (R u65 Z125 65) 71)⟩,⟨Z472,(R (R (R (R Z1526 u22 22) u26 26) u32 32) u62 62),(R u57 Z2923 57),Z472⟩,⟨(R Z699 u94 94),(R (R Z1842 u52 52) u164 164),Z3427,(R Z699 u94 94)⟩,⟨Z917,Z2224,(R Z3978 u62 62),Z917⟩⟩,⟨⟨Z186,(R u57 Z1250 57),Z2482,Z186⟩,⟨Z509,Z1586,(R u57 Z3013 57),Z509⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z3644,(R u71 Z739 71)⟩,⟨Z966,(R u60 Z2243 60),(R Z4021 u26 26),Z966⟩⟩,⟨⟨(R u7 Z340 7),(R Z1388 u89 89),(R (R Z2616 u52 52) u179 179),(R u7 Z340 7)⟩,⟨Z551,Z1650,(R (R Z3258 u123 123) u125 125),Z551⟩,⟨Z787,(R u56 Z2030 56),Z3866,Z787⟩,⟨Z1003,(R u101 Z2304 101),Z4057,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1128 u94 94) u118 118),Z2385,(R Z4138 u62 62)⟩,⟨(R (R Z436 u89 89) u105 105),Z1437,Z2847,(R (R Z436 u89 89) u105 105)⟩,⟨(R Z621 u5 5),Z1765,Z3328,(R Z621 u5 5)⟩,⟨(R u50 Z880 50),Z2170,Z3944,(R u50 Z880 50)⟩⟩,⟨⟨Z153,Z1177,Z2435,Z153⟩,⟨Z481,Z1566,(R u57 Z2928 57),Z481⟩,⟨(R Z704 u94 94),Z1853,Z3446,(R Z704 u94 94)⟩,⟨Z924,(R u60 Z2229 60),(R Z3997 u62 62),Z924⟩⟩,⟨⟨Z287,(R (R Z1335 u89 89) u94 94),(R u57 (R u50 Z2490 50) 57),Z287⟩,⟨Z522,Z1591,(R u57 Z3118 57),Z522⟩,⟨(R u71 Z748 71),(R u101 Z1940 101),Z3665,(R u71 Z748 71)⟩,⟨Z976,Z2256,(R Z4025 u26 26),Z976⟩⟩,⟨⟨(R u7 Z344 7),(R Z1392 u123 123),(R (R Z2641 u113 113) u123 123),(R u7 Z344 7)⟩,⟨(R Z569 u140 140),(R Z1655 u94 94),(R (R Z3263 u123 123) u125 125),(R Z569 u140 140)⟩,⟨Z798,(R Z2058 u120 120),(R Z3902 u22 22),Z798⟩,⟨Z1017,Z2333,(R (R Z4077 u32 32) u62 62),Z1017⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2288878 ok2288878)
