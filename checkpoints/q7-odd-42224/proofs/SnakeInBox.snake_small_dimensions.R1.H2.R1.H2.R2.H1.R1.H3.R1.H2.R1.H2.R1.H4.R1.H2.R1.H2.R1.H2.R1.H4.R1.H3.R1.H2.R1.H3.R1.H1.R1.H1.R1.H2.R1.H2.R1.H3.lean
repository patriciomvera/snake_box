import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126455112319016) (lf 286727) (lf 286727)) (lf 26940786647049) (lf 98531217821735768159698950) (lf 69826572574823)) (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 62128917192781) (lf 1007675)) (node (lf 7969822186296669536392) (lf 12819161239) (lf 6241869909) (lf 3211543)) (node (lf 53328528777241) (lf 69823350956063) (lf 876643) (lf 3211631))) (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 128107668971721) (lf 140203773452463)) (node (node (lf 14027071633) (lf 131955757547606) (lf 14027071633) (lf 14027071633)) (lf 62125695688749) (lf 6107619411) (lf 69826438225983)) (node (lf 33537319477269) (lf 12953526425) (lf 121510666272924) (lf 3309863)) (node (lf 123708011454623) (lf 12819325087) (lf 531485236082032678) (lf 688135))) (node (node (node (lf 92919001391241) (lf 13893107776) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1925325) (lf 141303419363537)) (node (lf 10537345173) (lf 91882494649641645491191824) (lf 531476438915268630) (lf 141304358772929)) (node (lf 8117414157133615939724) (lf 105015911211163) (lf 123710025195735) (lf 3309885)) (node (lf 2617548835) (lf 292768064666533936) (lf 1925227) (lf 10201235480))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884139) (lf 14832738501) (lf 1007715)) (node (lf 13745439023113) (lf 132504104607889) (lf 6376104027) (lf 3211529)) (node (lf 12819112095) (lf 12953559227) (lf 53332488618016) (lf 3260747)) (node (lf 1417381) (lf 9445602263833815416992) (lf 925805) (lf 117658213859356)))) (node (node (node (node (lf 1155209) (lf 102266124582956) (lf 1155209) (lf 1155209)) (lf 252224121671548936) (lf 126458200178887) (lf 69826438324271)) (node (node (lf 3288473609) (lf 983119) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 101553310987325458780586000) (lf 8255266875)) (node (lf 32437539397651) (lf 12349390998) (lf 53332555767837) (lf 3195163)) (node (lf 35736342700049) (lf 11732696719620923834398) (lf 7315677253) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 32438613270563) (lf 7969930299079227113608) (lf 62129856946257)) (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (lf 35737416605737) (lf 51132995624981) (lf 572024230268092478)) (node (lf 3394345040695296950284) (lf 12416524441) (lf 69825498701915) (lf 3309867)) (node (lf 106113677893777) (lf 17114325167) (lf 130857454854310) (lf 16107044871))) (node (node (node (lf 900812294652559497) (lf 126456722931776) (lf 900812294652559497) (lf 900812294652559497)) (lf 59927477755949) (lf 128657491869900) (lf 141303419314385)) (node (lf 1237015) (lf 106114751783081) (lf 122060287959190) (lf 141304291655872)) (node (lf 2214846491) (lf 103366643761306) (lf 140202699612375) (lf 3277119)) (node (lf 3422871587) (lf 292766964886405152) (lf 7449960491) (lf 131951596797976))) (node (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 15906480269) (lf 811059)) (node (lf 252219172996694036) (lf 8855301943827497287824) (lf 6376087635) (lf 3195149)) (node (lf 14966579355) (lf 12685107357) (lf 123710025212065) (lf 3211601)) (node (lf 56628003282983) (lf 811075) (lf 7584194605) (lf 10469965852)))) (node (node (node (node (lf 1220749) (lf 11543371820) (lf 1220749) (lf 1220749)) (lf 128104447402149) (lf 44535120437257) (lf 110621361574202983892762670)) (node (node (lf 5436219409) (lf 14362001492) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 132505178579089) (lf 8255152189)) (node (lf 102815008792731) (lf 35737953443865) (lf 51132995575837) (lf 3211553)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 7248560196) (lf 10469212167))) (node (node (node (lf 9740205143287027277830) (lf 123157785346106) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 62129789829200)) (node (node (lf 3025491222364862709779) (lf 15436021862) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446957) (lf 50583239802900) (lf 140203773386943)) (node (lf 88521223397525) (lf 34638710399019) (lf 69825498701855) (lf 3309873)) (node (lf 123705863905425) (lf 35738356260921) (lf 132506789404873) (lf 92369177608216))) (node (node (node (lf 10537279629) (lf 13422362691) (lf 10537279629) (lf 10537279629)) (lf 3984766960640735870988) (lf 5436448781) (lf 8892402629997261095088)) (node (lf 10256524826167014998022) (lf 97318390276241) (lf 123709622509721) (lf 3195139)) (node (lf 2080595991) (lf 35738222026781) (lf 1843297) (lf 3227973)) (node (lf 24741763391523) (lf 141300197744817) (lf 16040943787) (lf 94568469331996))) (node (node (node (lf 647199) (lf 13422755912) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 647239) (lf 8121147495)) (node (lf 119307280507029) (lf 1548473) (lf 14967087323) (lf 3244303)) (node (lf 1318945) (lf 106115557073053) (lf 141302345441441) (lf 3342673)) (node (lf 127005338443943) (lf 5704884293) (lf 132507057873069) (lf 105564391079976)))) (node (node (node (node (lf 1613973) (lf 123156845821996) (lf 1613973) (lf 1613973)) (lf 128105521160329) (lf 43985364615176) (lf 140203907735783)) (node (node (lf 10805715081) (lf 983124) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 132506252353681) (lf 8188035132)) (node (lf 119859250970779) (lf 1581241) (lf 123709890977949) (lf 3178789)) (node (lf 106113677910173) (lf 17114341567) (lf 1892455) (lf 12885426183))) (node (node (node (lf 13490069641) (lf 139650460008506) (lf 13490069641) (lf 13490069641)) (lf 129205167038635) (lf 876611) (lf 62129655382064)) (node (node (lf 46731190509587) (lf 17046683768) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 1761367) (lf 1153061708313116862)) (node (lf 121506572230797) (lf 4501284810151336230938) (lf 69825364418591) (lf 3277107)) (node (lf 8265006124671624773784) (lf 35738356228129) (lf 131957033582792) (lf 10201096216))) (node (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 103915460059301) (lf 6241755149) (lf 1007735)) (node (lf 14429708439) (lf 132503030833297) (lf 123159866687640) (lf 3285391)) (node (lf 6375596055) (lf 4362575917) (lf 53332555735073) (lf 3342663)) (node (lf 1315075283132653602) (lf 9445602264933595545776) (lf 7584194667) (lf 109961632350236))) (node (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 1695943) (lf 7986798679)) (node (lf 119307280507017) (lf 1548437) (lf 1810525) (lf 3178773)) (node (lf 53328528793625) (lf 35738356244527) (lf 9445746397716005126304) (lf 3244383)) (node (lf 1384489) (lf 1630279) (lf 1957999) (lf 13892911144))))) (node (node (node (node (node (lf 286739) (lf 131952670539816) (lf 286739) (lf 286739)) (lf 2066251531580122365960) (lf 127008023060679) (lf 62129856897071)) (node (node (lf 113261375897744) (lf 15436734566) (lf 113261375897744) (lf 113261375897744)) (lf 7449468967) (lf 62128917192777) (lf 8523833451)) (node (lf 7969822190145161576584) (lf 104465954029718) (lf 51133398294557) (lf 3227927)) (node (lf 35736342732817) (lf 69823216705583) (lf 811043) (lf 3285391))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 119311039013001) (lf 8855513644349823500462)) (node (node (lf 14027202705) (lf 14362280022) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 5839151123) (lf 572024230805094494)) (node (lf 51131384602653) (lf 12416524441) (lf 123160135041180) (lf 3326247)) (node (lf 88521223381137) (lf 17114325179) (lf 4353927053985891008550) (lf 14362001415))) (node (node (node (lf 110511187435657) (lf 12885590080) (lf 110511187435657) (lf 110511187435657)) (lf 33538124898341) (lf 1794255) (lf 141303419363505)) (node (lf 10537345173) (lf 97318524526761) (lf 122610110881991) (lf 141303419248833)) (node (lf 8117414155484147122316) (lf 855787295844155546) (lf 140202833862875) (lf 3326269)) (node (lf 2885984291) (lf 292768064666533920) (lf 7449976939) (lf 117657945423896))) (node (node (node (lf 139271) (lf 13422420040) (lf 139271) (lf 139271)) (lf 130303739125901) (lf 15906480325) (lf 1007699)) (node (lf 18143619768329) (lf 7084346957107568115856) (lf 6241869907) (lf 3227913)) (node (lf 14966595743) (lf 106115557187757) (lf 123710025212121) (lf 3293515)) (node (lf 1368103) (lf 565315) (lf 7584194637) (lf 123155772080156)))) (node (node (node (node (lf 1220745) (lf 105564659515436) (lf 1220745) (lf 1220745)) (lf 252227970163589128) (lf 1646665) (lf 69826438291503)) (node (node (lf 5435957257) (lf 1695864) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 101553901283135817486237712) (lf 8255135803)) (node (lf 10404224882845128286226) (lf 104465954029718) (lf 6510321741) (lf 3277083)) (node (lf 53328528744465) (lf 11732696719070832476190) (lf 7315677221) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 8560226109437932765320) (lf 62129856946225)) (node (node (lf 1812127763) (lf 15033368672) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 46734814781461) (lf 572022031244836926)) (node (lf 3394471143134332141588) (lf 106115288604825) (lf 53332690034719) (lf 3326251)) (node (lf 123705863938193) (lf 17114325151) (lf 1071984270166769830) (lf 983047))) (node (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (lf 2213825486369090469900) (lf 5436448837) (lf 141303419314353)) (node (lf 17044108140563) (lf 132503030849705) (lf 118761685827734) (lf 141303352131776)) (node (lf 2214846487) (lf 104466155389082) (lf 8265145767599913156766) (lf 3309887)) (node (lf 6644129827) (lf 106115691421873) (lf 4501501009324950700074) (lf 10201530392))) (node (node (node (lf 253959) (lf 123158724870216) (lf 253959) (lf 253959)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 679987)) (node (lf 252215324504653832) (lf 3959840803) (lf 8255168603) (lf 3326221)) (node (lf 12819095703) (lf 103916399599773) (lf 141302345490593) (lf 3244369)) (node (lf 10846892702916925472774) (lf 1613893) (lf 893005) (lf 139648446742556)))) (node (node (node (node (lf 1351821) (lf 13892943916) (lf 1351821) (lf 1351821)) (lf 97318121824393) (lf 43985364631620) (lf 132507192090855)) (node (node (lf 10805715085) (lf 15033172052) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 132506252353737) (lf 7315628093)) (node (lf 120409073885339) (lf 66524816023593) (lf 6241820701) (lf 3277089)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 7248560164) (lf 11274616839))) (node (node (node (lf 9740205152083120300038) (lf 126456320278586) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10994736881380318601250) (lf 647245) (lf 62129789829168)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 46734747664404) (lf 140754603065566)) (node (lf 88521223397517) (lf 34638710399003) (lf 69825364451415) (lf 3326257)) (node (lf 123708011454617) (lf 35738356260913) (lf 132506789404841) (lf 94568200896536))) (node (node (node (lf 11611021453) (lf 1695811) (lf 11611021453) (lf 11611021453)) (lf 97318390292645) (lf 6241755205) (lf 9445818464107209818288)) (node (lf 10256777031044682629126) (lf 132503030833321) (lf 119311441666201) (lf 3227907)) (node (lf 4228112411) (lf 4362575931) (lf 53332690051153) (lf 3211591)) (node (lf 2751766563) (lf 141300197744801) (lf 130857723322538) (lf 102265050841116))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 1433647) (lf 778319) (lf 8121147479)) (node (lf 88520954929289) (lf 12416491669) (lf 14832853147) (lf 3260687)) (node (lf 35736342749213) (lf 12684992669) (lf 9445746397716005191888) (lf 3195219)) (node (lf 15503532199) (lf 11953868503918762827842) (lf 132507057627309) (lf 11274838056)))) (node (node (node (node (lf 1613989) (lf 126455380754476) (lf 1613989) (lf 1613989)) (lf 6789194545579406164104) (lf 128107668906183) (lf 132507192058031)) (node (node (lf 11879456905) (lf 17046683732) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 5839167571) (lf 67077457805372)) (node (lf 1286173) (lf 1515689) (lf 123709890863261) (lf 3227941)) (node (lf 123705863954589) (lf 140200686117039) (lf 531485236082262086) (lf 548871))) (node (node (node (lf 11342651529) (lf 12885450816) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 12175328519692063703106) (lf 141303419363565)) (node (lf 46731190542357) (lf 62126769446929) (lf 531476438915366982) (lf 140203706269886)) (node (lf 6936696433977169445004) (lf 4501284810151336165402) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 131957033582760) (lf 109961363914776))) (node (node (node (lf 11611119757) (lf 15435874371) (lf 11611119757) (lf 11611119757)) (lf 95119232770189) (lf 14027432133) (lf 974947)) (node (lf 117658348617879) (lf 106114751733905) (lf 119311374549144) (lf 3326211)) (node (lf 6375858207) (lf 4362575901) (lf 53332622934096) (lf 3162443)) (node (lf 11611218085) (lf 9445602264933595545760) (lf 893035) (lf 10469629980))) (node (node (node (lf 1695889) (lf 14362992726) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 1827023) (lf 1040507)) (node (lf 119309428072601) (lf 1351829) (lf 53332555817045) (lf 3227925)) (node (lf 53330676293663) (lf 35738356244511) (lf 9445746397715736690848) (lf 3277151)) (node (lf 26940786663461) (lf 56630687899719) (lf 62129856929895) (lf 11274977320))))) (node (node (node (node (node (lf 548883) (lf 11275272232) (lf 548883) (lf 548883)) (lf 252227970163589156) (lf 117661570236615) (lf 69826572574767)) (node (node (lf 1187857) (lf 16107044943) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 53331750363153) (lf 8523833435)) (node (lf 7969822190145161560200) (lf 12752191654) (lf 6241869853) (lf 3277079)) (node (lf 53328528777233) (lf 69823216705567) (lf 7181492323) (lf 3309935))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 1400875) (lf 128107668906121) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 572024230805094462)) (node (lf 51131384569877) (lf 12953526441) (lf 1826911) (lf 3195179)) (node (lf 106113677893785) (lf 140200551866543) (lf 131407143297191) (lf 15033171975))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 33538393350181) (lf 1925327) (lf 132507191877809)) (node (lf 1253525) (lf 106114751783085) (lf 122060287959238) (lf 141304291786976)) (node (lf 8117414157133615890572) (lf 104466222637226) (lf 140202833862871) (lf 3211583)) (node (lf 3422855203) (lf 292768064666468384) (lf 7315742763) (lf 123155503644696))) (node (node (node (lf 253969) (lf 13893173320) (lf 253969) (lf 253969)) (lf 97318390243469) (lf 15906611405) (lf 1007667)) (node (lf 18143619751945) (lf 8855234388183685070992) (lf 8255152219) (lf 3326217)) (node (lf 10671579287) (lf 106115557187741) (lf 123710025212113) (lf 3342667)) (node (lf 25841275035683) (lf 581699) (lf 7584194605) (lf 126454307012636)))) (node (node (node (node (lf 1351817) (lf 11543273516) (lf 1351817) (lf 1351817)) (lf 252227970163572744) (lf 44535120453701) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 17046683727) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 101553901350691461298487312) (lf 8255283293)) (node (lf 10404368998033204142098) (lf 12752044182) (lf 6510321693) (lf 3326235)) (node (lf 53330676293657) (lf 12953575611) (lf 6644342821) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 12482936890) (lf 40134926016521) (lf 40134926016521)) (lf 32438747488291) (lf 8560262138234951729288) (lf 62129856716849)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 51132995510293) (lf 141304358887647)) (node (lf 3394471143134332141580) (lf 1531963) (lf 69825498701911) (lf 3178801)) (node (lf 123708011454621) (lf 9371810785588751483038) (lf 127558852591782) (lf 17046683655))) (node (node (node (lf 1207006483456327693) (lf 12885884992) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 3984712917445207425036) (lf 6241787981) (lf 9445818464107210014928)) (node (lf 47830433718291) (lf 132504104607919) (lf 122060220711062) (lf 3162371)) (node (lf 4228128799) (lf 1548349) (lf 9371954918371161129118) (lf 3350935)) (node (lf 3615787041520735256611) (lf 141300197744829) (lf 16040960235) (lf 139648178307096))) (node (node (node (lf 385031) (lf 126457259802696) (lf 385031) (lf 385031)) (lf 8707709976289488486540) (lf 1695823) (lf 549504032302579762)) (node (lf 252219172996694024) (lf 3959840787) (lf 6376087579) (lf 3162383)) (node (lf 14966579351) (lf 12953559213) (lf 141302345474265) (lf 3260753)) (node (lf 10847144907794593103878) (lf 5167980613) (lf 892973) (lf 94569274638376)))) (node (node (node (node (lf 1613965) (lf 11543412780) (lf 1613965) (lf 1613965)) (lf 128104984289447) (lf 40136872591368) (lf 140203907735787)) (node (node (lf 11879456909) (lf 15435874388) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 123709085524113) (lf 8188166236)) (node (lf 120409073901723) (lf 66524816023577) (lf 6241755165) (lf 3293473)) (node (lf 87046201075363972919820304) (lf 12953575599) (lf 6577225764) (lf 11543085063))) (node (node (node (lf 10268844169) (lf 131953878499386) (lf 10268844169) (lf 10268844169)) (lf 102816082665643) (lf 745551) (lf 508967238280806448)) (node (node (lf 15944596496403) (lf 16107110512) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 414377900465750036) (lf 140754603065534)) (node (lf 121506840682651) (lf 33539064487979) (lf 52232909938719) (lf 3195187)) (node (lf 123708011454609) (lf 35738356260897) (lf 128108608430249) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 688195) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 7315497029) (lf 9445818464106941382832)) (node (lf 10671562903) (lf 106114751766673) (lf 123709622395033) (lf 3252619)) (node (lf 6375596059) (lf 4094124077) (lf 53332690051105) (lf 3227975)) (node (lf 3020202019) (lf 141300197728433) (lf 1941613) (lf 105563585773596))) (node (node (node (lf 9961593105864873607174) (lf 688207) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 909391) (lf 8523800679)) (node (lf 119307817394327) (lf 1515685) (lf 14967070875) (lf 3293455)) (node (lf 53328528793629) (lf 864795044787617948) (lf 8302034753247350751392) (lf 3277149)) (node (lf 15503581351) (lf 13758963909) (lf 131957302051020) (lf 109962437656616)))) (node (node (node (node (lf 882795696851353736) (lf 131952938975276) (lf 882795696851353736) (lf 882795696851353736)) (lf 8560118009301034123428) (lf 119310502125705) (lf 140203907735727)) (node (node (lf 14026940553) (lf 123159664394326) (lf 14026940553) (lf 14026940553)) (lf 26941189365801) (lf 6107603027) (lf 7248511036)) (node (lf 51129237069845) (lf 1515673) (lf 123160135155916) (lf 3211559)) (node (lf 106113677910169) (lf 140200686117023) (lf 531485236082262054) (lf 13422362631))) (node (node (node (lf 13490135177) (lf 109964048269376) (lf 13490135177) (lf 13490135177)) (lf 128654538801323) (lf 1695949) (lf 132507192107217)) (node (lf 1243008891927830546) (lf 91880723694654925561987088) (lf 531476438915366934) (lf 141304358904033)) (node (lf 8117288054694580748428) (lf 4501275802401721630746) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 8265006124671624741008) (lf 35738221944865) (lf 128108541313192) (lf 10201194520))) (node (node (node (lf 13758603405) (lf 16107044931) (lf 13758603405) (lf 13758603405)) (lf 130303739125925) (lf 14832771277) (lf 974931)) (node (lf 1253401) (lf 132504104607913) (lf 123159866572952) (lf 3350935)) (node (lf 10805829787) (lf 4094009373) (lf 53332622934048) (lf 3195211)) (node (lf 11611218085) (lf 9445602264933595480224) (lf 7315742765) (lf 13892812828))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 1958095) (lf 1007723)) (node (lf 6789122479188201341064) (lf 103366442385556) (lf 6510321755) (lf 3277077)) (node (lf 18143888220177) (lf 69823350956091) (lf 9445746396616225063072) (lf 3318163)) (node (lf 22542605918217) (lf 98530627489893313900199942) (lf 69826572574827) (lf 117659019165736))))) (node (node (node (node (node (lf 1161964990027153414) (lf 139649252048936) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 216195324652584968) (lf 126457663258823) (lf 69826438324327)) (node (node (lf 2214731785) (lf 16107823216) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 62128917192721) (lf 8523833403)) (node (lf 1269787) (lf 12752191638) (lf 6510321749) (lf 3326231)) (node (lf 53330676293661) (lf 11732417495893935505438) (lf 6913024035) (lf 3342703))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 8560262142083443769540) (lf 1974385)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 51132995625029) (lf 572024230804963390)) (node (lf 2213753419977885646860) (lf 12953526425) (lf 53332690034775) (lf 3260715)) (node (lf 123705863938201) (lf 140200551866527) (lf 130857454854342) (lf 15435874311))) (node (node (node (lf 110512261243017) (lf 123158187999296) (lf 110512261243017) (lf 110512261243017)) (lf 59926672416805) (lf 1925339) (lf 141303419347177)) (node (lf 1286293) (lf 132503030849709) (lf 999917878962077846) (lf 141304291786944)) (node (lf 1302559) (lf 104466222637210) (lf 140202833862815) (lf 3244351)) (node (lf 2886000675) (lf 292768064398032928) (lf 7449960547) (lf 126454038577176))) (node (node (node (lf 385041) (lf 13422461000) (lf 385041) (lf 385041)) (lf 6936768500368374268044) (lf 14832738445) (lf 811091)) (node (lf 144128933447761928) (lf 8855301943827497320592) (lf 6241869851) (lf 3178765)) (node (lf 12819095707) (lf 12685107373) (lf 141302345490653) (lf 3178833)) (node (lf 56627600613411) (lf 680003) (lf 7584194637) (lf 131951865233436)))) (node (node (node (node (lf 1613961) (lf 109962706092076) (lf 1613961) (lf 1613961)) (lf 92919941079177) (lf 40136939708425) (lf 110621361578709332567638062)) (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 132506252353741) (lf 8255283261)) (node (lf 10404369013426501148690) (lf 1515577) (lf 6241820749) (lf 3178785)) (node (lf 53330676293649) (lf 106115691405487) (lf 7315431461) (lf 10200743943))) (node (node (node (lf 40134926082057) (lf 117660227125306) (lf 40134926082057) (lf 40134926082057)) (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 62129722499121)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 35737416605713) (lf 50583239802948) (lf 141304358756543)) (node (lf 3394471143134332092428) (lf 34638710399027) (lf 53332690001951) (lf 3211569)) (node (lf 106113677861009) (lf 1581121) (lf 130857387475110) (lf 85772107743256))) (node (node (node (lf 1207006484530069517) (lf 139650862661696) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 3984766962290204688396) (lf 7315529805) (lf 9445818464107210014896)) (node (lf 47830836387863) (lf 106114751766697) (lf 123709622509769) (lf 3187075)) (node (lf 6375612447) (lf 35738222026797) (lf 9371950412022486253726) (lf 3178821)) (node (lf 1351717) (lf 141300197744825) (lf 15906726059) (lf 92369446043676))) (node (node (node (lf 385055) (lf 131954818023496) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 663631) (lf 8523817079)) (node (lf 252219172996677640) (lf 1378133375235407890) (lf 4501428942933745877018) (lf 3211535)) (node (lf 14966841503) (lf 12953559197) (lf 141302345474209) (lf 3293521)) (node (lf 11745435815) (lf 5704851525) (lf 7315497005) (lf 102265856147496)))) (node (node (node (node (lf 1351829) (lf 117659287601196) (lf 1351829) (lf 1351829)) (lf 128104447402121) (lf 43985364631560) (lf 132507192090799)) (node (node (lf 14026940557) (lf 16107044948) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 132505178546321) (lf 8188166204)) (node (lf 119857371906203) (lf 66524279021593) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 88521357631641) (lf 12953575583) (lf 7248314404) (lf 12482723847))) (node (node (node (lf 11342585993) (lf 12483231802) (lf 11342585993) (lf 11342585993)) (lf 129204361732267) (lf 876623) (lf 62129789599792)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 50583239688212) (lf 140754602934462)) (node (lf 121506572230805) (lf 4501284810151336230954) (lf 69825364451359) (lf 3227955)) (node (lf 8264866511433774596240) (lf 35738356228145) (lf 132506789159081) (lf 105563317338136))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577771) (lf 7315628109) (lf 9445818463007429755056)) (node (lf 14429659287) (lf 132504104607917) (lf 123159866687688) (lf 3260675)) (node (lf 4228112407) (lf 4094124061) (lf 53332689952801) (lf 3260743)) (node (lf 3020234789) (lf 7121298999747529801888) (lf 7584194667) (lf 10469531676))) (node (node (node (lf 1302673) (lf 1695828) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 1712335) (lf 8523800663)) (node (lf 101715094462601) (lf 1548453) (lf 122060556427418) (lf 3326223)) (node (lf 35736342749209) (lf 1564735) (lf 9445746397716005191840) (lf 3211615)) (node (lf 126455515512999) (lf 13691846853) (lf 130307833036972) (lf 11274936360)))) (node (node (node (node (lf 73735) (lf 11543707692) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 128107668906181) (lf 140203773485287)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 5704933395) (lf 2089087)) (node (lf 51129237069837) (lf 12953526441) (lf 123160135155868) (lf 3227943)) (node (lf 123705863954585) (lf 12819325103) (lf 531481387455791142) (lf 1695751))) (node (node (node (lf 13490266249) (lf 12885549120) (lf 13490266249) (lf 13490266249)) (lf 128655344124075) (lf 1794253) (lf 141303419363561)) (node (lf 1243039678521843730) (lf 91882494582086001678942224) (lf 531472590289027094) (lf 141304358904001)) (node (lf 8117414157133615939732) (lf 4501284809600976371738) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 8265006124671490523280) (lf 2398355985748246003744) (lf 131957033337000) (lf 13892780056))) (node (node (node (lf 13758734477) (lf 983107) (lf 13758734477) (lf 13758734477)) (lf 103915460059277) (lf 15906513101) (lf 974899)) (node (lf 18143619768341) (lf 132503030800529) (lf 1794139) (lf 3178761)) (node (lf 10805829783) (lf 11658630518499585654812) (lf 53332622835744) (lf 3244363)) (node (lf 1384613) (lf 9445602264933327044768) (lf 7315742765) (lf 10469670940))) (node (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1712209) (lf 1007707)) (node (lf 7969822190145161576596) (lf 12819308711) (lf 53332555816989) (lf 3326229)) (node (lf 35736342732825) (lf 69823350956079) (lf 843875) (lf 3342687)) (node (lf 26940786663433) (lf 98531217785703672605851654) (lf 62129856929839) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2296181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e42ce4a718a4a1aea537c5070d290a2604f828894db117c05246458a8e15e432286b894d70b64163808291c7010c471475d887618343ae878d0f0129a61a0826694cf14942624a6581b20c1a233c46508ce09b22b7c3d70ade0f62531c5450d75131e06b84c694c320ac0414a5f808e041252ec36b14b708e41a24a598c2a1ad252bc67b0d29295622e84650ca5294e04d801c94a3045c1a34a4f8a7214cc4804a4d946612ba525c6bf0c32193a387c70f00e9292603a81910e1f1bb43c5870e948f187c35a47498e9201d2379c7830de529162ea869494870b5c0d488e29483119428e4a3f906220e4296882e91c7125c4714a3d8be6194a51dc36307260f72477c8ef0fa528e62d886190ca9148608d8520946f18542f88652946b100c2624a338cce12ac2ca493b860e0c1406a893a946307bc1824a2f89e213124d5c66f135528b61cb83950105245e16d891691a30ea44684a2b81ae040a514c0410149289e23e84770ca928961b2834694471a64510c663095d287e24d84be943b003407e4a1b888e1472291c0270411147e291843f0a3d286633d8698942f18643594a158ba208f2509c2df141f011411047618c3216c42d4475f8942149c25d475b8cf61a9a3a8c95912c2068c0a240d181a2210a366c78b0d9a001a377c7890ea1034642588471426213433984870902120c2f0883f10761e6424d850713f61a7434a86610d0219fc33e8a0f0b2610ec316875b048a1d7c3ae87610b3a1e243c687830eaa1c0c377873f07fe28541af84bf0a5e02ec05c80d0942b126c2ae84bb12c60ffc0a5859d00ea09dc3194a139096178442386cb0c6217e4509855b0a0e210a509c5250a5a1acc4274a11819212fa371c7890dc5283e42585e1108e1b2c42185070d2a18cc33d86810bf2213c4118a0d87461ad2505c6190b4d247e18f891e94131a04503c50d0d31281619282fc8ecb1d9421d491d86120c1c149891c94070d4c4654a0186de0bf24ffc3ef096527f62c28587119927ee28384b093f3009c4f849f78cc612c24fac1e3061127161f789c493e7079c2cf49f183c6082a4f7c3fb0b3d27b616a82c501050af615e88c7918e01d24f5c2b1062a0f224f4c6ef00e9279e2bf859a93cb05a408c49e383c220824f0c0d70201277e1bb89dd83c60c124edc0750ece1e2c37649d983e60c124ebc1870791275624d84b093a70c4c1e449d1817626c24e7c4830ac127361a889c893971d7c21d49c982fe0f0a4e3c49b095d27162bf859093870fbc2cb49c1831a03a24dfc509136d26f62ca8667096526ee15b83c893730fbc48949b787de12da4dac0d7060d26ce1bb8304936306044d7c02f01dd26b60d28144935719c445949a981ae0c8c18349a780c20512079c0f3043526962db865693470d3c1e047758eea1b6621d86d90ec126860f1859e933f0184138499d851a08fa4cdc1650231266601780ea932f1a6c4cac6610b25264e11c826e91d3067c474499181ae0c224c7c593131b198434b498b871a0d1a4c4c4f3022d261e0d782db06560f7a4c2c07507161d2637987830e91260e2f0869682c7058c4c0c09f010525fe213800f085d25f630985a692f70354041497982e20f0a4bbc2cb010525d620185a692e70b84166808292e3125c041428b813e0a2c041475b8d2a19f433f89710d9f1b3c3ad843a92e31c6434a869d0cc2164c0fd81c1048a07624b7c6010a5a1aa24b6c57f0b2525ae3c686d092d310242da840492cf0d1c27a86ba837f19ec34b41b9837201dc0df49658112021c1e345c78b86171c2c84963893612f2355c4150116104a354c6ab0cb21aa2332c65f0cca1a9a4b0c05512b1257e30e82cb0ca925760d281a7108d256e332869892b32554041895782220e841a34955846a2532493c325124d254e20184cc92a31d7421d494f86ce0d1a4a6c39f0689252e1ac881892930e941d38082928f151435b4391871e0e424a2c52d0d4d250e0ae8939868e0d240b0893892830e8c183493f87360e74041493d871a0c1a49dc1ef010524e61478082926f076c1698222926b0eac183493383e6087a498c61d01051d5e3c18756925f19ec496c5ed0d2d24ae34086989253198c34c4927859e24960ed8222924715fc2ca492187321ad21c8c3910105247e0f7891a85130a2448ec1610105246e1ca8302923311dc23c842e922f0b24041491587260d1a489c49b0965244620185ac8e131e34384490f859e076c192821a921b243416782d31095243640582dd10391c963c687249217124c21747278f061c9a484c32706521fc2483c4d31145241606d8306920705a408b490180ea10ec37788ff8f1a1d7247ec305061205ac06d44cb81ae132a47dc50911f3061c2ae48f786220f1a47ac0c9060d23ce0bf83c891e307cc2d648ef8a36146422448ed86b220f2475c5130d3123a60d8808291cf015413846f78eb21b7603a86dd0ded2396286855c91c7015405248e187d612ca46fc2df0082088246ec23f04d9236e0c683c291b312642bc48d7864a0f6246ac04111a7077c11146d5800e01d4368878d0ddd1b4e00386d50da523461d58082919f0fc4466c00708761b4c3c4875e91971a0434b48c989320b7c32a48c78dda1e2c39648c586d60d0413648c38356066c04148c18b6607cc11048bf904e20b445ec3ef095d22ee27f85270ab9) (ReplayFast.packedGroup 6 0x2b3c5908900976b20443ca880d12012ece05988e0976317ec2cd4baf87321ae25d6c36f15e52eae1758b7495e70c641f08af307b519161ee864512e52ea618c8a0097470ddc5d14ba787322e8a5d2c39907b92e8e18c83da97432e2c0764b9f8a8a15e25cec3fd0b3d2e6e00882709733151c2a1808300aa2a6a5cbc54511b2234435c41c1841a07041054b9587e20fbc2568b3a972719bc58c468b830203a2344c6dd0dae1b4c2c181d3160a1654344868b07e21d925c8c1ed04152c060e98b7516012e3e030846a971b17fc3194b8b95aa082a5c4c22b170f01341274b8583d216725c1c0b7160a1b4a2f1c5d715fa178c39b4b81816e23325bfc0b7019603a25bec7810c212dee18c839906092de607480c906322dde1cc830696eb0bb43694b738c6618e414189db93b612225b8c5f90ba52dbe29286a696db015449f4b6b83c2267a5aac37716a92da643b844885570aac1064b67891e15e20bec02902fa03ba5b2c68707060a74352828304092d8e0f1859c96c319cc4b14b5f892615e25aec4cf10892d6e0c683c896b30ab415b880a96af074c2c94b5586320f5a5a9c15701d12d46014818901dd2d3e0c88560969b02cc5524b4b8da21b4c4f485ff13952d2610680e5078d2d1e1be89a2968b00bc1044b4389f615725a0c0d301d92cfe010801f01d92cf6295855c9677122c2b04b3988de11d431b4b37889a112c25b4b35856e0f1a599c2a50c6e18e41418b318b1e0812597c7650db61e0e1758782965b11bc239855e87130e2419f4b2b8962114c2594b298da22c9e38e81ec964b048c2584b23962614ea590c3e707c612ca58fc17706f60f0a58ec2a306f20f0258dc7770a752c663438b0d070a03a258bc2b503120f1a58ac17702b203a2589c49d09c212c2588c49d09f614a42774b0f8936127c4b5c96b01a50e16343815907092c360a6814f0d4d2c2e3878194961311d423986a2960b0bac5824b078d0e14c41c24b0583a6160c519866c96071a1c1c186050d492c060e986d1093e2bfe336858d09652bf62eb859707e21cda57dc3eb00392be63fc844895ef031c57ac1e105f92ae61be8ab895e70e5c4b94af18e3e07b2577c6010cea1a8a576c55f0c5a1aa22ebc5d70b02164a575c49d09f612c2574c309079e0c32573c5fd0bae18ca1c2c3850d4d2b9626784c495c719dc4514ae1840a078c2d44adf80c22a7256ec0c715492b6e1be89cc95b31b3c3734ad787c20f6c1cb89ec95ab078c569c0c906192b464208448959f008400f80ea959b0fe42fc85a695970dfc1c086d69593122c3678766958f1a1c1be8944958b075c2c94ac3831a05fc3f14ac186220adc0c683c6957f02ec28484b0957b1a1c4a24abb860e0a4c0fb4ab98d0e2aca55bc47f0af12ad62cc81f6928b19dc4a24ab38cea18043524ab18e720ffa557c57f0b3d2ab61f789bc955714a42988900955300a40c580ee954f00bc1064aa580b60512551c2ad04192a8624f84b094f3041c53c4a9f8bca270a54ec0c7028912062408900953704640a049a38552268a54cc2ad0c712a5e1588638952b01dc1724a9383ae0832548c85910fa1e9436a4a8f89321af42be4a8d854e17644804a8b89321af432b4a8986d6239a543c67b0eb60f0c1e08699029e138429d808d0dba1dfa512c38d06c60c841eb89ed01aa0c1a4b4c3a3069525662bb857509261b1a4a8c043092e02923c6c26304ba007210cc1131449085e10b821906091e2e1d183448f1300dc052477386c60b1416a87728f07160c336477d8bc2200a3b9c391010604441a1476f8d3a1a5c28285150cfa272a3b6c877047211223b1c36b12b11d3623c8968881311e4204440588f21012203c479080d1006238840087ff11c41ff43fd88e20ff2200c3e508010ffe1f283fe87fb0f941fe46db8e9a1b6a3a1c74d0e851cce3a687328e571d3439547238e9a1c8a38bc74d0e2d1c363a6870c8e0f1d3438346ff8e9a1bfa375c74d0dd51b963a686e488771df421d40758efa01d238ac77d0e291d563be876e800f1e0c003473b8f061db2177c78905dd1c7e3c4871e8e371e2438d47038f121c0a37dc7890df51ce63c487548de31e3437844a58f1a129239bc78d12a11b463c686d08e6b1e3439d46e98f1a1ba2376c78b0dd912963b984a488771d8c21d42ef8e6e0bba37ac73905dd1bc639a82ee80eb1bd403a46ed8dda01d236bc6f100e9001e36b80068db71b6c003475186d61d4249dc32312751d7623a875c93fb0fa44fe496186d625824ccc3171331250e03f8942944b0e345124a138b6e284a477c82b11dd07b601181ec83d7008c0f544a587ce1292307c4750c1d122e237848a8c1b11d4306461188ea184229fc4730a7d14ee239853a8a7b11cc29e43f387c60fca019c01f006500c600f80308803009420043ff804a0ffa1fec02507f912262378488891b11bc24640d38042034a50ac3a30d750a2e23e828a82c711ec0b1462388fa188a2a6c47b0a99153e23d854e8a9711ec2a5462588fa18924c4c291142904de09b8988950b0e6435f83de95071804540c57f0b3929fe4fb869894fb1b0c3f146f38de601d24b5c00712d61c023a4c6a50c660a94351863302b60ae41c3c749070d23fe29d843b11fe1dda368c6d1000d29ee01b821a94f302cc09f4a778116083253ac6310c7217f415c890094e7)) (q (ReplayFast.packedGroup 6 0x20545aa86dd00522aa40c580ed014e02fa5aac38316ca089c0e88b75066d290e1b7887714852d2e34085df0b862d2c40a4a7d912e21dc340834d06aa0d5c40a87df05ae2d2c5aa86a717e229f45544bf1912e205416b85c30fbe175443a88550f422fc42f58aaa97e321dc141827b040a073c138831900aa2fc25a5c6a30d4a14b45a58890815f19bc44b887510ee215418b86810d2e1a541a6835506ae142c27e88150fbe02bc3b28a4394fa0b5c583887510ee1e8455486dd07061a9c2aa80ef004e00bc4338a4306322fc651683d6815f1f7c40a8877015e29f60598958815f19bc5f08b0710ea21543d0831715521bb44f4874f16ae16042c886d107e60bb44cc80af0cd923fe18b887510aa1e84340884306a62c7458f8be50d2e1a6436e845711fe1d9427e84e111261af444d866f06fa1d6a47fc84306a61a0419fc5db0d2d072e34081cb11fe0cfc34c85130a0e115c28085db17e20dbc53e87e697e30ebc5fe8bf70d861afc3d2887d10b21f8c4568bf10ec92fde1d787a910ba22143f388a90eca1b0445b8bf196ba02cc05b813f0db6041c114c2eb04520cf219fc8ff0d020d341aa83570d262ffc19f8bf10d0223fc1ab869317fe0cfc05b831717962fda603c73105812fde059869317920d5c1aa834d075e1a042f58b270d7e30045828bf7180630163b287330db6007c011806300da0b041054c038d0214a458883330eb530063378bf7911e1fac4ac8820964f02cc5fb433f862e2f2456784b1096e19ac32e849d093e11545938bcb15521d943868bf9160e1b6c480810d070608b419f4bff8bb623fe34086970d2a0d341aa83570a0e140428788ff17fb2fc4593c3af062e2b3c5908bfd0d861b0444288b70e6e2c9c4e54bfd862e2c8456783af10fa22a439b89cb0d7e22b4593c66f164d23fe1a688ff17e302cc5f886c317ef221c3f3895910392fc643f87e310322566599814491ff10e421b8317159e256436186c111fe22da4acc317159e10e421b88a90d7e22b447fc66f16022f845f841cb8d0223fc425883f10761e644ac86970d32144c28384570a02211c35e884f0cde176c3b2870d16ba02dc25486db05d619b40e5833d066e054c0864b5d93961cdc3378317164d25663cc883b107e212c340834d06aa0d5c40587d517ee1a4c2ed85eb17fa211c35e884f0cde2ffc05980b7160a04fc36d81070eca127425784ef07de1494299883d16ba25625ffc3170962127424f876517ea1b6c01481c1011a03ba5fec83b107e1544364869f169a2fe25fdc49d095d2fe618b8aeb13aa2aa44db87370ed21ddc24585610ab605e429f4bf786ae1e6441d883f10960c5c34086950a0e140428788470d7a213c3378bc117e72fcc39b89cb164f2fd4033802901de02340e0820b0da60bb424f866d0afe2c9a5fac7370eee1d9438b8317172619bc5db8195070603a4353853b093603345974bc1907e02dc2568bc097e70c5c3378be10f3220ec41f8b0117e300a4077808d03822fbe10585810b22129c33682ed066a1b442e5871d0c0e07b2580c317172619bc5808be1870618243524b0193d21b5c2c08b010b2523fe18b868106a62c7434b86990a0e115c28085db163e2f845f28bb709522f9c5f486bd17d619bc1be83c30d4e037c5f680250f3612fc47f4bed92022a1c1f284be97d71eb4430890097d31ea442e890097cf1e9442c890097cb0ad45f1c18907912f8623a887d110a2ef435e888c97a31f9c1b9881c979b1f8c1b98818977b19bc1be86a487132eec5de838917712de618b817d17261b721c4c34d06aa0d5c40a87df169a0e22599c055063228b45e845c98bfa1a921c4c35506ae210c34085e10712224c360889b0cde2d5c2e48b32969721dc1bb83190eeb0f5c53289ec8a2f1dd428b4b338cde2c0c42188750f420c5c5c98b33179a2c2a599c87510aa1e8418b80e901de032401489e90e4a1b4418c823105da02ac19f874b86ee0c1a2e4c5810bfa172c19886a487131784421887510aa1e8431383170d0215443628aa90d2a142c27e838916f205e42ac8901054a18e21c4c31716ae2aa434f884310ea21543d085d70b0216445bc81790ab218c431c8b330b922d2c100807505da03ac3a580ab07112de618b8b78977b1a045de898297bf0dbc1b687d097b3031c3f14bbd86ae2f545ec85e117792f7607281c097b700bc20b4bbd816e2f543408bcf0d2a2f0c28084ad177a2f345ab859107d216043b287170db601ac0ca4bc190761e645ab8bc10b212f661ab85e10d022f3c34a8bc30a022efe5df8bbc97af1a045e7883f0bc22ef434a8501177d2f563408bd38a0e178434a4bd1940209941eb4bcf8a1e179c34a4bcd8572023c31c4bcb88de11cc2ad4bc987ce0f8c2574bc78c722a9c2444bbf862e2d5c5678b21177e0a9415c8b0b0296052407582010b26175c334865b0cce02c45974bc58ece12225dec6810bc21a5428385010a1e2ef45e1c46f08ea18c25dec31716ae2cfc5de80b7095a16441f48bc18b0223325dec31716ae2cfc5908bbc96af160c5ab4bbf8c7218cc0478bbf029605244cc84890ed61b4c176849f01612efe0ca8b0b0e2217fc39b4bbd862e26bc07480ef0052032c15282010b26175c32d866712022dfc59740cb8c7218cc244876b0ed21d9c3698737019617fc3764bbb86a62ee63408982976f) (ReplayFast.packedGroup 6 0x1a2403180290da208343808b548d131a245488b5f0f392c06141827b04092bfe2f68bdf18062e0a388cbdf160106562f68bdf0bd6176c34085070a022e045ef80b312b202dc1d783170e6e272c3888aff160a1b4c031806b032a2cfa5a6c68106ae23aa392c4170bd6176c2f683170d022d7425884b7169a1974333849d07de1c94238847500e201cc5e58b090b362e52392c317096212745a68bdf16422b3c4e58725176e2e4c5c14b5d882e17b45ef85eb0bb61a04283850116ba2e062368af311092d765ef831716422b3c1d78b5d17052bfe5ef8ba7180110e60a48338882f1a0434b8695069a0d541ab85070a02143c20b843917022bfa5ccc27b0eb92bfe18b8b21159e2d5c5808b9900d200a44e580ef0da60234176849f15fe08325ccc31716022c8456783af17062c245fa4b95976e2ed443e8885111a218c44082d7092628e221cc439095a2e362c08590960319bc5c14439862e2b3c21c8437069a2d5c5c1866f16022f8401480ef011a2fba5c1c319174e0f8441082d7116d105e34086950d2e0d341d78417170302cc2568b8092b3214c40689590fad2e062cb81cf06320bf220bcbc30d021a5428785010a0e1a5c1ab8bbe854b199c2cf40cb854a2e32000c681015e032c2f080010d320d341a9835506ae212c3ea880b0bb617ac20b84df093a12bc25883ef016620f40a2813f00c2041c56884ef0a4a2d7c4238529109e2d9630a86b2882f1e6441f83171792272c3818725082e01940148b4d016e1b4c58281c10ce62d560468b40969b00a425b80ef0b1e285e046820c882f2f2441f880b0f3224045a6884b107e0c5c5e48b93109e2fe420b88468e4b2f2439280b70da608b617581d30b0608b2392cbc9096212dc3358667093e163c369822d83ca08b40e64001819617b4000469193ba0812000c50f0a02141c28980cb0d021a44000883f10761e64427866f0bb6272c5c18b5c8003143c28085130d260c5c3408be5163a2c7c3928a1700020dcc3f58afd0b862ef2000c681142e1a4c2ed8000942f11d45de888c80030c5c58f8b1d17ca143c28085070a261a0457e8bb717d602cc254866f06fa04fc1e1810701be00043cd8bec8d23141c28980cb0bc202bc348884110961f54423880b06e6105c0598a1694f3272c2c186d28d23143c28085130d260c5c5f28b1d163e1c9434883730fb6176c57e47258a1e14042ed8bb48d230c5c3498be5163a2c7c348850f0a02144c2f086810bb61c940598a7908da221450b87da94f32fa453c8afd8f221f5c4804a79827e041c0008853142f051402a88d10d6e1ad430e8b98800324043b2801f0046000459f872b041608c41dd833a8e4b0c5c5db8885142e11cc236847508e212cc39285890cbe166c25d888110f228de30c8b96942f11d4238865d0cce126c2cd88791102151450b4725896616241f7866d10c619cc2498b9f10f11a4628785010a0e21f42ed8be681970c5c34080af0d2e1a541a6835306aa0d5c28385010a1e20fc41d879910161f544238bc10196212c20b884f0cde2fca20bc841082e1a4423f8493107a00bc1f784188d2315e451b82c71731105e34885790aee11fc24984db107a00bc4cc841701920fe426646918a86151c56880611535032e340869706a61a5428785011782141c1ab8bd6815f02bc3da882d01961c9434888350d861afc418883911ff141c50c46918bc21a42392c691075e0c5c2f088350d861afc41888390d261a3c41488250bda176c2f58725017627440c0817d15d62b242b04725869a20a441287d306be1cfc36c8aeb14f22c42348c725106a1a440df869d1072141c36088308e4b1b0c35f88311072141c52b4691862e20a4412879716ae1a4434a86610cc61c92348cb57075e20a441285130a0e1a44280850f10621b0441c88ff055a075c57e820d0ed200a45e348ff86be1cfc39386d9045f160457385fd054a08bc2e540cb815e1ed44168823019623fc1a68b5491ff032c05788230f6a20b447f8b55862e2f9441488250bc2176c2f5883516aa286434c8a23107219fc35e873710621da40c68b9517f12d565f28829104a1e5c283850110621af441c8b4b94fa2c3e480817707020f0a53ec2a306fe0f02521c9cb0e72240429c83fc819702bc41680cb106a290c1a688fe948706fc34e88390a0e1af441848ff815e208c1ad83590dff1bfc3e947258cfa19fc2c884b107e22e0237fcadd101117fe39289e88197208c3da8317105220943cb82b70c66032c1c4cbe50d2e1a741e483c10cfa19fc2878177050a2402065c7b510460adc31c8829104a1e5c06586630d2219f433f84af0962112c05b876516ae1b6a065c6270d961a545e785010f6a208c2a88829104a1e5c15b863316ae032c05b84ad0db6171c3b240cb862e2d5c15b86330c722d441c480cb091203a43b4877102ee1cdc2ff86dc87130c5c1f78999135e12cc0a58b0e815f02bc3e083890d021bfc34b86990a0e1f1436185e10f911bfe1a6835506ae1ebc3d987bf018e25621c4c7b706a60c4c3de878f0f721a0458e86970d32141c22b85010f8a072c3e486bd0f9a19bc1be8bbd07860f042e18b0d056a24020e5cbbb0f6d02fe11b85d2815f0c5c340838903961e8442a8875112e23fc36186bf1126226c3378b07015e29f434c84570a1a13f43ef836f16961d944e586ff1486))) (q (q (ReplayFast.packedGroup 6 0x157253cc58114f1317e19582db059228b4041830b81aa0c2a61fc6bf1472186424b8c3e98bb0fbc62dc5131445307e2828c1e98b30484092856098af18841cd86b492670c8c4994c55864603540814c53820a057c0804c51864607cc11081050202057c4bb4c4f84f609dc2ce4c4d84e2099c2f8823e988706a46214c4b8c2625d2624c2dd064a0872623c6130b513116169899e988706640414c41818e0bf261fc6bf127e1ad261ec32507ad25c651c816f12e130ee044808b0c710a2e1cc83db07b230441454b27964e1a5a61cc5450d7a1aca0b7c6190d6605bc35a493581aa24d261bc2d30c9d30d633e85df0d2d14fe36c877b0a7d24a6283892913f530ce3bb853c986313f42858736985f0634616c5070ab930ae2ed81d3119930a62f08632984f17842c84c25816e1b42611c5011201308627e8c1f8cfe1a6260ec6990d2e115c27e89ca98370ddc0b883d69833063c4804c17856a063c1e44c158a5e149c4804c1381920c22608c15f060d2f9e0d48199145a2f9a607cbf50b2130361058be507920f0414081771309302e1bf8381120130262ec8c08951b0a9c5468901181319f434b4c038c0a17f44804c018b9e08fa5ffc18111c92ff60f9840897f3078c2d04bf78cea18044f34bf58cc21a525f9c52d0a5e26125f8c42917df0fac2c84bed86b20f025f3c9ed07b12f8655986610b3518b631684810d061a925eec1df04392f5e18283770d512f1e0f98308977b1a0c5de4bc1893612ea5dfc37f054e0f1a5dec68512012eb6333859a8903121c2404bab840203ba5d1c5e50c6523de0c688f6973f031417e4b9783520b6c1f04b95889e24025c9c34b068a0d9408b4b8382f60f0a5c0c293052a1ad25bcc56d0a3d2dd6146823c92ef0b7c4bb4b6d87fa2d7639c89ca8def16742cd81e90dee0ff24bdc321145a0c1418381f512f5105e2ee84168dab0c7418440cf819e033436a4a3d85b2124451e4a598d7a0e8c52c4b5586de1f4a5a5c5e117a60fbc593c6610b212bfe33b852d0d452b3633b84bb159a1a8a56ec2d706da0f8256bc5ed15891c361f785c58b22199c257410d866e0ce42e2810d0e1a1d9251bc311017605fc4d749a38a021a6208ec36d0239256640c83710fc524c606387e491cf0adc47948118a0e126c33b852d13f612f406f855c884315e421085768e57003c21347118a26286237fc3770d71139e2838698839721f45f34195915a21cc4528493099e15f20a4c86b08062272057c18d0a0e1584257844b0915000600087b5105a02bc0e58149032a0dbc3e98439817608a62898a7e832b20ac0ca8229101217a421c429d85aa239a0cac1bf053905260e580010f6a0c5c4168829104a1e5c41184e70cc619f433f8149032a1a3451184b108aa02ec05b87650fa61b6c1b98710832b0c5c5f28829104a1e5c34e85130a1e1f4c36783730dce1bfa0a4c4e70cfe19f433180011046072c3da8317105a20a44128797032a1a3451184b108aa02dc3b286db02921c4640482a917ba0f220a4c001105a1ed42738663032a1a3425880bb0291065600084e70cfe19f43da8317039620b44118be5105220943cb869d0a26143c36786e7032a1bfe40482a907920f040bb804d12021a2613e824e87130adc1c4863289cf00040e5882d0d321a5c28987d309ce0dcc32244e78002072c34b84e70c8b17b440444e7800220b40e586990a260652125cbe51695072e00080af069a072c125867b053b2e9c41c424b869a20b4415824b10120a7421ccaf31069105e2c08ac4853b17a415686950c72141c23f88310af214945d388390cde2e8c3ad424b869a08a6415841683a301540a241cb8002208c1ac835b069a000437f41958002052656e87d2823b0f6c1f082d5127d00060578001023a1efc3e08149032a1f245a68bad0f5d06563df86810d2e17a432287b282931efc1a68355082e1eca08fc14b02b2157208ec7c10f6e0d4c34086990a1e1404283869703961f242ed8313163a1ef43dc87650e5604741bd810913460f0c175823102920cea08ec7bd0f721cdc3bb87c506262c743c78901010a0ad41e483c1010e0ddc1be820b0f9a14f40f187bf061a03245b087c3172e0364498410986f610e41e14001815e00040ca84e710ea21543d086810d120424388834d06de0db434c87df102a115c05a8505023a177c3b282290db50426344889710ea21543d086810e220d341b7836d0d321f7c40a84570a0a177c3b289cb0632047c5d58108823f0c5c0be887510ee1e845bc86dd1136051c4b98a848213089c14e833d0212047c36981d104951c9628687de8e23225c43b8af28d13225c43b86810d2e0d3457944e789ce21dc2f488150c8b0db420b44e790ee1a0434b834d06aa205420bc31915ad065600080af10862eec18b884306a6225c58f8be5163a1a0434b86990f4221d403a87290dae115c1a988550d02176c2f6890109fa138c2738893032a1e0c1188b750679065643b866f0ce619c444d8891146e2252000c0af0002105c2f0819485db0bb424f866c832b2d3420b86810bda2f7c39280b3032a2c9c3888689161211b43ed8bcb102221f4446864516da0512344c317169a1c9434084170bda02cc0ca8bdf0bd602dc2ed8b270e222c1434c8959075e301424e8aff095e16242c783ef0cda2e0c19786a50eb6149429985371602) (ReplayFast.packedGroup 6 0x98e2ea88870e56098c2228477087a11f432a82d70bed1cae2ea88870e56223c6aac3491a9221fc6a9c6bd19011cae024888b10820c4c2ea885308f211b423b867b16ae1a546a9857f194e16441f58d4910fe21dc4e284ad10ca1cac267842b09aa21ec01387bf01d629ec0674d539a96220a513c6bf175d0d26221844508f610f423e86810cf633a450a888e8093221c51387f90baa01241a44d519902223a1a4c2d308fa11dc32a85b710ca16cc6a8888280931fe44438a2700920b4c2ea834910561a0434a869706a62104361887f1a9f141c43b434983b6110c03f836704ce016c08b83670691351650a8ce89a5b0abc48048f3862a23ca513c445087a17da2b8c315078101260408445009208f2130c67b0886111423b847b087a06fc34a835d09f231ac12ec1ad0af1012602488870baa095c12e8a2704c2098e35f86c3111e21fc33d8d4884c3095c513826104c635142ea8877108215fc23c8443088a11dc23d843d08fa27142c8886507d61cac215800b142a223c36481bf0ae215b41ad814518d50976443826104ae351402485d50c8e097423d847d142a223c6a78d5308431fe433d857f0b32214c2368443088a11dc23d843d0b7a1a5c1ad8c6b10ee329c2c88b570d2a352427c84ad10fe10842b984cf02e2069c43d87bf14f634b26a9c5b710ca35464e2887684bb191c130825704ba0c3c4458c8f10820c545cf87be8093111421e8887110617dc13082571a8a352c2d886470b6601246a7c841071a353618c83d8809311f423d8a15111e19ec2ea869509f206fc432826104c6110c03d8445087a0d6c6a48c6b10fe21dc1fb8a9d07de069c631804901661e326a5c47d08f2169a6a4ca6f10ed351e2218445087a06cc0d2887f0a1a31aa6a2c081088a08fa6a1ccbd19a2020a6a0c5070d3934fe4038801100618043194d3d94d617cc1364d3b81860bf269cc0b318cd299e5fb8aef07f2299a578caf115952f163678bc49a6f09b413385d5039e164a69ac5e1116934ce3ff82b7115134c633d89449a5f17842cb4d2d819e03a2695c8b911561af445a4a1b8882286a550c0b7154134a606680b09a4f141c5fa8c670b2602cc0e78a009a4b0e4c1a24d23871e0d0a53bc09114ed348632a845f0c9d347e0698d12844f089c19d4d1d87de318a68dc507096d3466088813a9a2f016c1384d158d4e0a143514d138316344601480ec9a1f01d43c24d0d87c20f6c170893e9a1717b434d4d09846a099a683c113068d34160d48d0380a20512680c0a701a533fe379870501a533f62f5850b0d3933ee33d833f037e1a642f584fd120133e601780ec99ef0c84183470f8e1e064a67ac52514292e065c0830c8c2708e42f886130ba533ce195804101f918b6237862c9673008c59c4c8d863e3232521c3e514852db61f28b6c981b11e423e85aa965f0f8c597474996121d22546c2bb15192dce1888c0c94eb2f0c53a4b3996722dca125c3110495290e2398a4298a316cc6284b3386da2cca660c3e3198132fe33b8cbe97e711cc5f94be786e22f9a601c475180512062378480982b11cc60a40cf8042033a527c473149d33c633b86a2955711cc5554bad8cf22eb25b6c47316d92e5e18f8b9697d722345f54be9910a2fa259ac31316692bf63ed8afc99df0d5c5044ced87563042622c5f318892f9633f89a296a30c445f24a7b86222d4248cc2d114f51cae395891899171afc6454b118d0a2c4214ec3710539250e03b8942989716c46254ceb90261122674c82b0891339e445844899cb0dac5524ce3911e11225d8c49d093e1b6c3ac876507fa2ec2670c36f0fd5337e11a834499bb02cc0804cdb84720d2266cc47f0ac1239e18888e684b3014c00d800d04b2094c12e8347014a11ac09a811699af0fec5d64cd5811e023431a4bad975a12fa664c38d060929ee0ee8a7a922307cc2da891096db14b42948b6c854317941508632972f33245cb8a2c99a728b4532808299a307bc1cf8304999f262c666cc79060d332e16d8037044533261ec83db0592310a663c34d0d3133160f985ab0c860872661c57f13dd33061f688cc997f14b44a28663097532f6184816b060932ee33d86a299730f841ec839b188532de289869a996b1f841b88816996714340c3856099630d5c3ea4caf830214342b04cad83de0ea4182492585a200dc49242a5854a12fa655c5e9037d32a63008c288b4715fc33a867b12021b5c2ed86070b961c7c2d181c7838e07aa653c67506fe182c3524ca58cf62aca57fc5070a5a19ec34a855b0c522bfa651c5e1037d32864c486ba993f02ec64ec5130961326e63c898912d132661ac892e99272114158881697af14b4649860103c62f5a64bc8430562205264ac36518860f5a649c6010cee2a02648c7330ec9043e276810e991f0e341ec4c8d87320c141ef81ef1885322e1cd861d0d6932262f0896c990f00fc1114c858bc2295a541c6751505320e1b982fc990311f423d86b298ff1734312472b88ee11e43954c7d808e088a63dc045044531e60b280da883716a420d85ae98ef150c35b4c7581fe002c0814c738a262752068c0d1108931c610e809b043d31be33d8a0698db077c4994c6b8fba11224c0c15d130131a641c83570fd5319e4fb869498cb1afc1cc83d8867f19f419f4c638966199c2c84c618cd2164a27fc4ff0a52)) (q (ReplayFast.packedGroup 6 0x17d413848e18f7e01240fc8627010201ec1bb8341071a21041748049056e222c18b8627088a10f42fa888797da204c0f0826882430494090855c90f7002409d4865864206941eb4421834e1082395c11b022d1bd60908b248843016c060814485c7030c500424b8b0607320fec0c9098101264458049110e11dc23e824b0ca20b8c3df81fd062e0c543fc82dd108107f6171847d08ee0124443824b0c9a19440fe842110fe1efc14d8443088a11ec21e847d05ae21043648cfb16b5108643f87bf1026108442086bf111e19ec43b85578bda29ba210c813053606341ac83c883fb0b8c3df847d08ee0124443824b0c9a194414d88530f3e11b436186bd1082223c0fe881306b228641e4818902ee2fb40df8c3506fe17bc480850110ed07f6024888708ee11f4125865105a61fe432686bd111e19ec361884111161cac17187bf0536214c3cf846d03fa28641e48a7d037e2d4422b8b0d13d221dc28082638bb61cda0fec24b05c61efc445887708fa11dc02488870c9a1b0c420872b0ca20b4c3fc86bd111e19ec14d88530f3e11e4236847b03fa21ec6a58883194e098c06484c5099e2194017899901da2c340c481c1184a27a20fec6c310820d4c39582d30ff21af4447867b053611e423e849b0aae2194210847908ee15fc33681fd040a082c0e980270dea10ac05488e083fb079c37a80a9015a2a84075869303fa25b237ac8530f3e169e00386f48aaf00bc10581e3181a220c1fd855587de1052171c47d08ee0124443824b0c9a222c2aa86c30d7a210444788770b4e11f423b8049110e193436188410ff20c4c03d865101020b8c35e888f0536110c222843d144e28641e0851306ee0df46358ce906d6155a513c443088a10f41a6835b18d60c7457b45a788fa11dc0248887144e19422aac47d08ee0124443824b0c9a19441a4887f0886111423d843d08fa21dc2838a6f0bda204c34c82d7108233ec36444218b4e220a130c1df05f9092e445855510fe09842218445087a092c1a6835906a60d6c4098ce918d6031c57b831d0f7e0c6c3fc830f0092221c04081e11a92354402d827105362b940f1842103ed2b9623c847b08fa16bc18685bd15ca31e26a8c34100b609ba6a4c34706ee016c09d827102e20a6c1e3424b910e21fc2218445087a092c3fc85b7063621946a4888f1932204c0ed8d53018e35426a9c443088a10f417e83731aa331ac62e88769a93354c443472b8cde354435e888e84970c4c1a48443088a10f434b869910ee144c2808c6b0e5621fc1a4869909f23524447845710a61e7c23683730bb6092c3df81a701860c740a2801305f935862e18a4e9a930124443847708f611f435e86530d720a6c1bb83c08aab09842aa8d489abf063c36e4d499a92223a6adc5071a9f0fbc5114d4988f611f41a48a1510560d4c6a786989a8b0d2434b4cfb86a635122aac55104c20ebc024888708ee11f434f86c90ca6222c6ad829b0886111421e8c9910260b4c3fc8cfb069a0d4c1ad8ce918d615540c783c706ee155c43b87bf1022344c43d80c904c5155614d867b10a61e7c2aa83c706fe352443b85eb0bb62aac616455781860c7417e82530689155633d866f10a61e7c23683b5031a1d6c4a286a50a5215542ab8a570bd6176c55589cb194e2c0414187390dc610042c7820b082600c267dc8530f3e11b41e48a7d031e05ec67d4d5b86261fe4513c2d31932204a130c049110e11dc23e884104c21fe42d985b705ba220c43286530d7e1b0c447887f1a4e21dc28383ef144e26da6aac1dd1a2d351e0ee8b9a9a4f0d341b6892f102530160ef8a04975f076c5024a279246192e05981cf14090986130888a8843082c2d8802f10c9098e23c847b0999098642082630f7e098443f842110f6221c513864b111d289e23d847d144d192e40888768843210421082630f7e098443f8887097221dc18c864b10260b5c1b68c65111e19bc1a48a6f0bd6176c5d780b315e92ebe44385071542214c2368aeb136e27ec602873710ca199c3a985b107fa27cc441464b90ee1efc32583190886111421e80bb18d617b4693464b90ee141c2f68c6684c3221c23b804908fa1b0c32986c305ae204c5d7888f0bda0982131c049110e11dc23d847d0642192c36181b30ca62ebc2bc82d7111e13e440982631431192e024888708ee11f4325865305ae204c5d7888f10fe0c841318d5a8c9721fc190864b0d7e223c6aa887b1a8e0d346adcd4f1431351e33d894506ee32046a383d69aab11e423d8d548843221c23c847b061e0c5c3df83490842192c35f86c3111e21fc6a78a19069a320443d8d5581ae1332640c52d128a306e60d855c8e5717b44094421862e1efc1878049110e11dc23e8653175e0b5c4478813125e098e2218445087a0d341ae835518d633a40d2838d07b5012644580490e562104189888704c6191c0fc85d51ab6074c64088831aaa10844474c8190a61e7c2368443088a11dc23d843d0b622194640888f0cf606fc34a835b09f231ac43b8d4907de143c280887f171a318c4e585790da6069c05b87be9aa319bc6a84d5d860216ba6adc96d110616c443289c310ed356612085f69aaf075c4b6472b910e098c32385d5088a10f42fb8443088a10f41a4872b0d2a21dc289831915ba06b4635472b86921caa5d7c47b08fa2eba395cd4910fd) (q (ReplayFast.packedGroup 6 0x30c18e859906d20bf40e78d8b01920c041a2822504ba22446d688fe84bb14b425e8b61098219ac1f384a30f420ffc125825c9b5b0d640f088169b57002426b4d9f9932367a004c41b03ea0c746c380c301ae0c1c07e8d8b10f60eb41a68167001204f427c8a189b170c746c380c301fa0da401a8d8a88370c7436a830501ae0ddc6d5841b11592d1e5a388309b57364c36a80d7019216646d58807114a0c4c44d84d7143e102c1ff87590dca36b46d9c8391b630d4c6d7c68109cd36b618e8cbd060a030c06e8369073e0bf40418085006236126d5c31d060a0ddc36a80d70837135c6d485f9083536a633d86a49827211429681f31366198c60984bc8bff17fc11849b383e626cc4a24da781ea03ea5c1c381170535f66be88a0997f0f9465f88569b4b00840128a1f0f452d762968945197e271c2ad86830d0a0ffc2258b5c9b47074c3694da1855208126cfc817158e202243dc309060e03f40fa887a9b3b0fbc52689b68df305ec2ae46cd817a2c1436686f890f70eb40b3887a9b3707cc36a80d701f2077c49985b509ad3666284855c9b27364c3f488991156213445c8d978cf60d6c2734d9591fe22626c9cd9311313646061831d1b21364e45c867b063a030c42688ab09ce36461a683591b060bf26c7c50d06b61a6250ec1611439363619181f3061232f407c8d6c8d4734543ae86a29b0f03d46c34d8b9b12255c0414d8983ea0e7c18640fb81f6361e0d188409b0b073c10682a913c5360e0f0881e9b03003400d842a95c72b8c45c4d7f868a0d1c11a8111010535f647187329473125c51c4d7b926a20aa4bdc1f312f535e6230851c9aef06bc0ce8082986f16cc61b4d75903e17cc2f88ce69ae715243594d718346020a6b7c65909cd35b647488c091c70b640d188e29ad7020c4438a649ad3221c43b4d67910e0c1418381f51acb03540414d5d808635726b1c043010535760d181049aa7152c35d4d518b862e62572cae50cea19dc44f45418a82338a6a5c5af0e9a16a26a4c5b30c3216aa6a2c3a3128d350e6a186710ce6227a6a1c8a30cf222c269ec1130891349e1d1830c9a1b122c2ad4cfb8d7e18644904cd3933604ea30fc61f124132e605980ea992b186461c4c8d8926314251ac4cf1469317e013842898a318642d8864c988716c45054c3f8c3a020a606c40709892f9e32c898285170a2c4904b97938a229a572cae511652cce0648b2583c62bce1bb830295cb19e44524a6b98f20d1a024c0491a8528b60248d3c922f012448b4a27809232e2512c0491a1927b60248c94930301244c0497b8092317a4bbc049187d25ce0248cd292e301245cb4961809232324a4c04917cd24fe02489709277012462849398092310a08ec04902392476024897a91d301244bb477580921dd2470c049166523460248af28893012422448c3809227b23b9c0490ee5223e0248a2491170124516428980920a22443c04911a1220e024894890ff012449f4877809224ea429c04914d52106024891c8ea301243a8482b809225ca409c04912c11f7602488e88ec7012449c473380921d8a1c8c0490721020e024808288fb0124461447b89fa1cda233c65d0a0e22f2228c13b028a13cc08c422180c2099c23380170289027604e80a30441111616087330eb1097636d875880f7077c5cf404990ee11f44478445108211443408049088a210403d8b4d0fba097434a86990bd20d34409832508ef076c620425d88fa223c222884108ee11ec27c850710fe1b0412e47f981660bf223ec445108201ec19280490bc219ec34a88770a261f7423e87bf818e280223ec1df00f511163df807b069a0d641ad88130fba110e0ed843d818e0d2618d82fc80f701ec3fc42e987f612ea040c5e70d3901fe063805b028501ee1a4804903f2189c040807b00fe210417489830886111421e834d06b60d644438c6a80ff01242f08877069211f444781bf14ae29bc27c887f1a4e01fc4458443088a10f44c5882b06ae31ac0d68001018604fa23ec47b08fa0e6435d479f856e0f0223cc5e70a2a1a72127c281040901fe221807f022e093c2228443087a1e7c1b48ce8849f110c03f824f022d11462228443087a33a423d847d07261aea127c445088610f43cf8ce9049e222c0fc8451062621041c688e088a3093c0618445088610f43cf8ce9009211e423e8853063a0bf40e7845119120d146ae888290a7093c0fc80490c4e020403d87bf10a60ddc470884105d20d6444348e181860124313808100f6289a429c049049e030c0fc8627010201ec42988e1144f069419383d71402078417248e1809207e4313808100f6210417482b717da221e40981e1144d214e2228443087a1e7c67483410092093c06186270bea214c0d28327143a2802429c04903f2189c040807b10820ba415b88868f7f01242f08d448f3f110c03f832d0231093e221807f0232093c3df834d0092222c2218445087a0d9c1b0836910822d644798c6a849f110c03f824f023111b62f48696849f1efc470844300fe045c127834508a2031c5d4445181021114228424f868a0204222824f08a3078411e438986b6239a127c84100920adc03d81f90c4e0204174822511160c5c429879f08da110c03f81170236289c40985e906b230d412786390d3a1a5c5ad838908a219fc28b4a278092189c222843d00b6) (ReplayFast.packedGroup 6 0x2e0e18e8ac7818a2d0a1c3c0c500120e1c18e8b430ffa2dbc3fd4387870e002418e8b43158e23fc6da837d10592b1e1a9841b10590e1e004831d16860e1c0c383e70a5a23921f3c11b06b636621c3c31d168635f4296838707ce2dbc563831314fa2e0c3ef8875143213e427e850b0ea22e5440a4d7d863a1f841b4867b05fa22440e7850714de36742f08c9910d235f440b4dc1863a2d0a6dfc57f15ad366663787e088372dbc20d8db49b0f02640414b4381ae278e08080ff0132210220dc37d105d03ee2948b428013031420d80fb0646002442789e3115a135c44d80471b0e03540ef82fd069a141c6cd822311d236626c3c41b01f60c8c004884f13c6135c02380fd01f622b420d83230012213c4f184d71136011c6c387eb0a12102442080a106b6366c2158db987d6288a6cdc5b71b3322dc6cbc5e10d39361e1918d869b2b1e0430749e3915a035c269889b080e278c3f58dbf11f52dbe2968db896bb07bc10d40fb88360c8c5ae80fb01ae035407880f903be0bf41a684d70cf6260c45485b711d2088a07dc0c516ba106c4238b6f008e0c8c07e80fb0fc60d6c0ef8307051219ec4c182230b6e22a207dc323008e03ea5b7c86b09ae0c8c4f188930fc603140ef82fd069a31725aecb5d16de032406b88450a5a366c4214b6f96ba106c5b7884509ae031442180470a5a0c8c07e81711b2a36643ea4d95808e372a5b7c00908360c8c26983071086101c41e837713c61f542848b6f11792d7620d83231b2e032406b80f116ba077c17e834d1b292d761918dc11b8a2d740ef87df05fa0d346374dc59122077c3f082fd0a120d3450c4dc18646367e0ef82fd06d20dcc6cf4d919b2223fa6cbcdc5083637046e4852d1122011c1918dc71b2e1f826e4c0471b91372e1918dc69b930c8c6e38dc91b721f7c5638c6e9b93224447d87e09b8f030c07dc0fb01f937166e084d69b87078c6614dc188360c8c00484d3060e101c6d68dbf8a4a13326d6c3770eb5278e06189e29b3721145b0884c964b12ec33186670d4e2c942cf4d71807603046b080fd032e020a6b0c041034603f2698c1971ae12dbe3318b6f099932ee3528ca70c0e2aaa4f1c0d70646361c01d80fc8837106c44d80090836201c45c884f115a0c4c3d68d31114a135c24d840b0a0e27ec4e380b313c61fac0c3835b19de23945a3c3c3079209e415a8bf293c7201c189888d10c20c7406e89e30d321a74340867d0cfe115441c86cf06d236ac36f82fd1b0a0ddc4b2803093c70c741a6835913c60bf220dc41b1086106c4238799107e037433d85071a621a64422852d09362aee2ae86f51b351d2e2bf83ef0b29106e3a587ff00122aec44988ab0626229c24d841b1432144c3f18cbb179a0da45a34cbb9432144c3f180c30a1e140427c867b0f4a21f418e82fd039e326419f857f0b2a20643a8883105da2cba20dc35306b620c420d87e295771d2c0048abb11391d2e65d874b0ff532ee004874b1b5a226429684b906260f9c1c38ac714fa2e0c189889510ea32ec50c86070a1613f460b8900958f2b1c296882d1ac20d6c1ac84f91b7b1f7c40a8dbb81861d426d6c74b112234c60048aba8e9736b43a588ff06b636443f4474b8a5a0c745b080c90e9634c26d6c8ff069a0c740048abb06b61f840618dad05f92aee18e80d715761b526dcc8ff0a0e35826d9c85304e136ae1a280d10609366e68a855d0ab62c340478a489b270f041e182b50e1d35863ad8c19876a15721f3c3e507ce215c29684ba972b30d460c8daa91772d7440b487b810e1c3a392c3fb0fb10e1e0108025098106162288167027505d6186834501a30a340fb40099b360344423884f00121f543cc883f0cf614346778a19069a1c94422852d1a62239468a8175030a0e1a392c31d09a6210c41e80c505fa073c6ce40d1801203443f18d611159034606880091b261c9440388a50fd6061c189888d10c21eb445d835b0a1a23941e486990d3a158429782b5054619f45ca47259b260344004887b01921c9265fc67b1b1d1c96392835b0fbe1f845aec52d16c11c9650c88ff0e4921ee00480d1063a0c1c1bb887b1a621ff243dc31d060e0ddc6c98599062636a423a84d710f6102c1ad8cbf0fbe1f842838b5c9b570c4c15483c881a3002418e8d9301ae0c1c1bb80d1115a201c3f583131b43061c6c5c35b0785034606b86d503ea134c0048d9301a21f8c6b0c893147f0d6c38840d1863a035c183837701a20eb451f8313018a21ec50e8acd869a0bf251fc7ef19de1f3a43dc3c3030e23fc3ef40d1863a035c18383770daa078c06280d105fa073c43d87fb0fea1f3c1ad8d5a90f70c4c104802701fa05c41e1835b0fbe1f6412ec5071b3903461a680d118de1f3a068c313069a0d9c1e083c30552061c3e840098012213c12e8847108a14b433d884309ae126c06885b1159909760048847063a361c06180d709a6210c41e8d8b10f60d346ad40099b26097445688590f4a1ffc00483130cf62274449841b10620d4c1be8b1d14320f040df875b0d4a143c15a8d608837030c18e836905fa078464c881884bb106c0f18d9304ba201c44d8db30626030c18e836905fa073c0f08da11041097620d8d93001236ac205831d04ba36d41bb837d060e28fc417882d1b6f03245b04db58cf61d6c6988a3f11220d4c273425d83c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe041bf85070cf62dbc55489c115422c242f34b478a0e080c34f83af00121ee43de8a1914ae28fc60c858f0bb617ac5a384b69883031c3f44c038a0e19ec10181cf14de163c511862d869a1fe425b42038d3e0ebc10145e7804233fa101c2030bce0ec447f45e79b9a0c3c2f383150622141c601862d106d300e40f880503b60d9c17e80b30a0e24a4633835b0baa34d45df87e88bcf0c3c36480090f961ecc18987b103b6179c0c387af15ab0dcc62045e78f62141c3d985e70f6a18b61a98a188bcf076c283836705fa02cc66c85070cf6319c6ce86a50baa17843dd85f90f9216dc326420380121b2410185e71b9a18b237cc36905f918b61be862d031a2cfc283867b031a0dfc1c08a6f16122dbc5e48ad48c5b1ecc3da8a3f03b60c6c1b38c410f5d179e6e681f90bce063459f867b0a0e1a9c2948473179218b22f3c7b90f1e1ecc33d850711fe29bc2ea875b0d4a372c60c86f90bf2300c3e48c370bd632ea101c0090bce080c6f74b41849a08941a24203831a2cfc1bf838104061fcc3fb867b0a0e29bc5b78ad5954203ec2b08ad50bd6176c0458b411395080e0c68b3f04052b56283867b01f61dc448088118bb61a523b8c5eb0d29080e283867b031a0dfc1c0837711fe29bc1d98b0910222a845e480fb0ac2113c24085d90052344c56a82028bb30dfc1c08acb0dba1c0c3b880d319f2122a240c5d9090137ce04287329bdf0dfc1c087bd0f721e3c3d8867b0a0e23fc53783b50766158422785e11b3a176c106808b1a19179e00486c91bde179c6f8c35911b5179e0c68b3f0bce2bb63f987f70cf6141c35385290c59179e2f388f70536063433d86a50bf237c4576885c9be3141c35386a511ee0a8c15a818d167e29bc2e18aab089e1582576c50714de175466c86528bcf063459f8ac10fe61fdc33d8a6f0d4e179c2948aec9bdf1ef43dc878f0f6219ec28388ff14de30643528dcb0df2300c2e18d9d0bd62c04686462d8df218b26f6ccbd11d2086a6f5c31b11e937a606387ce815b02b43364b418e062d026f3c7430ec937961548a9295db0f1c15d8aec9bc70a443124cbb99761f1a686c6dd15561dc46864c038bce300a6f0c2810b39377e25b856101de022c59b8411091600cc37287709a5b30d46964ddd88ae170c0e5c50103952efe39982d915112ef637783f2918f231c15f4aed977e0f1c5de853115d918b631686a49bb71a1429486a697af114c5eb4c198d0a14a460c86a68d230ddc1d986909bb30784641c0c319052a5e194835b06b21fac54b88209baf2d5c2c1868f0cd937561fa801c9ba70ca41ad8dd301861f8a6e9c34d1b9e252a5f0c60117c135760618d5d18a6020a6e8c29b0781373e0ed82fc9b9b0d6447f4a9783b634ea241c5e509062a5a37cc5310df118b61e3856104f618b26e5c18f078e02442b04dc9865201ea354c47508e61aa26e3c923109137161a98808977b300c5de86a49b6b00f400e4d9b818a2bd26bcc4ad14f21652316c09100ea18b439882be9abf006c2164cdd856a060c1e34c6d82f6357a37ec67b179e300a05ec3ef1b3a26dc25781d3093e001c37e80bc98630aa45f64c1387e2271c5ebc4570b2d2d1e25789cb093e1bee37d80bc95ff016c0a2813b003a13cc6bc43e787de203a1c3cc350d3230c44f44009870e226c1f3803b018a0e1c1f380090646077c4568aff0fd614240828c5305fa06ec1a6809f044631746cd887295ff00ec0618323020a314c0ef81a3010607bc10d8ab985120c12265c2b107910f9e1c388b9115a213c3d68009100e0c4c18e8b83114a126c28389fb138e02cc1f3802709961fac0c388fb19de0d6c5a344cb8a0e132c41089bf86b225be2f6869c89970c4c26543e787d6040408280c902e212fc2b083f9081a0f9a265c0c3063a0dcc6c282fc87cf11fc2148872870f0f9c4238387064600242658b831825132e1f38847070e0c8c004884912de011c41e84071b6a132c422496f80120e1c19183e71092211c6e188450a5a07f441e8dc517ae212a1f3c38700760e1c00483e712de16d4636496f864607cc1828b8312de224c435889d03be086c1448105136702cc4dc496f864607cc5c186d501920c144d9889110d2077c10d8289020a02cc06189bf0fc10f9e66e8009070e0c8c6e18dc507ce22a445381df0c022a0455c81e31062086c024829b05a218cc2f2881887cf0f9c4b7889515fe22ba4b7c32316de25bc44b4dc58646367e2db8d9e9b870c8c5634cdd880e00241c3832309963374453889310d622741fd8a1f019203140804cdd80120e1c1918407099633741f3852d1b86225443688af0906141c2ad4dc39b6a2f5c4374d9f91a60c8c47482df01aa210462a4cdd8646367c458889f112a21b429683ef16c2244c0648cdc9b3f0f9c2968d9f1b861f6447d88669b870c8c06281df18a623a46e1821a87cf367c1f387e09b3f0c8c0618d9e8983258c26041fd87f607f24d9c52d097a198c4d944c189820fec4334d7d8b6e35f26dac3fb0a5a07f2592c7cf0fca36fc3e841fd83fa2c924b7c6011502277c4b74d91873e020a6bec497085d2aee15b8ca8870f0e1c423889315762e5651f87e295770c7408d80c3193220645e68af4870f00241c38b83108a210c2968799107e037424d867b0a0e2aec47f438780120e1c5c188a30a5a22646c888fb0fd1) (ReplayFast.packedGroup 6 0x143c3b84d3f82ea31e44a74b0f8cf61a5c50c8b51067e17ac2808b0e9577328c33d85990d3e178455d8e1d1a7d380e0de8e1906b6388470187c90fce0c7426880d7034e030c07f4e038c02387c18e8e029c3f1ec415b8c289c0719ec2cc8e0301ae387c1834e2186b60d4c1ac834d037a388445087c9103a20d43f3831d0936030c2aa89550fba21ba710c67b1c3a32a270fc377156538761d98ab29c3723c43f34e199946200c6df87c9147e207418e8dd90fcd385e27c875094231754326455587f628442aa4e1587de318c2c880b714f11c060bb87009c27066c00d8853133d33c643c847508e633c2378cb5114fa27a437881c503920822708c34102751c3e0a7870e972307045c8414b82961c3a707c62b078138361f183e90b212cde00f80e5166e276a705c0c50209382615b8ae71815276e014802f13b5364e53e83c3029e364a703c4490a360512702c5e9101d380e3d887c915761f1a700ccbd11d237fe588821c9bfb16dc4748c7b03de087263dc5b711d231ec0414dfb96220bf247ec03f062a23f445a8311100a0c3c64c881f03b60b4c6fe82fd06ce37ea6fec03f062a37f41ad8c409bfb00fc18a8311100a326440f867b05f21a5c2ea8d469bf70dcc41b8911969a1fa247ec03f062a37ec438862701ba0c44402830f1a6a37f445881f3122223f26fecca5076206fa6fdc03f062a0c3c33d8def11e231046fcc2fd1bef0d344c14df5818e1f9a6f7c1cf1b95360e0d380c30209242e204890a9af3010408249f585622e8a2aac9f5155d00fe01f81cb0aaa35e268fc1bd1b0607e4436840909aa011c48588af0cf623c460187e51a3e206a3eec4d50fba03fc08280d51ac535e61878def1af206f46c1867b1be207cc6a585f90d4937c633d88f10fca326460c881a9af30c4c187867b11e232646bc4def8cf6336664c8cd89bbb13445c14cd991e233626e6c00d0209372e1f78d2e9b3f17544b64d8389a22b1a2aac03f03960c3c6528d830aaa19ec0de88f1195613540238d9f0fce077c64c80c317a20bf2655c7d919323064407490b8b6e242a354c4d5008e367a2aac5990816101c6c181f90cf600fc0e5830f037a1aa43ad8ca711e214946558da50b46069c0618d9d09360fec25f80c901fa009c2aa43c586b20f126cec3ef124632640e78c83102d168e3eb87e107de27141fd85330a7217ac35585a29b0700fc33d830f11e2326466c83131af31fb43e78d1f85de320a67fc0d7098e1b5467cc3f9134133663f48dd9103d32ae26884c69833076c6414c0386b232aa478c35b11d50ba624d82e8807f106c3d8830f007e1f1c0f988f10f9216cc60c48f183e60c240648c030f7616d447883f90806287c3e14c038cf617844c183ef0b2e318c1a68ad5839e1fe201fc41b0f620c3c60187c915aa1eec2db803f126e32643d94ad587de248c64c81cf0f662b543d78cbb86b6317260cccbd11d22f72601c67b03962aca5cac1fd07f61a842d04b6f96ea29462238a50968f075c2f2896c9623077c4024aed8fde0da43e74a918bd21f9a388c9c50fb1120647587e88397072c1d8892e8397072c33d83b106fa1204404837311d61f4a240c67b07620d9c1b488eb0fa10ede3da83670f65072e0e5830f173e360c18982ef83be07843f641cb861e0ddc1be83b1076e1ed43d9841b0f62076c17e8307060a33444a781f3018e05943e387af010631744928ca90f7616dc3e441bd84060ebc34f80090f8a06f40e582ef090220641a688590f4a21f45ca836910622864287850117da2c7c14f8d2c85df0d341be82ef1061072e3e28315115506f664c8203037a1ffc40c81db147e2f641a441bd8d3e0ebc10180090f8a0c440e581bd069a120440c82a907811c060c489e889030dcc5ca41bd83960ebc34f800904061f141888c31040620641d7869f0012080c3e28311039619ec5ca8a3f0d4a06f4418835314322c7c53e8b511bba1a5a0dec5f90d3e0ebc36487c5062207e45ec81bd09f2120452b41bd875e078402d807f028a04440898171037a0f1c04f8d3304e228f42ecc5f1089112062ea85e1115207845df41cb84060df441881cb069a0bbe1b487110fc5072e34f83af040600243e281cb075e1a7c004820306fa20c4177838106fe28fc0e787c510b21e9443e87e317b2204c0e98733010a27a45488c25093e2a8425984f907d6051404c801c83970e041bf894b103228645a88c350a1e072a177c3af0d3e002410187c5062219ec1c0837f10b21e9443e82ef14f626f41f884810a0224042c085db0b2512064ea8aa10d32179c1da80e885df0ebc34f800904061f1442c87a510fa02dc177850f0a0235e2177c3af0d3e002410187c5062228cc05b867b06fa1e9443e869914ae12bc1d98589040a0834336802903920bbc565441b86220c4c3e5420398060c3c5a3818d167e080c6f8841b06362bb220dc18d061e2cfc283867b031a1a9c52b86a511ee372c5e485610b860a8c2278aaa8407300c10181cf06fa23fc1ac835b083632ec283831b0f9e1fb452b85d5177e1df220dc69f0406300c5a388ff069a0e041bf837d061e063459f84811052209420d84b903a6306461280b70e02347c4f4448187020dfc1bb818d167e141c33d8347020e295c60c8b11016e2c245b78bc90ac2120422785d91a26034c38081d3184932ee18d87ee9833)) (q (ReplayFast.packedGroup 6 0x4c6c1814509aa13e41f384ae8fef32643e8836715e91aa651f87af19321aa43d947dd86fa0d4c55b46a986e62bda2d1ccd917562c943ee866f037a108433d8a3f0fee2f846ee86a90fee19bc0de855111fa2c246538cab1b4a168c6ce82e907f61c3c35089e68fef19bc1c487f70f261fcc3f7837d06a62a1a592ccd917561f7433784210cf628fc66c866f037a329c5848b251bba36943548cab0b46030c130c36904c1168e3f085a305d12c961968aed0f9e030c64c8e2c8fbb2c9433d835b03f21f741a983591c221f4a3eecca7069a166433781bd1b560ddc1cf83a10d4a1a9c0418607010a1494337857f0ee2009467f8e3101860bf43ee81cf0e9621a44288a4e9c631f5c52787e099ff134467f4b258cf628fc33788fd037a15445928e309c670df455b4e31961215fc0128ab706fa1f4c56b8e119bb22022592ca3f0cde23f458481f90b3206f42a8857f004a2adc1bb8b251b55009601280230b3d2c961b38369164937ce0f08b9e9757336433784211be61ec45d5834d06b60d644d34bab8f6219ec3dc87bd0f1e336433783890d2e2a1c2f6837d076e23c45d54df38cf6166433781bd03f223c43d78df3069a0d4c1ac87b50f66255c4aa8dab102615fc429847d1a6e031c7084df38cf623c43d787bd0f1e06f42a888fd0d322adc287850106fa1ed43dc87bd0f1e36fc19f8df30f651e1e39187869c2b14646734dfb8bd6164266cc7cb0cf60c7466c4d93863627625e3c31b178d308e18d830697cf031c6fd4ac1899e101a33bc5e1117a143c70a43898c4e108433786750cba22c41c4880503be19dc41b835317cd19de18d81f3009231c42da8871117a144c3f48c410df10e2631384210cde19dc15b8311071220dc1be83530781241e27c807e8713189c210866f0cee0e243f4865d0cb60da44838c03103e310469a81e100b625543998ac110e200e45f4cbef00392b061c487e9158222f445584f91845241e33b8627084219bc69a8be88cef38c46c9866f0cee1a7c4834e319b2619bc3e54e2f9ac610a2483cae31706134448388ab08ce21c2716c2ef05f913be24e84ee9b27189c210470f87860f04046870e9763126c5d84d2d853e34b212cc43f04b1276e23789da97c30d645f049bb862626ea686cbcb1a192ec632e8bb09a5b0d64696425980ee09624c9c36b1325276e00f89da97c30d6c6c94a978cea2f8253cc34d152d130633c84c0943b0fa453c416b82d6287266bc67919ad38ae18b8aa6998b16cc6624b9f863a2e7a512c6bf14490ba633c82e89afb01146be4cc38cf2330a646c6bd191901fe1b9807e99e706bc6794baf86da2eba171c32705c538a652d8c6a9c4f007c0118793056e082a712c6330c6e113c2444e2381b2020a710c1830791380e05982609bd313547014b0f83e6352a210cde910ba22143d4842103f22c3c51f87e7150e0d341ac844310392a1e33d86a511fa06f42a88e21078209ec5434e2194321404287867b11fa1d6c35283c1078614e413d8d2d011a231a587cde9037a0df441a8a3f0fce0da45878c991039387616180829bf3076c1a44de991fa37a433d8b091c3a1d6c5e786a50bfa18147108b130166300c210867b03f20c6c1778df896272c545898bb69c43062415d83c69327341c1a28235047211f44c98ce688ef0dcc23b4e1f8192287a70ec4211bd223f4601837719460ed470cc34d03f20c6c18380c901d20bbc3fc4e17951a2f8a707c7e906d2207c6208dce9c1319ec70486a49b270d4c6c94e099c1e1a5a6f4c421147e37a2701c0471b0537a66018ca3069a2eaa6c9c7d31b8a306618d8c18975707e44d3832314870bbc5cf49a78f5e110c3d949938a36269a372c1cf063a0bf2210ca430dca200c21088fd147e1f9c42e88850f5219ec0de8c990ee220745e88b0f0d4a1a9c6c98353106a031c4c98aa502e20f1c15182b51732176c3ae860d0a6e343a5ccc7710d2a14045cc8581171a164c2568baa9b2719ec3b8833f143229f4280875c961f0ddc1be88351a0e296c0638de8884310844014ab79b261a9a210c7c9110a1ea433d88fd037a15444788c990fce20745e88ab70d4e364c1a988350842264e27c85190a361a542ea81e100b6264c2244ab781860df441a86911c2e2862372cb0f156e19ec47e8bcf180628fc3fb87f30f261df44c18a5706a614043f78e151c061a9435385fd0c0a1d9439b86e50e020f1c15d86dd02b200ce01980ec9c071f3c3f687f70fe61e4c1d98ae71be737cc6054de98892146c0308955184711f40a24be98cf60e243f488890f56217c1be8ca3106e0d6440f8bcf0d2a14046f98e08961f06f455b87b10cf61df434b8a57069a0d641ad84f90fda1f3c6f481a7154921ee00f887a956f290c33d88fd179e0adc584869f075e1b1c0de8b0f0d4e0f1c29281710bc2295c31c84f9156d2c3e15b8ae7161d1a461a6831d173e073c3484b0f86fe0adc2f08a571c1a2d5c31c85010eca1c8c0f6820b003e022c7044abb96a2308c50c4a439c0623f40de867b1576200c3d4888510ba36fc40e8a3f17a21f9c6538b0f06a620d40638e1906ee1a94353860717d20a6c15a8a430baa2bd417a8d16948719ec3b8857f12da295c4e281fb0a02290c2cf4be98ee20f1c0bb818917d2140424e8b130d2a12bc072858f041938664aa8a5d1a0e204c23e8e068ee3) (q (ReplayFast.packedGroup 6 0x19bc70445ff86b619ec3fd820310aa21d4337830f1bba2244651889705a61d6c35281bf067e307c29c85f90baa17ac3b281c7092616dc32841c78e46080c33786a50bf222443fd81db0f4221d443384050bfe22546538cc3038e1b740f1882d010a01222ffccc5186d071e65381c719860bac0f545a3807e21543d088750396080c1898cdd0cf60d6c34b833f078629f460f85eb02e62402250c50117f510662db8654807f28fc01f82030cde108418e84a10b460c741018c99164a0bbc49d403f947e1ef43dc878f039612ec2a884190f6a0d4c33d82030cde00fc1c48ab7150d106651f87af0cf6080c3378421039612ec2a8836908320d643d980c70bfe0e7c1d0885308fa020c672805509f204ec52288c48bff1ebc3d98369065a32ac28d85fe883328fc3d783690cf61ef43c782030cde00fc49789a7156e1ec20e5c6a10976106427c81cb063a326450c834d0d22290a350c4bb08321f041bb837d0f6a13e451f8a190f5e0d6428d8cab0f6512ee101866f0d3e0ebc00481bd0f811286101831d0d51106620c87f706fa12841ac835b0efe0d343508202894319ec20c87f706fa12ec41686970bda128225dc40b097514ee023893689770df41bb820319320c742d186a90fba12ec29d47f786fa0ddc101866f0f821ed4210881306b20d6c3fb87b290271f04101866f08420df43da8377125e1ecc51f87f78f5e32ac1fa8b8e8def2c2439b8b1b0d45106620c835b06b20d341be86f70f821dfe6de882c8def0df41bb82030cde10842ff86a1863a1aa452145ff8f6a1ecc3d78cab018e01845c785f31c26051220cc1cb125e0df420c87c1105a128640a83671be51066101837d06ee1064250831d0b461aa425d88330a77364c3f744bb863a290c51f865e894312e4101866f1b4a0dfc1be87b90f7a0edc3dd867b147e286419f8771134e140460587370f620ad4016871d09422e4220cc37708320cec25d441986fa080c3c787b90f7a0edc3dd867b07de1a5c51f8be50bd6176c4d38c0b0f620ad401689d3011e106225dc37d06ee12ec10187c3063a1fda25dc7b5067620ba23bc82f06d21f8219dc31d1369072e10183770cde0c3c18981cb07621f043fd89a91b26224444a857f1946225c485886707f607f4350859a84c3077c63d42039132098445581bd040620dc1a98d6e8407080c1c488b50cea22c42d8869f15c6100c33d8d8d197e207c32f8c410fd2078417e85ad177e0bfc2f98dd884c32264130897f0406133c25c8899071222d424984bb116228fc3f4833b100a0c6c29d8837132611dc40f453b900a0c6c534433b8cea23f451f8551071222d41018c3110260cec41b44ed87fa27ca19dc3530cea23f42bf8be116a229f41e08b1f0406102c3d588890dba1d641fe877f06a619d433d86f70b3e1d6c30381e70a7617fc276833a92ff080c2678899071222d4249837706fa20dc25d88b112fe201418d8a65175525fe33d8dbf11e2128a25dc4030b6225fa130c4bb100a0c6c51f87e9018e098451b881f06e6373a51bc83713270d4c497426186360982475c3690fd112ee34f8ae311fa0e2445a8203097628fc6188813106e0d4c4754813903e1fa424988130e6606ac16c8039014923ae34f8ae311fa19ec44487ab10be2f8453e8b1f0ee20cfc55d44bb8cf60ddc1be8837097623ac49784a28ef31f3c1b987ec8cbf0da41b387d08c1300bc6f245df837e286422b84e11aa1119e2f785df0ec910565c580ea8407105445588711132119c1014415932620dc20a8899063618245f08353071222d40fc837d11121eac58f83c30782062414d865f071219ec64c8ca7118d197e45881f30b662f72304c389116a07e434f830f11fa19d457188b103e616cc63882cb1bfd10564028899132620dc1be8be1062230c440f8871005e0d4c2a8867b11121eac42f8a3707de1fa45f28373198237c425c8e1102e205dc0c484150cbe197419c8a19020e13e409f80b30965105633d875b0d4a14ec3bc877b0e721bcc2008609082a1b62708c31106a60f0a6f8cbe1062221c41a983ef005e0df406e869f15c6136c3ad8a190a4a13e46f881710aea11fc20c4df186a60df41e14cc197ca0c4433d8697194e17ac2ed87370e020f0a4c9ccc1132537661b58a5d1a0e339a638c31b03f22f1c0f985b31c462c446384cc191320c6c0fc8a3f17cf1fa4534c36917cd264e4028cc110e222645f083111862207c1b38389147e264c45a87e9188229a2660c37710e2201444c899397c228dc64c84a289770d641ad84a3903e1fa46208992882b0fb420a44a187f615fc661859b03ce1a8430384bb0942128c660841494d30e841cf8853010611f402a81e114d204ea378c6f10cd936762f58c0a971f123c2f98b8e9b1b0d644964d1f8742364267fc2b51c41242e26a8323008e26a44ec890a95e30dfc5784cd98a3611222ffc2a9056a17fa0e3c3371986329c0e34cab86d62974683844897c3336444c493b818a0bf449d834d0cf619bc58483890f261fcc576837d150d24ee6c6803b12752eae0ef8dfc964b37c440047dd8cde347c40046a98cde1aa451f81bd0aa223f43fb867b0cde32645928dd90cf62c243c887dd0fa52c965848dc510121e5471947f7947e19bc0de80c50fee13445a147f78cde326406281bd0fee0da417e81e1102e126c17e81a7001a) (ReplayFast.packedGroup 6 0x37433d8a19037e1a9427c85010a1e09ec2e180011932231c15f879b192106f6070837d0406017450c850f0a0220943cb837f070219bc27b81bd0682062419f8900837b03841be820300ba286428785010cf620943cb837f07020ddc33784f7016e12b4254833f143a2aec3b2866d0fde1b6c0e28d93124620ca070c05d040619bc18a80e1078605dc0bf81710782023427b867b143206fc35284f90a02143c13d85c3176e2bf40598369028a016c64c8bb481c3326451f82030cde0c5427b80e106fe0e0402e865f0ba6062450c85010a1e1a846fc80b303791a8619f8bb48ba728fc32f80e103f2174c059831b1c59038664c82030cde19ec5848203065a28fc1bb80e102e2017418a8a190a1e140427c867b0776197c40980b3016e039425489370d42008c10549378f9e1fb46838a5d028a018457c4813840628fc02e83151432143c280881306fe0e040de40e1840619bc02e8a3f102619ec58480e0902702145a887f78f9e1ccc3f640e180ba080c18a83c90ba6286425484ad0a1e140433d80b7167e0dfc1c08389118e038407686f384021bc650e859481c30cb407086a18702080c18a866f143a1bc22e9c2030cde0d0427bc67b16110d06101805d062a286428783c901de02241bf83810cf6268c0dec33f176d01761ad805c815b0ddc4a7405d80ba02b40b3c3530fa502fe02280a4815b01742ff834d088601742ff81e100ba0d4c06387ef015a080c33783150cf61dc44128797161217fc210834d037a037405f800102e206ac0cd813314c20b1c133828d051e174a05fc2030cde0c5402e8353015a19ec3b888250f2e2c242ff8421069a06f427c88ef02722a8434a85c10be225fc2c482710b1e264c14d875b0d4a2d2458086a0815b01741a980c7040619bc2ff8421069a06f402d807f027623bc23e85f10c2e02fa02ec0ad00ba0d643e8405d815a080c337842102ce031c02e423b863637f202ec359040619bc089834d037a017411d8ceb0a36051423e839f02e2080c33781bd091e0d3427b82030cde0c5433d83590ee220343ca8b09069a0e243f683410d4a0f1c379834516ea174a379c1cf003611ac2ea896d1731174e18680c901d203b405b802715f625fa1a0c2030f2a0c541d98341039e006c102820d08d600a42ea8b5712da2bc21a0cba1004e00bc00e83f5101d08ee02e867b02220d34101866f04760ddc1a086a50bf21bcc0a284f90d2a17542e946f3840619bc088805d037a08ec1cf847c847717041ac867b069a080c33781bd068a08ec23e8083028a021424c84f915421a5437987f70fda23a43c447f7840619bc18a867b0d4a1d6c0428771101a1e54584897f07ce163c01c8b01014a2c4c14d8b488de7080c33d866f062a13e434a8aa106b21dc4406879516120ed45658c0b0da612842c1858f132638643f6405d8222044c02e8359069a33ac028808304762532354c0c709ef077c1a44167869a080c33781bd018e059c09d81ab0ec5059e028834712ae3642056c2030cde10841a681bd04821aa437985f10be631ac27b811503c2214c05687cf02ce004413382350682020c24c878902e21f3c10183151c31059e05687cf069a37e2056c5f10be631ac27b8115069a214c0f0810704060c542ea8a570a0219ec3c887d70fb619bc0de838902ce099c11a8341010612643fb80b30016318c05284a702e203a405688130d4902b6101866f0cf61dc40de855107120e0449d893701591fde04282030cde07842ea8a570a0219ec3b887910fae1f6c4d386a50fee0fac1f7801d00721f623fbc7f7016e318a4d3c2030baa0c541d983b518162e845c6802707d61e3227bc5f10be631ac10185d514ae13e4337894f06ee1d6c29284f68de71aa4101866f08421bcc4d349d380a6017c041811518d5269e1a687cf120f0b4c0ed8d4706911bce101866f0d52108448382030cde0c5433d87710f221f5c3ed834d037a15441c481e102ce09bc138823906820a6c429814702ca0454635848f134e02cc00c846b09f22a8434a89d5096224ec2ed849d0de5269e0f0830d03c6082c013802f003a0fd43ec416780a6017c4aa808302ce04547144993840619bc18a867b0ee225fc1d9893b041a081425580290cda2b2c0e486d292ff128450e85951856164249dc203062a29ec1c0837f076a03a448585e68de71bcc37b4907869a0784483827110a60e844a7490780a6347c4a746a9840619bc21086a90be217cc69e8906926f2c2433486670b0215fc50e86f7016e34a2483c5d5120e295a409c3c70de62e62354c2030cde10841a68813069a080c33781bd018e016c35487dc92172c844ea80cf0d262d5a409c1110fb91fde25085c7143a272c6d185948fbb016c0f08db28eff149435146f3840619bc33d86a50eb6329c30386a08d53066c09d46a1840619bc18a867b161206f42a88a7b162a1bcc589877b0a1e275459145ff86b237120e5c79b0e6d071e01f81cb0ff6071c3ef87c10d420d642ff46a1807e072c3fd81c70fbe1f0449785ff983220520e5c203007e0c4c3e081c70fbe072c61888150b47078429dc31d1905071e01f87c1039612ec2d1835b125e0d6c40a85ff0d22225c3fd83290a0a37740e34505865216dc29d41c791220d6c34888970cf6215443a82030cde1a5c50c85d50bd6176c28287650eb614e40e346918406)))) (q (q (ReplayFast.packedGroup 6 0x251c35d86bd110a0eec5da8341129e1f6c083817f06b602ec289812a86830da46838347068a044414885d1010611f41a043bb856217a431a43b58ce62f0217ac6b70d6a00e44c4834a807313d4481403785ea141c01b835906b60ed41a6837700ba0d1c1a283bb10421fac11c82351a0e04446718083018e016c0f083f5116e273c01c887287770ddc01b834d068a0d1c17a855106b20d6c1da83af07761f4411c8235185a149450a86b70d9618ec321879b83c2274c13843bb85ea00dc1a6837707760ec61a28239068e04446838551075e11241fa86cb07621ada379c34504720d1c0888d07018e0784673805b0e660fd445a8b4b10e200e601c8dd487eb17cc3ee43bb86ee00dc1a682f507730d144c48a150763149461742f5806e0d641ad834d06ee01741a282f5115a20843f58239046a341c671847d0de50bd61bb8037069a0d141a3835b076a0ecc1d880dd05ea1f8c1dc8c791282349c18d80d1129a17e44b343b98a8a251c50a86bd0bf2256a17ac34d068a0d1c1ac835b1a0e044417a8819047208d40418bd9089201540f082fd06361ffc5d08027005e00741fa886a85eb0d341a2835901ba013411c82350e6609f602a847d1a0e09f2026c34d068a0d1c02684b918f2349c146847d126d01361a68813068900de1bb805d006e05c40bf818d009a197c1a2879b06ee017401b817102fe0634026865f068a0d1c17a83b9077606240bb832d01ba23ac4c28273050a0a0447884b918f224ec4a08d27063603443e78967142a14945b0899381be038c20a49678c32256e61487e6929b28544b389029277197c1a28d07126e08e4399894100aa0c6c063814509f21a745118cd916621ffa49bc34702220d1440c8d270106174c49b48f182e205fc0c6805d11d6197c1a28189065a23c456187d70fa21f8411c8545128e285435e87e70c462f9460480811b261cdc3e7876916e600bc71248f18cbe0d1468388130e6601544788bd9028a07845208aff01362a22478c65f1a0e0d1411c83410e65204e40c8813102d23ae32f83450f2a1e443d282390e66341c1a0c05504fb031c703404d85ea00dc1dd818902ee05fc196837700ba013425c86731b4a2f9461a81cb130a09cc13e834106d21f5c4a64341839630d45f2818902fe01741a0886112990d061a281cb186a2f94120818d031205fc1a08ac30fae1d94375823d170e29645484341868e0d141208171022223c41a38111068a09040b8893a809b00dc1dd818d031205dc0bf832d06ee0174475836906821f5c3c885e9130a09f45f28c3503960132475c037077606240bf837700ba0d1411288eb10c22f9461a81cb129b1d9437585ed170d23ae1bb8345044a00dc1dd818d031205dc0bf817100ba23ac56187d70fc2251c35e87e717ca30d40e585e9009923ae1bb8345068e0904196811111d61e8c44e898504e624ee4c48083126f285435a80c700a2159c0a248eb86ee0d1c088834504820cb447587a5130a09cc478c083047a2f6450d8d0291d70d1412088138a8a32823fbc8570f4624020e5c50f03950bd601b818d02fe0ddc17a81c48f3722b441087eb0472341c67186f38a362b7a350c6b513120d1217ac241006e0eec0c6818902ee05fc196837700ba0bd42f487ab130a2f9461a808110be09f4026c7650dd62e1a01bc04d06220c5427780bb1252017401b804d06220c54277830f0a2602ec4ea86a08dcf262435a46a18a26046c12083770d4217a434e46a19172250418284a90ba60d2c0b2811709ea34ac35b45d38ba22dd2277c30f17cd0136032804d079112a64558a63114511de6958381928e228a035c53d143e1ddc3bd83e50e6e143c125404d806e0ac4026824100ba0e0423b806b02b630ba23bc37705e90e0612083770a0e0bd645c88eb068a26240de406b97ca01ac0e5c5ef0d3906f669586b480d7217c3d58d2c809b0bd41e4803700ba0ac4157896f186a2f9419683770a1e072c035815702b62d84074850f0a0e2f9405b8c35068206f4026892c84a31af435a404d8d1a01320dec85910c2215c0de885c809b272c36786d30dce01341284341865a0da423b87eb0fce06f43f14251868a08940ea825083970e2c4c281cb0e8900de01b806591e2198c64f403786ee01941888315006e2012032c06505eb09e41e4427b97ca0cfc13d890081c319fc28084ee806f310401b406580ca2d4c070406586ee0194070815b185a071215fcbe512b6073446641c5894622aa01bc65f038a383c40f87e905a20bd46838345151208e401b878d08c6339a125cbe50d321a745118bc90cfa115436c41c58cbe207c6bf87e880cb0ddc070806b00ca055c0ad80b700ba0f245b080ed185a09ec0e28be50cbe0d04511869912b62f2434e867d0876272c1a287310da608941258627056e1df2125c2bf0b1e07fc1254341816613e425686f30cbe1f3c3fb87ff035624da0e2c1c504f7143c1f88a22838b02cc5f281c504f61784256869c84f7287461341c58cbe37e44108819103a205c0dec6bd128d0386196805d01c22cfc4c240818a1e0202070c05d07920aec5f2833f037a288c5e4869d08aa03820dec085067e197c1bb85070a1e038442c885d0fae2034430894f0d7a044435a83450522020a070c32d0e6e1d141c5405d80ba080c3378315037a0f0c0bb81710782023407084f70712) (ReplayFast.packedGroup 6 0xc1c178814481c70524409807911461af40718b6508fa28fc3f440e3916215fc0a48d43102601dc07185f90d6210f45b1830c81c7052445188b10a4a26e443885431a86204c24c808510be222435e8967100a00dc4b18005077e038c0e0820b03d2033a0a4c149054e2624454885910fa1e9423b42a7829212e42a288eb148a29a451a8a7d130617843308e0d0b220fbc1534a7d90ba221453d886e94d322bc44087a710b611da522c0050ce215fc4dd8177004a0f045f28a450bc202045e18e0d15192916338857f004a21744428a7091d7052445a89bb02ee217c44487ab000a23ac1e041498972189c5228a691312216443e87a514e2229c53d886b0292310a53dc989000a0fbc5f28a230a1e0f0c19f818913961b3c39c8767080212342094a71800a19c42bf89bb02ee06241e08c4f04f529a65228a63800a236c4554a458a8a32544e986bd128e0e8c61c861d0a8a2d9471189eb137605c446c84f9125623ba23ec47d0066385446c4a3f817631ca51bc6190b6623a404e8654945b125c4d247f781761fda4f9c083110e188435a49eb82fe26ea4e9c4cd158213224ddc005078511a64ad85430a8e020c4748499151e136c4b385b7017e1854545846919cd24ee022842a88ef001449d42a7800a0f0c0bb83c110e2218c3ce886f054e11da409c8871025269e0ac853c93470e8c182499f855200141df470182ee17b4154870112021ba45c44989800a236a01bc29b006e0aa43298ce70be2207a478c47d11b2146447849678b6e23224adcb5f09b615da49dc3c3078205dc475493785620f02478c6b30c2a112428d8b6691d702045f28a8c83970f040e58be51a591fde49488aa890f121c2b047478bf229c2148c5d10522188a15dc18905760f22381c49d096118de0eb82048c6b05a427a854a8c5f015c248836b05b228b42f98259133d159e239815688cf05345a943b390f21fda095c92d0fd9022e429865280cb01f406d403785360aa432985f3103d00ce23e851b11b1001601b805d0256001441c837906f6017441c868106a6218444687ad062a037423b88b717ca1a642878635104220e434083530d2e175434c84f9169a1fac03283c902e2000440382d30065019641c8b4d0fd61a041a986970baa218444687ad053600cc2b3880680670dcc6aa4005825600dc1bb806506a61a041bc837b000a00cc273887d10b21e9423b88a880671a041a9831501ba2d345f286990d2e13e4283850f0baa21f442c87a50c6a206404583c902e200043ff82d30065022e3d2885910fa0a6c01985670ffd00ce5e688191aaa1f8a002c005031205fc0b8808b0d020d4c06e8983110a1ea442e87e70dba2f9434c869709f2119c000881d17a2110c401400586a60c541e4808b0d020d4c00280331b4a2d3434c850f13062f94442885d0fce34b440e8bd1088618da019c6731a8622846c989bb0ff90016045868106a60c545a686990d2e143c59f800513062212002c5d509720c541d982bb08ee26ec31786ed07ca00141f186df0bce104c01943b397ca0a6c42e87e71a5a2f441d986379006159e15a827a8767355440e408b8d020d4c18a80dd0d7a204c4a386b70d6a31dc29286190c2a350c6d28b4d0d321a5c27c850f0baa055c04583c902e2000454784db07661f843e78deb16c10ece0b88be509320ecc5b083b50192037c1f28307122618d418d83eb0fda2e3c57c43b380ee11243fe8057017d055e2388bc110f1022e24c86bd0536195c5f28085011606ac3eb827a811702143138001151e231c26d8d2d0b6e1fca032c12b062a00dc1bb805d075e1e5c4148065106206342838561185e14940ad86b70d761b2c2fc8619106619c42bf859d03c60a0418689850192022c076406586ee04ac01b80650ace09cc142827902ae0d341ad85ff0fa60ecc35e88130d6a31dc02a82d90c2a23742f98ce882af055c1d9cc291069055e18a80dd0d7a204c4a386b70d6a31dc03b8499105e149430c861511e60ed441988ef19d20f243e983fb00ae05c44138001017e1fba032c12b006e0ddc0a6815702b601945b087d3105e251c2a286bd0d7620d42fc8637076630a231bc835062a26ec3f78d930636308c6568e230c46077c1e489eb0b9a1744028829b04d620222b3c03710521e5c1bb805d02560c5406e8985071602140c487470e06204c41a82bb11d618dc41788f10ace1aec481c5f91851159e292856b0ace151c5b08001010603243f781ef061923c635b85250a8e2d8404180c9170118de25c85450d7617e431b863301161a4c0768aa101a523ae41288290f2e11da409c6bd0d6e1ad42a38c3e8c6b0c5461a8d2d17c6240223bc31517ca30240408e17120104ae095805d117110f606e80da825700dc1bb8837122220dc34083530256139c455412b906e1a041a9805d087a0dcc09586970c4e34d21a0c373068104ae2a88d2b116a1adc35a8c770a8e04aa21ec68106a6017406e881f087a11b42a88d2b116a1adc35a8c770c32187430a8547116211f46738083091e146c02b857d09b602fc6df8804817f23a405f443d903e154425c846d08ed0eee4028b110636310417e4341900a2c4421e412b8c3a185423e808319ce146c02b8a9a806f00dc444803706ee04ac43e818d165904ae02e888d08e211cc1da8879086e10d4219807300e201a423a846f0a8a)) (q (ReplayFast.packedGroup 6 0x296411e896880670c6c65685451ad62d9416f8d4500660dd40ef82fd001632544a3821b0602089a019c1ab0066236428c8b68815f07cc6a4405d939619fc60e404d889a145a01bc899000b0174026813d009a00dc02e800506a620e2002c04d006e0174002835b0fd5001606f805d009a218444687ad006e0d3400283591042059c456818d0a0e031c6fc880711ee2c5c5508c2f054602bc2ed85eb16263054100825101d902be002818d166a141c02e804d10c21eb4633869516ae1c343318c250ed202ba0b3c1e100b6031c39981ab0276339408984f90a36338c11c826f04ce175404d8bf517d1037e02e88b9009b00dc0268311062a0d6c2778353106d01ae46e80550105013601b804d00d6032e1ad816680d701340358037069a00141ad83590fa20e8c4aa8a5b129e037c3e780cb15861f8c1e38b35185e0a6c3f38525142a1adc31d879a81970014035803706b60d341ac87d10746253c06f87cf162e1f6c3c887d701ba15440ff87e7166a0adc0bb80cb01ca082c0e08c250bc227a41418632819701ac01b835b07460d3406f87cf000a1f9c59a82b713262c5c3ed87d7082a266412585e118ce032c31c850f0a022f12125c177056e2cdc2f0863883ff0e8c35e89470d6a186469f40df87460c6c6c983050fca078c338857f14e62532026c037009a17fc035834d000a0d4c3cb88251052110c3f780df162e20c40c6850711ee2cd455082a303fe0804076811f04a21bb424d89c70ece092a100c2a30a0e2a84002818d166a30bc100802f146602bc257876b0ed21d9c1f886d30dda2d5c295826284a3047c2f341ff806e0d4c00288f70546141c5508c2f031a2c5c41489c104fa2c542f340df806e0d4c026834d00d617fc22187ef023603740ff8171077a000427c88ef0b8209442f088350d7a09845b2882f0a4a275406f8b6084a32a8441488250f2e319c34a80e50cc619fc0e088cf095d07fe0358037009a0d4c41488250f2e17fc00280dd078e0a6c12887ef166a2c5c15188350d7a0984417849b0ce609f405b81ff16ae160c6eb85d50d26072445f8493191a194c539883283ff19cc36880cf0ea627a40768b61143e14d410081ff005e14941ff8c130d6627f4539427d806e0d4c00283c705462c5c414890b01d1098635e811b0a8a30e44a38b650c3a0eac4778a6103560002128c037069a110a026c04d006e0d341d18d0704c209443998a5d12ae09f41d18037069a0ec213ec3af089218bc3658d331152240c35a4261806e252c01b834d07460ee2128c037069a1aa2125c3ef015d013601b834d009a2554125404d8aa200dc06e83a306b20132125c3a312ae297413e8082844f15144e941cb98f617d20a1c143012604fa0e2cca1068901ae01b834d06b60d641a987e9103e20dc1d186f3038900de02e803700d604f618a88b880d7017401b8861111a1eb40358477116d01ae01b805d13d61fac0e58807027a01ac41080b303b60dcc1a4406b80ba00dc0e5880700d6218444687ad14e222cc31389eb0fd62624456813d137620840bb81db06e631145f2833f044e229453d8873146a312c2a041cb80ba00dc430888d0f5a00141e183c116a205dc151827a827b017401b8861111a1eb400289bb02ee072a035c05d117200de01b831500d634d409e8d41115504f601b831500d60c4409e8d350936327c27781bc827b154401b831500d622d469a830f0622201465688a31ad604f403b8cad0952364c31184470ba205240dec8cb106d05264b4834506d2045a035c037062a0c4403588ab0a0e1fdc3f4834112de207a073c92b106d038e26e8c0c80d70c3c1888315100a32b435e881300ee01ac07188b103e628da071c49b061e19e4071855510e1038e03b826080d7201440982df0d7a32b403588a30a8a32544e98b6508fa032418087e9162205fc05d821b004e039a035c6bd070100de01b814901c606f4339898900ba29144dd81770ace2f9419f822701be01ac5b0422789362cac4dc8b2113961cdc39c877707fe14f41da41bd806e26240a48005037a216443e87a5137629c40bb8189114e09ec30c83c105462c3c3ff41bd806e038c0a486bd0ce6262424d805d01ba26ec0b881770ace36945f2833f037a2d841da80df07ca2cac4dc8a711562272a0decbe50a4a14f44ad877b09f2092a071c1490f4621e442b80e308ee2282071c14910ae00dc43c87a314e2227c4c4889d0c4e1af4409861914f61264128886918a20e8c2ea88cb105d015e1ff8a1e806f298c01b8005116a015c071813d87462ee441b40e39b261e7c4024057806e0524451849b193e1fa445a88b1177220dc1d18369094636fc1dd403794c61af40a480dd1026126402b86190d661ad42a183a3106e1a0409e80bb0fd2038c2d881bd080a21c401b85af005e27c209ec0570292228c07185b1137221c2071c6bd00ae186435a83a3106e1a04409849900ee021442f88890f56001432686551192175404f8853012a201434d881f09f21404289850f0fd231044cf813d0e02041c1134057902601e435e80e301761fa447880e301761fa40a48d431026126445186bd000a0374292854300ae1ac41d188370d0206f401b83bf01be258a0dec1ab00f21af41a08805103e11a42f684f90d35015e40980bb0fd206ac05980770aa2189c02e81bd0c2a339c21e80570a36) (q (ReplayFast.packedGroup 6 0x65c4198361071a034418c898b03ee0c1c6e48c7883ef065c419807b071a0d8418c8daa83970f841ed8397122d065e0e58681032e114434b41cb88ee13ba0cbc3550589034603d8319049e034417b81e11036077c4008dab10660d540cb40d1839601ec127814701a222540fb829509de089c4198361068913be03d831909dd089e340851306ae28644c188b3115e1afc35a41cb80f60c641278147044e07bc29f82f91262031c008853501c70c1c7118a65122e0f5c0da898b068a294408b8039047a10fc07181cb04e114fe03d8319140228143f283610a6b11dc419424f849e01ec1c68833112a0c645a684ef8fca24c4500424f916201ec1cc88b3071a20cc340888b010a26ac1bb82270f8e2254440885b0f4e073c17d81df10020c5c3528b4d0ee22c043f281a9000213e434c8a5715420e3c1aa85e1095213bc40d824f114d11de5a68894844f22c403d8477135622cc18c89b506ee035c11384d3080e1334292875a844f01ec18c89b5111606bc0a9c0d718e901ee424807b114e14d444a80050f8e054c06b822682a7212444a80050f8e01ec453889f0936054c29f84d510da0fbc25785130fca306440d854186b2145e2f68b2682a721244588895000a1f1c18e880102a61f9406185168a7f225442480050f8e0c7429a807b114e35a4020853f1b0621b465d87e48a7f00143e38041081237a424a87e50852144c1ad8db88a6b22cc4248895007f001401f45178a2e07840cb83591035145e458851705f901ee03d8894854f0a9c6d0407b80f60d34283853512de206a29ac36706e620cc5a687e48a2f0d340a981830fca0dcc40d419783c2065a03dc849000a1f1c18e850700f61f9406182fd039e128c228c5ed058901ee00287c7063a22c40a9807b10010b160f0881a849f0dc40d6824f057f23840a2424f86e206b41278397071a222c02a8450849f0c6428d851908920dc40d68a5b0ade0b1412788e119a5093e1b8856f06060b3c0fb41e586d60bc40a0404d8bd2302434b869d0c7219fc2ac804c839b0f04102820d029a0a0443d415386b6054c0cbc81b030717b40eb898e82a7054c0bf818302e61f1c44a835b0626220442d87a7169a09ec41982a307820a041028367039e2e7a0a9c35b183e0cfc12083131102216c3d388950a261a742f587650dd633fc1e483c304f2013c4808153025902f605e88430a0e065c41186810d29065e4218507017a046c41f883b065a1a545fa86630cfa19fc2578ad70d3a0fc46f3835e817b02f42f6880a817b210c2838799107e20ec0cb80bd0f6e356c3478aa1095102f6283811b01ba02f20cbc5e10bb617ac425883d0baa15440e680c306e600f40f087dd032e2bfa0e6c24f0d3e090442181f902361e6441f883b0f6e07042838aa112fe16242c784cb039a0794160820d057e122c564876715d61bb40728b3c857f15840bc851683cb1cb439886ed0eaa05e459d41cd8a0e132c550806f03ca09d413b82090a2e122c3b587690da61cd40e682eb06be0afa28bc55b0ac2039457589d50a7d07962658aa1040a08340f288cd0da62bac3b580e51675093e42185070aa207e43cc883f1076213c337867b00121edc0e08aa10ee20e3c2f084a912fe163c26584ef16021a9413c824e89df141c6868aab02f230b2265c18b00521584048820c89531dc41f7897e89472fd42c9447d808e16d410f447b89ea279223bc399067511a628683b088b30f841ec81af072111360d783e0887b0db457a44159812307c23c8901151a38821f2c7f11aae212215cc2b904150efe2898694877b078c0688b710b390eee1fc8c5e87730da43ea43b18bd20d7434e438f8cfa20421c3c6ef0ed50e0606387de86930df41a983418cf6080c337875b0d4a0f040df862b0bbd0c461c78cde861b1a7428589ca85e30dac49c82351a4505761b987dd00b601fc0ae814485770c14509888684ff0e0c19b827f0d490abe156863684bf0d2c12f8346815302a433642a7831a0c541ad850d14322d6c13c8b3f19de2ffc2b08b2d02b602444c2427d8cf60d6c67f8c1f1b3a1a5a09ec80b027a208a131c1d70fe109862d685af0c3216fa0e8c37303a109462ff880b06aa208a095c7ef0d0204aa125c6990d3a1a043224201886210a42d8840883ff057c06d41c183821fc418b87b683830c5418987b082cf06c46bb8008829319cc4f7414786320c1206fc4751a1e183a019c69f000a0ebc06e88750f42215440a83590066037c44986cb031a0c6c0a48cad186a224426c83c9055e0a7c46d83771b260c1c44a84090192051c3408b1f0d2e1a644f485ef08f5051e4c28bf3028e13046be8082829300dc0c6800506b2059c18d8cad1ad601dc1d189411b260c14064889503be078c338823b10ce17b4076857f155e103c2c840df800a00dc40a835910aa1e8443a869f075e154435e8897192e17a447984cb057624dc0bb8c350d2e1a7433f86810a2e261422c86888067001406f881506b2037418d8149112600cc44b85e9126e1a5c1bb8681060e1ad464d882c8293001440a835910aa1e8443a80dd11b62d6c1bb8279055e0c1c63c8149105a1a0458f838682931b9c4b440df800a20541ac831b195a35ac03b816707461adc35a83050a92174c0a44033863632b4002881506b20ebc06e803301be059e416813d8d0224b206fc94118f2) (ReplayFast.packedGroup 6 0xfc4097899702fa1a242ed8ad9009d04be50c88ad0d7e07141b6812f02e223424bdc30f0c8e1ffc455831706261f1421ec847018a10f40e2497585a23872079cd7703de03cc48f49638d020d5c34c48d983e607bc167830107ae351c00881ff04ce038c60044b587de12d43338c268c8f25d43f1864710620d5c34088d9130622a246cc1c503b62362409ca2d1b3e204a46cc963108e0c944bd807911b2258c42386bf0c8e0714167836d023a25f60498c4c92f723644b188470d7e071443f88d7859e0db446b48d9915a191c41889750fc607dc449464792c6211c0e2836312ea1f8c16781db175e0c9405988930622144c46c80770c8e0f841eb83930d8a31ec4db886a8c8f258c42381c5059e0d8c19281db0622236403b89750fc6224c28980990126249c13882670baa08e452b88ad0d1e0e4c1ec81170c8e10fc2fa4977838a0dc429a82f10be617c469e4975838a258c42380c7175d050e0a18763027d258e4ba88a912c61f140e28c191ba6224c3f185131b2d25d64b187c5038a30646e9850511261f8c62e886a851b16dc63e426b933a09aa0e2c1c50f8a0a344238963800a224a40cca1911590a3614680b3112620642f689628ec317b43b0496397b21d861ae8513114d0a3640c85ed051a1d846ab87fe8ec30a3418c88190bda224c3b082dd103625b443581cf0f8f16dc643428d8ec20a342d981f303be3122146c7610f8e22b418c88190bda1ffc0c18a57069a0d541ae84f910621f8c2ef8cc912ae0a3449dcd050105235635f86a08ec31d84449438788960fcc1c384888ec31d840ef87ff115622a440c85e90ec207143e2876f039e21f442c8317055a355c49d86950c66140458084170bc62df23b7c1cf13291d863b088a9103217a40e287c5112602ec2898c668ec31f8c5ec8893038a1f140028ba9108d11e634b86610b221a7423c876f0a262ef231fc1af1af118d651283d9035e21fa22cc36108b1183e645816f10561d82171c11b0ffe21f417e81cf0c1d071640c85ed038a211c171881906b21a5a171c1c5063a1964340800910620e8c4a089a30676035417189690c6a1adc35d86cb0c7e190c30e86190106258c46a87fe92df0104111496383f22ad2171cb750ba6111c6a941c5863a258c06a81c505c61a0433d8831115a0e341b089a312bb2dbc2ef42e3903207143f1835d1296224a0e2c96301ae03541d7831d103225741b782e303be1ffc0e2883112d70d540c141c5871a086429f83db0a9620ac0e286c492c70c7440c896306aa24f441849639032258c2bf896b12de2b5c3ff496f863a33cc445830692d720642f680c30fc6224c4b3c5130d39258e40c888103061ffa4adc323015e2004023840492ab186435a49538ee6230c12a811103c9252e2898d0a928f075c54f492d925a06760ce882a927f0c64423493b83ae17942cb83f1055a18e40eb87a510b219bc4e18205041a2b145ab8c3b0cc22ce42448b0d0ed61b8c3698b7f00611bd61e386f5078124de10281e31b6e1b52499c5b30b5505ce1bd8173078524c61c88346925b242c1ec83951aed247644583de922b0c84542490b86420f6c1f082e11115240e19583d10616245a458c60107f62fe445848f3864607cc23e48f19aca35c2477c3fb0cf2287a475c3db050e057c04f808291b70824122820a91b30e44041894307ad233e3448aa1119923262f0889684b30dac22e846500b6044409a88c3044209c4462823504b2020a010c02112d523062988b0d0ab922fe1568632916716dc24b893a91630fec3008cd701922bcc54b48af8c3a0e6c35c48a793ee1a6a2ccc66f040515562cc855487cb16646f140e38b32038a148c59905210ef62cc83bc84c316641f2407b84c201ea23ec47d00f5227e2cc8dc6913b27cc03d40af815e01ea44ac97d00f522065e3807a90f7364c03d486d8b3236aa0bac59902e9216e6c4807a909325ec03d48339ace01ea414c5991a8520964ec807a903716645cb4813947201ea408cc3700f520066b6807a8fef166457247e5948e01ea30fc61f00f51f6e621807a8f8f33ec03d47a79a9601ea309c61300f51e6e4a9807a8f0f315c03d477b92ee01ea3b0c93f00f51d764ba807a8eab282c03d4731989601ea396cc4700f51c36499807a82df05bc03d4701923a01ea379ca4b00f51b9e570807a8da31d8403d41f583ea01ea0f8c1f100f516962d2807a8807100c03d461b8c3601ea310c62100f507ce0f9807a8b6716cc03d45b58b6a01ea2dec5990b7916c62d8807a8b5716ac03d45a98b5201ea2d6c5ad00f5186630c807a8813166420446258b3218922ddc5990b7516e62cc85b8880f166420346a9918201ea347c36112291a2628087028c8b1cfc1af4641840a022410446378d6e190435d462f8d7e1ada311c7870c21183e0e683c88bff00e44b442c58d020b122f7c9f90605177e1c683448b7f141c2d7c5e118cd03d66bb80f5123d15be2698a2a826304c4178456787c20f6c16a839081a30d942ac81a912720e44068455987b60f8417083908aab125c03c85b70caa31fc51645498d7e261c6b4453f86ca0e34432453592720bc411a813304d913be33f84fd0d2911de2f48a9888db003405244518bda0bde0eb84a2858b0d54236424f93b603ba113c75d0d4907de28983571431065e2898c8481a30b341ec407b80f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109a27bc7510fc613dc23ac47511091d463ff8863111221d432c866f111a1d4428386950ee61afc2f088848ee71d444448671086e01a40398071086610d433983b3080619bc44687db0af11d464448671086e01a40398071086610d433983b3080619bc4468875099e1dcc19a84c70ea120662688b8289ef12ec27b888c8fff0afc43a47e385c621d223ac47508de178431841c58afe07123b9c437086a10cc039807100d219bc339877311191f1618b89ae8f7b126443f47a58ae602842b647878a8a2d923c0c4930cad1dce2a283b28ea320fc00287bc8e6723440d081b51056222c1ec46d18a8a131a365c0831056186c32a46c989aa06cc2b546758cea2e5223cc5e108f107f633a81fc8d8b19d4458427f8d0e09fa09ec25102791b0e1d1894c8d830c7452140f3865603ca35ec39311a9191e190892c82e70d440b940bf80ee02fa31fc1611821185e195863e83970c7c0e545ad8d7e22ba0b3c07902cd10862cc84208afb166447e45518aa21b122bdc5510d91135e2a884d689bb154426e44d98aa213620dbc551036d06ee2a881ba8a3b154428e45798aa21b2a0dcc551037115362a8854c8a9715442a5451f8aa2147a004c57b001115d62ba80088aef15e400445738aee00222b6c573001115ae2be8008836306c400441b5836a00220cdc19b0011067e0cf80088343068400445198a3200220d9c1b3001113462688008899f133c00444d589aa002224cc4990011125624a80088927124c00445698ad200222b2c5650011158e2b580088a8f151c00445438a8600222a2c5450011123e24780088a37146c00444bb8d7a00220d3c1a7001106ae0d580088957158c004443d8d8600221dec56d00110cd63608008835b06b4004430d880616b2171c50717950afe238846f05330fbc20941c588e211d42cd40f7992e225a060c33f061901be1bb8b348013224c07b8847000a1f140378831038a002427c85131b761f8a004c2990fc6002445485e1112603dc42380050f8a071406086950cc2164c2c881cf07d60fbc435805b1b690a6600488a901ee211c12bc5e1046f0d6c34e40f7912603dc3f1851300de20c40e28363001222a40f085af016602ec17e83270f8903de0378831038a08dc07b829d0e6503de0378831038a016c11b8299046a08e4129825701ee0864520429986c61dcc133425386c6066449c88c31a1108de0f081c482eb094c3b940f7838a016c1b1814503ca002c0888113010629b4224406f801222a444981c500de22b41c4884701ee1f14097c36d0da103de06e8893001222a403788ad0712211c19686470ffe071445586c503ee1f8c2f08a5709f20c644a4800080df22ac0378681001222a444986470ffe2f3c338887d10b21e942f0857f1306206c5ab869505da16445d885010cda2cbc19a85fb0b9501be0e2806f108e0db400488a90d020e640a381f50bc2260c1ab87e317b21a5449c84f9057d01be3238009112634cc1a9806f169a1f8a037c0050f8a0c744bd8647038a0dcc06182e28013224c0e2806f0fc604bc06e800901ee211c25d88ad018605d44188353063a20cc0d188e303a213e44534175825e01bc3f180f7108e037425d88ad018607141208bcd02ea0e944418d3103c200d457f40f781ee04ba004c8ab025e01bc3f1800901ef0ebc21e400981860714423800910621a041a986970d32175427c815c801319c407b800882970f041e182a3029505d60e2894f1a0e297408883f5089103de0e280c106d6191c1d187510e6605d452d886d1a0e068c16c805501ee112422e80a4825f22ac11b8831025e01bc44987c5000a211c3f186270c8e1ffc43e88590f4a0a640b8893904e60ef445684ab12f603a406481f50632246a255c66f0d021dc405b8b05184a25fc3c084ad0956286452b838f0b121834336832f0d4912a64d780b709510ef600288470d7e1e1a14cc893038a090403787c5000a211c4ac82d7119e22b435f8ba4846f224c3e28005103104be4558647025e22b444987c5000a2064423806f0fc6233c49c83950ce2071416b857f127e17c411b8617077a0a6249fc1c504820c643f18939072a256402d81c51a6e267418248cf91261f140028819038a0904037884712b20b5c3f186470ffe000427c8a1b14ae175418c83d7072a0e5c0354819838a0904037884712b20b5c3f1897717b22064467813b028a044c28e48cf80b6071240cc1c50be62daa097c8930f8a0714120806f000a211c4ac82d70fc61afc5138005127d01be0e2812f069a0d5c1ad8831108e0b5c03788ad07261afc6a6406f825e0d6c42388ab1126144c33d866f00de1a5440c843d864e10f240cc6470ffe144c43e88590f4a1f1405d8a3f096e115437bc4b10cce1a2425b838f07de233c39b822783ce1d4c5ce406f915619bc33d88930a26189c42c8771071e20643e280bb147e1a2435186f702b601bc1134819838a04bc1ad8847069a1b461938d9a825f224c2898819112604bc3e28513114e102c4bd86470ffe071443e88590f4a29fc5118b4d0d3a2f9434c80b91062115433e83670e6e23342c786e1130a211c67f80310412078c0f386d0930b0b5c19386358d7e18d2453cd4f10d504be4c281cf0a2602ec0e28005108e0db416b812f009609c42ea88a6930b144c4bd80bb000a211c32387ff038a090443e8859137a) (ReplayFast.packedGroup 6 0xc4c431415d818e05720b9c0ad105a0dcc3ef883f112e085c0b98cef092505ce10b8859107e225c1b987df015a20b41a986810f0217543d088550ffe1fec0b98b1d19fe206c34c847508ae0cfc27b47ff85a6269210bc859107e225c1b987df113219c43c085d5015a20b43ff886b0ff6076c18d82d3108e195c32989cd0bf215fc1bb859d042e078c6f6486b86a61a0434c845710c7206c0b987a110aa218a3ffc781015a20b41a9868110b21a6422b84f906e61f7c40d817319de20fc44b87a110aa1ffc3fd8863963a33fc19f86d88fff1264056882d06361ffc06e8adb139a226c1bb8cad1ad60c1c04184db19da05b42b94859907e225c1b987df113202b441683530d021e042ea830f06260c543fd81db108e281c3ffc7c1093235a43ff484785a61f043388653038e17e42bf889b1ad201045b1821a907f17843c0481b86ae307a3c6c1a1036a230c43f83d88f0302b441686810f1a1e023ffc1c711350a3e138826901260a3a3c6c0ad105a1e3405688cb10591f7606189ac851f0584147478d86ae0afc3ef45f583e6264221fc43f088e17d23c0c84306a61a5a2ccc82d06ae232a2b3c2d303b60db446888d711160e544be42bf86e60c6415f427d880628ba056c0ad108603061c683670632159c1ec863f118502b6056889b0182232452b81bf09f20d6c12fc07f0fbd0306056889b06ce1e8442a867b038e03043fd81270fbe01fc06384f90d2a17543ee805b12863462093c203062a09f423040c184060c541b381db05a616643ef835b02fe0304230827106ee012c12f81071bf202cc09345998cf60d9c03f84f90d2a17546aa446186b62722060c5d506b606fa056c0ad07461ada056c4610a4a03043c080ad1086226c2cc875a8f0303041b3898a8d2306840da8082826f031c09d40c188c2030409b838d108504de292889b018219ec2cc811786ee1a9a060c16909ea153408b852506ce04dc04186911086226c1b38df9113219bc3d088550ff61d6c13e87df018201fa348c8c3036a0f7209bc36719bd045e09b807f022d118650686b108c117662f084a288c307841b3834709ea0d1411c8b6902d208d40418059022e01fc06385d908c2294a2ecc36700fe11940f08270888717b44b6428f851e020a1b5c5b70f01050e2a286b680ff0dac0638143154a078403f805b0222110c2ec827104ce118c11a8d870f1917661448cdf1301110e1b58b690eda2974144826687eb0fd42ec87dc878f225c10188550ffe0e7c1d0808308861fec18982b7180632941a0881506b60f1c3ef8171018e07440e388f70181110e44b881b18062054348834d06b6110c3ef481b9062080a3ffc7ff10361fea418c315038d206e33d8ab310f51ffe1018313056e300c40a83c1078e0d341ad817114b61f7c0638d0716d2071c030818d0182051213ec31306b60cfc13e41438226050a060c51b0a3203023f1c61b0ca1054e3398153114a06c43c5c31d01ae21020a9c673114a13440a946ff83622102377c0d7064206cc0818043111626d20a9c31d02a51b761b781ad11a11b2e21e81b503421b2a20ac3f30dde11ba137c4bb0536214c1e085470dfd01361ac83c9029a17a4319804d050a1052060c36916d213e43b68cdb0272078413780c10baa295c44d45a3902a168c3e040c186e61db43c54087810e1b72007c00f01810176007805c8297003c0a544a9801e12a237bc00f0ded11e60078478839b003c0e6404d801e01323edc00f15911056007841484fb003c13e4773801e25fa3b2c00f119909ee007827a8de3003c3784677801e19da387c00f0e1d1d5600788c68bcf003c2f34751801e287239bc00f18d91bb60078a48857b003c15e410d801e0432067c00f019d1b760078b0a8db3003c48046d7801e2cba2f1c00f0bc51b3e0078bb68877003c21d4647801e1b3a2dfc00f0db11526007873689ef003c3b24475801e1b72239c00f13d101d6007807488e3003c376446f801e272a22ac00f0dad10de559881c886b2c8424d8b2b149d10ce0f18146885f01f454a43b58c8e242a1d9c9d5122614241f584d505c7125421442bf929207fe1ed83e1072e230a046c02901d603bc064808d13e20c220e2c7b3000a202a0abc399038a055c24d83251c0627ea0e2c507069a0db41b081ff057e1a6434081c510110afe495883483ff055c25c83250d7e0b741ef8b770a9207fa0e2c507064a17a434e8c67069a380a0abc00f02ae051c0f18325195a19c42838bc9038a22842bf838f136a35ac2cf87c903be332c2dc840b07fa1d4c14c868918ce12dc22a8736853302cc05d8a010fcd071628383250b7e178464480b302c71a740e78acc82af0c9435f82dd18ca235c1a6836100e7141c125407192e6222c0f7814680d312540da8008801f003c44486710389003e23a887508e211bc039800f10ea0b8c249400f801e01a43ff815710c501a603884f7111221d432d866f00d22234431861907de28442c840738532218a007c7e3001e01c62d887ff10c5003e444887508e611c403883f7001e058c267807282c7222443a847308e210bc2018073876a21e2038c4f710ea1184231864d0cae186430d888d0cf633c415f8863099e15ac0b1856c80d316c44448437086a10cc039807100d219bc339888d0766100c3aa41578fc6124c2d8887508e6055c213c403099e)) (q (ReplayFast.packedGroup 6 0x2f605e87d484b70b741eb425984b20d841dc425996aa208a12ac2c91aed094e1c78a57011e17842f58d0c847f24243db83250f61023e047855c8443170c306408f811e156a10cc20b11b60b020f2c43d03660f7a0aec31f05ba057421e83d882bb10f40ae41db8f9e0db41928baf03b60314167800b0022351c10d826703de23642e7893d047d03ae1968000810f03a404380ea82eb0c7c0f98cc8826f0e3c5ab86950cc216441f8876482630b54029827080c30d8c03082390bbd01861b1813712a605d4098806119c6044c02d81e480c301840a08111002e08840058271046a117c052808282eb04dc67282f1026607841294137826e119410c8ce2826f0964178836302ea0a741c88d170686095409b4175871a09641b1834304b605d212cc11304b2338a0bac36302ea14d41eb82f302750ae601482b88acf201c22cc4590f9a159c30fc0051135159e42785a1109e159c18d838d104a0d8422c898b060a07bc49e8c7903be038c00882fc8acf213c3f5883918d228243408bb9116e10f42b388211296226a304c5e118c516b621e8adc8b430c940ef87be81bf0fec2bf83ef05d2287c661859b138a1aac20981590506171c31480de898311fc3148bf088b31304439804711360ca42d68459012e1fac28985a0812f030c04b45a1818a13042d088728a2f16dc249843088b3130443985ad1136011c22c83290a2e1fac28480c518a604140b181670bda06ec5d788208bef15bc06b85f68b5b1304439889b09aa134c45285170fd614244ea80b30b5917fe07e85f782ce21022d6c89b0a2e1fac28485a18652058c2f685e11042141445b416382c6128a28bc89b0652030c28b8a6f0d02265441c81cf0df111f60ef847c8aab07cc65e88008a2f30642f688208a23134c4f0450387de164468e8b8d0cce160c05c84af0db6140c28884f68983226c1f784c1109e29e451185130fd6306428b88208983226c1f784c10aaa20842f68d1d0c96165a2aac89b18322ebc3f580b30a2612da260c34d06c20dbc1b6883910421a044a587ea891f16cc0f9872c88b322e419486710ce607cc4c888a4882315246ca43c78c022eb454b8b330b410d3e1fd859a843b124c214404d809a2fb20b7c1ab0105034618c836111a2323c31f882a813f12644454097834e0412035c06b102a025c44c809f01a2210c10e83591932226c0b787c100660d3a0b7c09f01a2210c0358815012e326444d83590bda0ce43fd85b306521a5c4c78681039e25540b7882d074a23a44b7808286730d640c140d180d6205419c889b125e01ac40a80970632034219cc09f012e01ac40a82df105a0d5419c82dd069f060c3fd43398c3220540c187fb0b661bcc690861f0bed0b7e1b086bc81a30d741aa87df01a220b210ec30f06260c543fd87c1038e226c10bc9351102035c4ad41fd8fb6158204fc339012e1fec04f81fd042e210c1928a8512c231946568ced0fbe0d341b08083105a28240da4217813e1fec10e87c1042e22620ffc31b057507f604f87fb043a1f0444c809700d60b740ff8842813f1fec04f8867012e07f416f855483fb226c035881503fa0c6c04b806b102a0b74445834f07b1087604f8867012e087424b83390ff60f1c6b4889a878f0ca404b80dd00d620540e3884305ba11644168355125d087610e889b01ba071c421809700d620541da834f869a24ba10ec21d063a24d210ec09f10ce025c19c87fb0b6e0ca402388e9043a088c04181cf10250ce60358dbf102908762db895e82ab0d54465409f80d6205404f830f06320c6c18e821d1085027e04f889100d620540aa884306b217b464c86970d3a226c340882d074628344d181430ba614341a283690fbd0cde29288f90a89055604f8891012e055444d806b102a19ec2f68dbf0d2e1fec1a6835d12e21f7a0aacb7701b220ac6328a85069a0d841b7882d0fbe1a045038545036a16b44b9409f913215fc04f889b02aa210c1cc822b028d055604f8899012e189c0358815078e0552115c1e30291055644d83fb081615fc33887a11986078c4d18309060a20b40648377110e166c1a784c1097e0214141866b0cc60ce419b81550456037a1e3c30f06360c7410ec7fb0c121f0204fc06b102a027c0fecc991085027e04b806b102a0c6404f86dd0fbe03de1ae892e813f14b40fe4097812e20b4035821d01ee0e3418c8c8f07b618fc04f891705ca0a1c18240f7812e20b444b806b102a179442180f70c6617e45068c991135087604b882d00d620541a6836906c2210c0c187fb043a0ddc1d183c71135087644b887b1946226c50686b7052217fa10bc06b03ff0c54019415d911606d40e540ad8bca075c156820d0b2e18e461d8411070d025e44b806b058a2052035c781015a20b4035836d057e0c643ef81ff11920b5c1ec888b19de06d2035c843043a0dcc0ae88990f021754056882d119205cc10b861902de2554429889d01160ea404b8a3d093202840358349888e147454e421d8fbe1e04464815d015a20b434088990f0217540b982170c321acc6c785430a8e022c24c848f16d2221c3f242178ff60c4c42a8349113505ce0ed831b03e616cc169821c82bb1e042ea815d0ff605cc48388c882bb02b441683530d021e042ea88c90d3213e410b815d0fbd033e06785e6842f1e04056882d06a62264340869908ae) (ReplayFast.packedGroup 6 0xb60e788b9062621843d6831d07de26f4059814f168609ac45280c90ce6126c4e18b611b0a12bc2ca84e1004e00b422b85830b021d9408280b902ce1fac041809704e630520a7c8b907de073c18989bd01661d2c430831d04ba13444e188a5093612bc2ca84570b020aec0648b6109c215243bb853d029e056c34983c285770c240f181f50412020c01381b101f909ae18e89e282c30c7449a8161040622e20b0c0dd038e0c7449a889b063a0354183831d126a0e8441c8db101aa1b5418e893502a60e8441c8161100e0c4c43087ad01aa078c0628c7501fa1354013800d10e60bf41a683ef0d021a5c3b887730412162c17642158a9230ca04ec8b3003631ea039c32300e60c2c269809d080e17d204ec07301ae0c8c10a8d7101390856039832303de264204ec07301ae133415d826b01e6027403586af0af502761b8807301ae0c8c10a809d007e1fac4a087d31b5e0aea1b8c2bb0a120854039803f01ae133419b84588617370c03942c38362040a15dc07309a2035c19186ff18e909ae4d48072842b0854039421f84d60fda10ac09d064603cc0628b43108613442698d5b107902761a68dc880e703cc422807306b201cc1a681f90d8101ce03980f3108a0c8c04e82150076006c6f688a108be0c8c10a803b00e6006c6f688a1043e0c2c0398323042a006401d801b043e086c20f8ab90209085603980150032006c1b8809d048203cc1918d6905860aec10a889107ee116c1dc82fd0f12068c1ba43b980e60fac5cf836918b61f82185c6270b710b0e1b88d6900ee01cc00d81f30afe02741f583231bfa22842f2859084d71104231805904d5027640b807306e20c8c01d801b013a086c48c8975110e0c2a04ec8170076027416188a080730e8c1a2834700720a92161c1f300e6088e1f5857f184d0276039801507d60dc419182d311461aa410d857f0ce2078c2ce85910bf21754138809d0fc20d9c4488b4d105d027616983230436088c1618d31077235c405283010c921ad2039c073102e0dc41e58d6880e7027403988a10b6e21a42d988910bda2712039c8a3013a1d341b880f3108a189c1ea88171926179423486710b72011c6b48073010a078c205857f10ae1e8c540859f0b2218e42fd860307fa130422587530eb213542a484750e6e224427d8b3c80e70c8c1b88627013a11a42dc804707aa1d346b489a303be086c051842909aa01cc448446981e60f5440b884503e6117e3d385f913e90f561ea81f306e20c8c48c8d6887ab189c04e85b90bc2031419183711ad237e41b38891105e1a0453781b105910f2e02081dd00a6031400e409d86e20c8c04e8d69124a0aee15d83711ad2205c020807710d20c8c1e588a111d2234a1e5c5e5138a224215dc3711ad201040ef870c813b0dc46b482bb114203cc4228323013a07cc23e409d810a011c20588570f4610242bf842d085620a426a847f01460274448822303c6073c2ce859f0c060ff43a987590bc611d439b852b0abd0aee1b883231ad20aec5fe88b287730c8c478437181e6211445280dd038d0b9e26886d085870b0c5ae42a585221aea12ac0f304aa077c152887300760c8c2dc821f044607bc173893512e90b9e2bf886f101e0b9c2f280950b22031457d42a581e620f412a886f0712219a12ac1df04aa15fc06280f3107a19c419180dd05fa0d346f68867038e078c22c8d69054a032406b830110d22d843a3859c854b0c8c6b080fd12821f640d88a09104d0956079883d01ba01046b481c710e5084e47f87ea81eb0e5c18540f383be03d419180f304aa0f520e5c6610b3903d60e580f301ea0c8c0208213123909560e581ef01ea09520e5c0f501e6072c19183b9122e0f2c185425581aa0c044c3808281e7095407940ff87f619c415240f586e207bc07a80c51aee0c8c30b8d6501fd0dc6191890308bd096e21e88b481eb0c8c1b8804701ea240c10d40f584b60dc426a804701ea0c8c0f784db01aa03c463d8083199622d420f801d00a2014c3f48469103d136e19183d5818a03f21b8c32306e2222c1e8804104360c040628cf286e30dc419189b509ad0dc612d84db0646134419a843d10e21fdc45188b9116222d212dc0f509b60c8c1b8825b087a13541ea83d7111601042dc822284b7096c1eac2db07a221da12dc3d506e203d419182dd04b6222c020821b04460c0432480fd002228a21eac37101ea0c8c1eb83990aa10dc626d8323069a0f541b884d5051a15441b78157112e1f7c2f083c78a1a1a721b8c323079a26d41ea834d09b619c429a84d7066a07942ef886f10e621a433d8699078e144c39281bf06e238122efc323136a0d3426d86710bbe06fc50c85130c5222842f48cb48c53136c338832307f61b1450f87e70192247c6b845df97ca229445b886105d20fec0408c090a92287c3bb89a68a6b0c8c1e689b507aa0d3426d80f50bbe035407c821b0446078c0f785350b72020c48a8649145201440298629198621cc497880e8c53366445245df86460f344da83d509b6135c0f285de8c1b13c42a545df936a2ddc18181e31136219c44b88910cf619d4559453583ca13542dc44db864607cc42481df08bf00ec10d43b98646086c07980411239067e0d8819f01050cae1d18d0685e715dc2b9849309b50bc6249856a8593135452f429d8926193212dc32b04b5))) (q (q (ReplayFast.packedGroup 6 0x37c3408b1d1066260c34b8085103a175423984bb093218641bd8dd10ca50a06407880b007e071418e8821126a207c03986730f2a0fbc06f80730972256c412881d07461784613825113190846294868501f6345404788c10dd9083e1a383450222152c6504201853627b20b6c085111503f606387d081eb07ec31940f186322024340881503f203c41a68bdf140e079441582e1059a03d455a870081e30ed435f843d0c86208447f886506ae1f42038c355194500de40281df040220140388281117203c43e580fd114600dc41b82a502da057465188b482db22641b7891081fb22e433d889901fa0d341b7848081fb22645028a3f188101c614088b9100a05b4100831f01fa03c4038820f113223fc1a682a5106e0e34667420f914610240f1820f0422330c43884d91abd01c614088b9006e20dc40282011622226415288fe806f2014100831f00e205b40f7803701fa03c41c6836113da0f5c588809301c50a06402816d03de080418f803701e21f2c1cc821f05022c4444c828d0d5a0b4441b836113da1b0c34742d19b5e0a961a6835718822812146c3991132235c4b0881f0fd202ec3b0428184020e64317820101fa20141cc8037063e05b40f7821f054a2c44140834d140a34946208357106d0a0644c85071a6a1a7210fc335043d088e21e821f8d220f7a05fc88b07a6125c05f421d87ae0f642a8869082db2c441008b7b1172201418f8037043619ec44c800b175e0bf4500881f069a252c3f4403781e21f2c01b880501fa087445c8917063e0b3c40f82dd16ee22d41cb816d02ca0a944b482c5106d087616e88b5053632a2100c0f103bb00dc3e540fd81e21f2c07e8037806e213207ec805037a03f443841bd83e616d40a38167863e0e5c4458917141d03f607887cb1132201407e8167103e0c7c0de80b301761fa46f78a00837b0fbc2f28c6282cf07cc0b3888b028d059e18f81f31231054e18f81f317b903f640288b50b6607cc18d8e0081e3201407888b502a607cc2d980fc82a7201407888b502a621c4079884d040622e41918935162208ea0a9c80500e6054c0f18cc282a7201419180f3109a080c45c80f1116a35a40208b111bd903f6079884d040622e419188df1ad103e624b8d8081e32c4440280f3109a080c45c8d69100a03c440f80f90bca07cc079884d040622e419180c505fa268c1a681bc81f3201403984b901e2054c07e84d701f200ec1918e0a81fb06c440280f102a621c401d8323018a03f4064889911de01ca0a9c03b01e6213410188b900e612e419188f30812054c26a8d6903620b8c00c810482a703cc4268203117235a4479881f0bca15fc5f780c501f200ec31380f3109a080c45c832301fa0074028809504360c0417e83750af20bd207cc57f0076024c062801d07d6309a078c80506460774078810101f222d2080c2d3051903e60ee80f111e603cc4268203117235a411183ca81e30774079884d040622e41918d6912320b446cd83cb06ce087a016c02d113501be18e84d1168500b640388b90626058418e802d00de054c080837701f222945a180c301e103e6189849b01f20f0437a834d1a761faa080c313063a0ebc19d88a50ce6059c07c821d10e604040648a1f07f227741f58313040a082c0eb8027104210a4641847f19661faa080c31d0bde04020a9c161100e00b403788b9063a054c10e8873050222940b383eb0206080418388b902a60c740648a1f07f20c140fa803d085a0b0e21484930b7508060a98281063a0ddc1cf8839007a025c3f58351058622dc249820085870c4c3cf41038106358c0d882e302060fe470f429786020a4c0418d6305850a0618e833b132217dc1498d62843b0c741f78167114a2d0c05980c3096e144c3f54167863a126c10e891280df22e418e806f07de059c26888a5093627fc10ec4af01660bf41a6851303061fac29d882082cf22e4037840b06260c7426b825d0676075c1bb8821190603c66d087ea80df0c4c18e887309aa134c45280f900de075c4108c830fd60d6c4eb406f863a21cc26a84d3114a0c4c07c87ad01ba081410681e300de059c0a7828107820c241a680f105f9059e1898936829f14bc23886df006103e618987ad05520a8c15a882119061fac6778da117e623ea037c31d182e25941a6837705fa03c4181402d9172201c18988610f5a058418e80dd039e00b4439806f09aa134c45286731826053c2bf896d0baa03e40b380c916c236142978527043a19044ef8964843b00c437086df0a9211c42e18b8482cf0c7406285fe81f3009c6b18423084a03e4106820905360adc0f188b706060a5c328414f90e6134c45284d5063a03140a78d6301f207d4184414f8ce60c742ff81cf182619cc43080c916c2287c29383ff0ea615240f08417104101be0b08807005a21cc0e788b906260c740a781530616032406b88a5143e36141fc80271abe08742d888b71c1605c40b3808303ea01bc182421d924616ec1f5821c829f053c185c0c504d5040608081030186059c0dd414f900e22e41898161005a21cc0e788610f5a032406b8d85114a009c339849b16c2304c50f852f0a4e0fe46af814f124625b42dd83eb085211fc24b808304e6176c36c8549182e063c32089650e8a15840f3838b066612b43b2832f0161053e439886107fe16c43a985e3116d) (ReplayFast.packedGroup 6 0x6b43e880bb0a2612d2032c01300f60cd41cc814716ee0c241a6836110121a0405f87b300ca260c40e40bf80f60e645bb8013066a051c1848bdf102a02ec006880f0146073c556881480cb0e6417c4017862e2d12009c00d101e028c0e7825d1029003603d800d0f6603cc3f68013022e028c0e78815002e208428384a30bc2207435f82df01e2248200bc07b001a1ecc0098117060233da006c013060e028c04b80dd001a004c03d8147002e019455a4017903e032400688170ce6004c08b840b0146073c40a807b101a2d84296852706ea208450f830907fe1afc3a985e31039003600981170146073c40a8017001a14443d980bf08060c1418381f51c46141c2ec881d0b6203e205fc81f0ce2004c25c840b0146073c03d83af017e07e418b816703c62ad4102864104e615fc4b6859d0b3e18ac22283fc82cf051c03d40bf85de028a009c117014601ec40f8395072e02fc0c287b300260c5c177401380f60e541cb8117017e06143d984b9073220841c688090d0e207c337888b010a0ddc40a86a50d4e2c1c1b88525002605c40d487d1017614240748aa10192179c305879a802701ec1ca8397022e004c05f8185073220841c688090d0e222c1bb80a307c2059c1708436830b35dc13e40bf80f60e64410838d10120ddc05f4013822e01ec1cc8821071a20241bb8013017f2af440b401380f60f4c1cc8821071a2024343881f022e19bc4458397072a0ddc051827d043a059c559881d092e004c05f80450b6e284c2bf801519f210aa009c07b071a207c3d983d1079a0f4c44583950fda2ad40098001062e2ba40528b790192009c65c818482cf1ecc03d839910420e344048687103e19bc445808506ee073c40a880d0f2a059c3f68001062e13e435286a7160e2a842948b0108aa01d423986d30f0a178c1108b56843b01ec1ca839707a609f43d98399071a045c40f828702ce08743f6428780f60f4c14383d1073220841c688090d0e222c1bb8ab3103a125c05280138026028a143c00d014509f66b1856e843b100c06e800104fa153426241178146073c03d8333043a045c1e6843d103a0e2c27c85d8822f01ec10e888b0616133c034852500f60e64410838d10121a1c40f866f022d0876185807b043a208419a8142843b0c2c26783330f6601ec143843d0146207c40e867b1bee1a7c0e7807b028e0bbc0f18317040a299c14d81f504390a1e40a807b0cf60af403d83db07b21a4414381468617205c19987b301460dd400b830a8717207c03d837707320e541c688210d22202400086870fda059c0ae843686eb205403d8a3f17bd0dc640a807b071a20245a68bde8617205c199807b06e20e541cb869106ea207421e830a86eb01ec1cc8821103e19cc40a880d0f2a03f21b8c8170f6601ec0d0881d06ea0dc44104375902a01ec19a83db147e06b43e841a1887a0f6c0d083d886e3205c3d9881500f628fc3e881ad07ae0d4614d87d10cf6189c03d85e11952051c34a887b050e13e4217893a8667028c03d84d50366373400b80a28517126c26a80790086040c5d9810481fb19ec1bb888b0d4e1a9404285330a721bf2051c81500f60a2c1cc838d1042202434382bd0516028c03d839910420e34404888b03521f440fb88148147028c03d828b071a202440a82fd016603f449440a380f60a2c1cc8821071a202434380a3087a207417e898301fb0d5c07e40a380f60a2c1cb839910420e344048687103e19bc4458377102a0f8441580a3103a1a9c292857709f20bf405985ae861720ac1f0430991d60f62181c15f010506860d0882a8603205440f80c901ae22ea145c2f505fa03f417a82fd01662054145881709360c02145c07b05ea0bf405988150a260a2c410811b060a29944ae81f710110c0664e88148517205403d828b0d7e16bc40e42f99af60792111c15704450bd603d836110121a0440a82bd97be0aee2898cc6844732b4111416783e616d40b342a581220af210fc917043d0a360f18a8103e50a062bf860117ee16442068630838b166c2cf828303d501ee03d8814812f07e4177407b812e01ea0a7c4d5052d025e0e2831d1016053c1a6803f104224d404b83a91ac60e8c40483750d023574114c4e709a9025e0e2803d038a0cec40b849b103e19cc405814f069a00fc410831d060e032418281e30816203404b850714460fc45b084bf17ca0cfc34e852508de162435d87390bf216741ff40979016207c0e2833b102e053c1a6803f10420c7418380c9060a24d426a80970fa2144c26a867314460fac5b081030a4a0a5435d414f8816071418e880b000a207c3ca8229039e0a0418981c710420a3419d8305060e205c0f1801b019219cc24d8641040a08240068b61097e0a8c5ac8525029e0fe440e863709aa10a2146c80b038a0a040fc8005063a071c410816107460ea440482511ac62d346d787d109aa3572140c2ef0453071418e880b05fa02cc06387d106b608a203dc1c5063a202c4078281051a01ec15282fd01660f9c68d42a5839e097203dc80f063a206440b8405054a073c40f880f0fda0c4c0b0831d000a071c17d882107ce1d2c69782bb00f6207418082d189762552152c9b305f90a3614087ed038a202c1a6803f1042207c4078313063a20343ca82f907ce2f945118d5b0a26143c037865f067e205c40485490ce6)) (q (ReplayFast.packedGroup 6 0x9c4006436d918a00321b3c5f100190b562f9800c85a70d9c00641e183c20032160c2d300190aae16a800c85330dcc006424786da00320edc0691169040e1c68cc9127a0d841844069912e01a400e87c9048e212c21088b701c6200c19c8313063a24d414c81db041601bc4508673138e0fac1f7858f10de13540818079106609f42dd840903c6148c2164299863a00342898bd11b35091e3e4801d01c6200c1938247116e04bc2f68dbf125e0c440aa820b0e020d343f3883509f214fc04a87dc848f0cd40d9811d001a2e9c1a6836f06c21f9c41a85130d02342a00ec01d10961f241938507041617b4097c12f0019082e69c81628403141c5118201069a2b5468d42018a0e293468d401d8a0e1f24071880310ba1ea418981db0672003402e835b0fce078402d82a507d60fbc00e803d10dd0176283838f0682356c34e8a23182e2f9402e87db0b1e15243718561049200c4151820c83b702cc06189f71c35023601482aa80d3038c4018897000a212c18c808d040200341b6831710ba1ea412387e70176144c51f820b057a228443781db16ee01a4064868a83b70fc451f88a10a26001442580e310060c5c42e88b703ee295c1c788350b1e0e3466481db0eea07d43484247912e00140468201109600341b6831915ed0806002884b0632038c4018317048e0d741aa87e7106a0e3466481d703c607d41008204848f038c0c18802811b038c4018dbf001a078444b800510960c6400680e310060c5c33883d512da17ac2ed857f10ba0a64344808d0a921cbc12381e70b3a081458082c0848f225c002884b06320a64344836d05fa21743d48765048e2a821eac0e31006225c002884b06320db442e87a9039e0a6417e820b0b1e319c123c8970a2637d2105c07b096500be0178317002e082c46d82470d2d01a619a806881c70fb407183fb07ee0f521fdc17510950fde1f6832901c603cc4258897007e22dc1e8c3a31049038e07187c907da0ca41e883e787ce00321e8c3d10fce0d741fb8967112d0fde07187c907ee17b400643f787da0ca41f3c3671b35038e1f383ed01ba0f4419281df071a0d8417e893d19a2262c00880e318f1087e19a821e87db20d444b83d1169a1f9a10fc31f073232b410f86b687ab0f543e443d187a21f242d083e790960f56002889687a30ca40618c19001a077c17e83690bda055441a43cf8e1e056c10a4235846a0032133c26700190f3603987f087971a0c2e4425f84be003208ec32702390f160d98327077316b4006407580ea301a1c5c1c70f6d0dfe24985b10d950dd6289892a86e312ec2a286b886c716c43ae43518a0e1f021a0c3f114421dc2199c67b194e0dfc1a0431186ba060a185c67113cd09d6249827485af1afc307411585ae0d8c1ee405f86c607841388269061608d417e805f00a60f3c6738083022a253a185c1e117350c0624986c885f7119422442f98f86001444841cb8ce2072a13ac19f001108c613a823084a73454047847281a719bc28380f10a523454129402181a60084382858703ce1d5c5ce42f5816e1d4215ec3ef054b01ec257429f816e143c3a8421f8a8e087a143c2d700190a161b1800c8387070c0ec427f809e1bac27b427d910e0c12121c363062108860478d151a1907ae29c8435184a11ca09bc6950cfe04da0f4c507154213bc09b41db995e141c05d8703038b132c3ed417b892605ea0c7c4930b2e25b41f5817b8b62109a012c68103f2076c4c183550019003e2f681548007000c14f800f03ae0c4c0f48204801f19c413e83ef001e000c14f857f02de0f140c68220800709f42bf8671038a166c2ce840f057a000c38e85ed06b2263c0ea81ea800719c413e857f038a166c20683ed07c6009414280030e3e1c8c12184f704fe05ec0c7845484ff09fc2b042438afe17742e5896d048630d2001c6710afe09f41f183ef07da003c0e2859b081a0a1420782bd0b3a0a1c33682a5094a000c0f54285850a19f42a442bd85520c4c54942a589d2138c2ad4287839207aa142c4eb09ca156a0e2c48304fa0f8c1f681c484ff13842af424982f6063c23941c58bda32641ac84ef067e1042007c27d07c615fc33883fb0ebe36fc2f6835912da003c0ea871f03890916124824512d909f62bf85ed0b21097627d84ae84431f0403987fa82df0a146f04143833605ba034c4cf0a8a050c034887e843b13d40b4854a82cf189c48685b70c9d05762f08b26824b02443ed412389761e1a08bc18f090d03e6018820a81e30e3c34a85eb09ed02fe092812301d1028e33e867f08dd01ee333849f00cb37ec3b940138c660a94318400d80f60c6407c80f10026003440780a3039e205403d80650fda05746e5881c80cb207c03288210cde02fc1bb807b071a2024343800d101e1a943d980f100260e5434880a3039e0c5c0008aa709f20a6c1f0843d103a18ac52b40f980ca208403d80bf071a2024343888b010a0ddc40f866f0026003405181cf102a20343ca8819102e0f9c24d86a50d4e12bc2cb85950b8e2f5c3348a4f0d2609fa078c371017f205403d80f1017e1ecc40a800d101e01ec0328821002606cc051880d0f2a06841eb881d05f60d442f08502817f0bd405f40f197be0d845a68808817f207c009800d101e028c0e7807b0342207405f83d7053638ac17740bf902a0034407801300f6) (q (ReplayFast.packedGroup 6 0x8560eb81c58bda270a0a5c43d0fae1e4412381c503420f74193817109521eba091c7e70196034c21e801d0fae1e442288247050e052c1ee837f0245052e3f4801d0fce032c0698451050e052c2ea82150fd619bc0e2843d06ee1a9404fc5f9013e194a10ac287087a186416887bd0ca5071600e867b0d021fac3e9839305a1052e00e8695181e19ec1f787eb0ef61f62069c50708a21fa406581cb0a0e0ebc3f387d70f22052c3f5867b0cde286446080d30e860d7c196812f0a0e0e3c3f483410a3e1f5c3c887af00022a840b886db0ac203ec0e241cb8a0e1f5c3c882bc8297141c00e87d70f220b5c091c2bd0fb1016616a82d909220164235801b04e1032e3ea83390246088c06541238fd21f9c19c801d007e1fac30c80050f5e1f5c3c8805d097609bc168837707820a8c15a870f02962d843f08d730246072c52a8c6a839712ec1b884d10a8a0ddc4bc857280bb001402e41958366103a0acc0850c82222c219410985820daa020c28b0105007600e87d5000a1ebc08481590a0e010434e415982b21f8400e87d5000a1ebc18e8109003a1f5401f87eb0fd2010450186970fa6268c4a081e30192072c5b085f919e905660208711003a1f5400287af029f12e418e807302c20cec0a78990808300743ea80050f5e0104084c359032a032a020c041003a1f5400287af0bda0422086c1950fa504260ca892b0fa501062f685010a1e141c00e87d5007e1fac3f480050f5e19c43eb8109061e0c4c3e78073012e32b449a819f010612fc020821b03c60a2c3ec814905d203fc2c28159042904262bf87e90ce21a3411687d30a02143c176810905d6140428787d70f22176c3b24109803a1f5400287af0fd219c43eb81090cda043424d837706761f82116c01d0faa088e00287af032b197c0abc31d0981007618c801c81cb0d7c3a184f6803b055c3e9838d075e0964072801d0cf633240f18a6f03422a0c3f341578fd2039400e867b0ce21e442bf82ed0b221a5c34a8771094e140433686d7065e181c35240e581ca17b412340e581ca17843f340e58baa17b412081e1050e0044138401d8fd60394283831902ae1ebc00e822d032a17a4111422d875e0d34495825884471f9c512819d0c69065618c87eb01ca062e283820a803b055c3d783190fd21fac072850717be12d400e81798bc2082a0abc3190fd21fac07287d70f22055c1cc8b7b16ee1f3c0c58bdf06121afc0bc418b8fd21fac072815706322ddc5bd8399031617a43f386bf05be0c243e9834d1b5d062e6a08155069a21b43e941798fce17840f440e5863203943f3833507322dec5bb810306121f4c162824681cb0e6418c81a1048e1fa40728dbf0f9d03961cc831905ba088a03ac485002e2a9c13b807481a3159c13c80d1031a213c0b880e50cb2196c56b8319050e0d22072c8b901a209e40bc818b031a213c0c087eb062e21843d681950cfe13bc2f680611072226c34484a101ca2c142c78209184a083413b8472832b21843d681950bda12c20cac84f10c21eb403088390d02226c2838aa10ee20e3c07886db045a2faa068c27908b2201c30f884f02e2065427c84e701a113a60eb85ed06ba265a068c43d063203441dc8c6903ae17b44cb419589d21fac44d827908b2201c30f884f087a05c443087ad0a2628fc15e819489d3187c2744115871a0452274c84f09cf10f436e427989d2139c13c850b0ac2113c22586950cc612bc44d44e9913609e4283838e89cf189c45c827908b2201c43087ad09ce226c283856115421d940e2c507062e0af40e981c489cf139c13c84fd0aba13a444d80050d122afc42780b30fd60c640f08a0089cf17b413c8459100e21843d684b183d2226a233c3eb124509e644d8005109e10f413c86dd0fd509e622c880711720c5c43087ad0176144c63989af096212dc45288730cba0fac0bd83f10ded00ae13c87c501de119c0158754819b0e440da855880af033402b444186ba252a1cac7bb000a219a04ec07701390d2627383d7072a222c1c6883919de1fac44d8daf0a0e0d5434a80550baa0dcc220834889cf0d3434c850d19c10fde071880286db11f41fb813902220ff41b644e587de1dca271c49f017212c226dc2d3048e208a120c1e105f904761a98cb0801b04740064115822a003202fc05f0019083e120820e8203040400644d98f1a0032030c061001901fe03f800c8117022c00642bf857e00321fac3f5001904c6098800c81830304006417382e60032137c26f00190b7e12082de851f0a3c0064033848200ca217c241085d13066cd800c897f25d400644b5930a0032252c8d70019128e309800c890f2044006448384821a82121c2430019092e120824a8257090409541d183a20032128c24104a104f6120813c890337e4006447d99b60032238c2410ba511a6282800c88c7320c006445f975e003222dcd470019115e48c800c888b253c0064437924a0032213c77500191096470800c884709045ac441f8eda0032208c8c30019103e447800c881b28ec00643fd90a600321fdca5b00190fde52e800c87db249c00643d5921e003202ac0550019014e029800c84cb099400642d985b20032163c2c7001908e611c800c80b7016c00642cf859e0032172c24105c908f6120823c86e72374006426d84da003202cc059001909a6134800c84e3) (ReplayFast.packedGroup 6 0x14602887fa81af0c643f840a1983e30d42f689bf0d2e145433084150b2101461a680510ef20b4c1ba87ee80a301441a680a1001a0da409540a18a2626fa028c7f106c21fbc340836f0576003201ac7fb01ae0ebc0e080a1001a030c01a830f0afa00b46d380fd0fde2bb41d1886d06561b04419820f00a2120c1de814481fb0ebc0e080a1001a00d42be8da701ae1ff4187879306a61a0407e82290fe903f61a9802d0ce6030c6a780df09f220cc00781d081af0ebc0e08035061e134426987fb0fea03561f78200814300d41d781c10142035426887fb0afa00b428480d7066e133206ac7fb0ffa00d41d781c101aa13543fa849b07de144c25740d58ffa00d426b857d005a0354284830f169a26fc3f783a305a621b206ac509030e15f4016849b01420ebc0e0830f1066010c2b0847f076612bc05983eb085616c43be816281430c3c06a87fd0ce61fec2be802d01420fe470f894081ab00d41d781c1061e264426984c30ff6101c2be85a5005a2854050cb4d0fdd00d61d781c1018a1fec1d781c1061e2d0c3fe80350fea20c406a86710f26037a01ac831005a035418783af03822d0c2048035020a02840d38d3103461fec1d4827d04020a541f586b5085210b4324857881430c3c00680a105fa0d343fd85130d321a043f789bf05a5028618783af038203545a18409006a04140b081cf0142357c00d82c281430ebc0dd80a108ce10a201ac0d5075e0704187803d006a101c5a184c70ff6030c2be800d005a0b9c2848336806b0ebc0e08035007a1fd40f180d50ffa031413580c901fd00d61d781c1061e0c540e3802d006a09f206ac31501fa0ebc0e0830f018a035401e81051066068c00681b101421fec289820107d6082c21885b10ef903561d781c1062a0c3c3fa80d5021a03f441981a3001a32ec3fd410d861e382a06ac3af03820c5418780d5106603f60e3802c81ab0ebc01a81c081a3069c00640cd82de056c009404189aa011c62a80408123109c666402f8a0e0a92016c02d005e213a040c4e300cd01860d6800c805f22e422c8807005e226a016c4591136001401687cc805f0c64017824700c222dc06884c10f99018618c802f0c4e1784030800d0a26082a030c247057e01842a88839035a1a0434a84f900021f740618424805f21840eb85ed082e114418881830b2e0554283850f0a0200341a683ef107206b42a4802f071a33241eb8769116e078c14d863900f3081c61d848880ef17940eb82af1602105c5ab862303d9019e2f08513026d00be21e80cd03410096229841506b230d200ec66f160500363ef87e9003a01dc017830f001a1f4c01287d507120c4c3f583d10f9d009601287af001a1f4c017830f003a0d841c68cc9127a1c040fa80d5068a06bc528823d081d009600687d3005e00743f48005062e048c3ea400d80ee2f5401287eb005e1fa400687af000a0c5c3ea821f0f9d003601287eb0d0201dc006811d13050036017830f02a60032012c02f0fd200943e783170f5e019c40c87e0804b01dc3138421004a1f52033c7e900ee189c21087d50cde00bc187801d0fae1e440d98701058a03f45ef82ab07ad00be3f480770c4e00743eb8791005e019c210866f0faa2f7c04087d300f2178418c80cb0fb202440d9870109aa0aac37783d701fa1f82048c0770fd200bc313806708421f545ef867b0bc21a5418c80d30a0213e404087d3004a1f3c03c866f16062f3c3eb87910f5e000458c8171049e29d2040c02f00ee189c03384210fae0cb433d8bcf0bc2328c5e9869506be140439f873b0b7e2e342fe8ae707de18c4048848880cf00bc3f580670faa00143d7810d00ce1f545dd807680cf1fa403b80670fa61a04040869509f200bc03c800d066a2f7c01287cf00020c6426c400d866a06cc00640818bc201da03ccbd500ed019e0178bdf00ee349411a80670a0e0c640bc406787260cd434886b700f21032017c077058a1f4c03380050faa0964040802f02961faa017c7e900ee0b143e98067000a1f540a680810bd200743eb87910cf619bc52b8bcf0a0205d466487cf03c611dc3a482b9005e12242fe86470ecd0536033800506321f520a5c393066a120a040c077058a019c00282590faa17a42838a6f18ce02cc18c876f05f9019e03b801d0fae1ebc0a587eb00ce1f54193815280cf17a41ac82b117ca02046048bed079235042df843b029a1c4c3c2819300ce184466a415380ee0b143e985e906c20e4c241818b0669052e03b82c50fa617a431384210cf61f5412c8a6f064e06cc06587d909aa052c06282c9020a1f3c0138aa2829700740eb812382ea1f3a069c0b3095a0bf40e78d2e8197270c56a8d1c80f3151c208407780f21f5400287af003a1f9c03b87cf065200fc10b87ea80f301dc3e787e705ba00742d9815280ef1f9c00e87e901960c3c18983170faa1ebc380807900ee0b840d78a850fd619ec069837702460ed421e81cb0fb225140c287e08247007438082e1035e2a143f5834d125e091a069c01d0e020b840d78a8503ca0f5c1a682128197032c3f3801d0fae1e4406981230296088c0b881b3036a0dfc3d7887f0fb21fac33d84a8844710f4111824711a1088e21e82230305052e27c843d02960a1c16681830d22088e1a688d0829710f400e87e902961f641bf830107ba0d84000414b8296))))) (q (q (q (ReplayFast.packedGroup 6 0x2542070c22304bd001e23282d7088e14841b385c102560b340d68237057e21a433984f910ce271c4ea85d5000e265c16188ec800f0fc40d682bf10d2126c3ce885103aa0ac429284bd014e1d94003867f01c21c2c34d815106aa042a16bc465046e1124168c4f105610b360d682cd07de01aa166c5d509f2171403542bf834e09aa095c46502560b3467385cd05a20a9441b85d509f20b346ba82c3109a0d6415f42cd859a0b4616180fe859b13c411b82b085871194166844705850b362328d5902990b0e29082aa846f08dc23285cd1ab108de11b814d848e053211bc5cd0c7611942ea84f9089213c4147823714ae099c093882306ae0afe340869a85771f2c002884c8573018414483e0845308ac1148082808f135402382c90032145a158c1ad04d5068618785d509f2082c044416b83660a240d083e102d620aa157c21304cd0aae144814c831f124c2d8843082d7030c0b582fc82ef0fbc2f0883b0f3212842c8866702ba19dc1a687b7063a032a0a0c1e51265047602a814080af2134337883b0f32075c08e808d10962b5c2f68a571b7e06bc4e18501107a15243a8818f0ea6015c422408d83ae0c5c337808d0bca2a7c15682af08ee26545ab817709122ce43b58b0d16fe1b4a153c0c700aa05120a5c19b0356052a14ec5b105390a96093825e8523049c082829106890416093802c807b00f40618104808b06ac022849505330154052429791d210620dbc367011506262fc81e50afe0622024ca130091046e08d81b68373046c0dc413b8236147a006c13b001905060a0800c827f04fc0064295853200320cdc19b001906ae0d5800c8527146c006428f8a3200320ccc1990019015602a800c80b7016c00640c7818e00320d4c1a90019068e0d1800c834b0694006428b86ca0032144c36f0019030e061800c8227044c0064135826a003209cc13900190446088800c826704cc006427f8d3e154213ec69f0af509e634f83ac84eb1a7c312426f8d3e153a016c6bb005909ae359802c84cf1adc016425f8d6a00b212ec6b90059094e2a3802c849f0cd4016423d874a00b2116c3a7005908ae1ce802c84530e6c0164223875200b210fc3ab0059086e310802c842f0e4c0164213873200b2107c6af0059081e30e802c83ff185401641e58c3200b20e8c6b10059072e356802c838f1afc01641bb9182094a043cacf010d06d633c80de83630c4c6c541af8a1e0d020c6c2ff052d062633c834e830b0f8c20a417f89aa09d20a4c49d04b9050e18d8554825b0b4c3604103812e0612057c31902050286144828e807f389c01ac3130069000e01f80028113000c421407f908a1e64026c0df1079010e0a1800c8073150c01640338d0e19bc58083830d4900ae18c814706120c1a012c3690019000e44c803900060ce43fd4003807200ac016800300e61f0418a80328007010c034802b005a12e400181f3015e07fc202400380722154026800306b215044df8c21004901360218069005600b425d806a808700ac016803900861fec026830f062a1f0403f800d00e60d6442a89830cc21a0441680a1134608ac1e8407f83be030c17e8369001e20b2026c2b110aa1e84026404380721794015831313ea075c01dc96d00ed00e601d80390f82232418e8a0307ce20b201dc89900761fec015802d0086003403584bb06b6143403f892b105901fe286835b030e0c4c42a8cff1b420ddc2228107025a307c19f8cfd04fd010e01c85a28077226401c87c100fe010c03482c10afe0c8c039803b012e086c08081e30292219a021c0390f8201fc015802d075e189c191806b018a15e46b480430b7210da03fc0390f8200ac016832303e6115c6b44039913202240348039177620b201cc06b075e15e4169817f068a00e4683807f083d00e6034802b005a00341ad803911ce1fea01cc2d3007221ea03fc51b00fd05fe0158127874600b2044c06b062a00ac01684bb054e0034044882d05320cac4ab83f4811301ac015802d0976063418a835307860d4c18a806b005600b425d82a7001a0a640c688550f420dec1bc8b5b067e308467e86d916a202243fd80ef01661202015cc99075e080c34f806b0d8e189c2bd802b024d05de225844f0b2d049e416837d0d0e0d4c418869909f2071c06e812712f20002093c1c7075e01ac34f86c70c4e20b41a9837d10aa1e841e18333031205dc3aa8570805701a403584bb005a19ec01585d50d2e1a541ad84f904bd00ae034806b097600b40e38069036200340bf835b062a0b4c03584bb005a21543d08461079206bc433802b0166120409387fa835f01a403584bb005a19ec24981c7062a06c4006835b0d2e06bc34c41b185a601fc28c851b06da11220d7c2d3005a21543d084f90d2601fc006817f024e11841e487fb06ee0a6c2db809702e60fec32883e504d106b625d802c834f151401641938baa29ba0c2c247059e099a0b7c5070d020d546854155880610a2073c0c501cd010e26a8042828b051400640e791320c740f0846305fa00341a682d30a26039a021c043036204120a9c61b052616aa0a6c319087a1cca0a5c3fd0fc6020a09bc3d5059e2674133412b8c4e10f407f8d2a82470c1418381f5060504762c085dd0b2504361548423109502f642680bd0fe103fe101884c81fb03f43f840d781ae1ec407ec0050ff5) (ReplayFast.packedGroup 6 0xbe44ea89c70d321a7405c83f10b1e19fc340867d01461d943da86e319fe00c410482a503ce0792045c089009a00ec04581ad00ce076a045c089009a00ec1ad851302ae019c034817909aa124c086818d0ce215fc34e85d50bda0ff404585f9040e067c2cd8d6301060fe40858428831b079414e817f8baa1a720bcc35b0a26353c19c86990d02209c169831d024e0a9443681e482af039c28984e880cf144c12b404d8076019c187804d035a212c04480df8a2605e203fc2a5024e0bec1a5404d80ce0c3c42681c1009a1344563404d8076022428984e9109a00ec033830f0112144c422817909360704026807f09aa22f441e407f90962134422867301be15b42b987a50926067c03f82e881bf094c01c80df107a124c0ea821b033d037e11b8844809b213418780890a2621140bc884b0ce607043cc81a1009a1354255883d01be0632026c84d0112144c4228179109619cc3cc8157031a0134249810d02fe081c045418d83ca09aa0abc2530aca15a41fe808b03a2081c0f28ab50609019e01d80670f6e022428980bb0b5e212c0d689d5108a069c41d8799057a20f426785af10962754422883b0f320af441e8493001205c407480c90991019e01d883b0f3202240ab81ad109605dc0c6851313aa02e4033418d907a1354422831d13220cec10f818c82af00ec044851310761e640ab81b7108a275405c89c707de13a441e806709aa212c24981d5021a15b4118819e836f069c26885730f4a1e2a0abc03b0112144c41d8799103221144ea80b9138e0fac1f784e9107a1354033884b000e124c086808b040e07942048e2e821b01f41b0403b807604343f8803510090436044803b036e00d40e080d1061e055c10a810c82af055c41e41b7836e04320eac4d505e106de19c884c82af135401e410d80760c3c05382e70381029e42680e7083500ee053803b014b03f43d8403b814a0ce401d40e1800a022201dc0a5007606b42f681d70112355c0f28215107a124c2d8865505361b9a01dc10d1096075c5d185ed00750296053815701c2022400287b90f1e07743e481b7052a02940b8819b0356020c139823d0f6a0d4c1e183c906f60ad413d40a5852a0004158820f07fa015424c80a5001605120dbc00503ba1f240d684f9051e0a4c22481ff057e0be44e383ef072a124c0ea81b683bb00142f0829514061ed4107805503560774063814483bb00142f08a030f6a0a541478293069e1122070c157014e07ec04481ad04ba07740cd81ab0106081c070425f852a016a12ec1ad09f20a3c1498007089207fc15f8845138e0fbc41e84930116094c10f825c846300e410dc207036e022c16a8ad083f7029c0ab884b011217843db883b0f32057427c81cd03ba066c0d58083044607ec12f8563005907ee2fc821b0c6619c40fd8a8083bb0a5400082a7041d07362f0815d0a0213e45ab81af1a5e175c4c785e3095a13dc3b2874306be0cb40008171033606ac0778b7f010600a4139847282bb039434e415783ba029e04480dd02ae029c0e683590bda03440ae81ad03b21fd426a84930ad613e434e41d987de15020aec0dd02ae0dac05381cd06b20344034815d05d61fd20aec3ef02b907361ac81d705520732053c089014e0a54061831d1c5907161f785970b222e342c186470e320762053c15706d6034416881ad014e1354249856b0012001c12983fd0116081c6b182990105029e06182950dca0a5406181ad0c4e03441b785d506da029c41381610d020d4c1a28699044613e40e240a78bd6176c14a80c301a203741f7874b137a12842ca8a330cd219841f48583095e152421d84f90d261d4c3b48729027e073408382a3056a08c4246833d08261e5c3788401079e029c5b0436d835a0db410785bd09320b6432b436f92da0db44e18a03104d0db60f281ad05490b461b580d105a201a2107c295041d0b4606182950dca0a542ec84f900b5083e11e82b101050716168814482af1fc40ab8263011217b4068820f035a071441e84d5092615ac1478293000e2b440ff8d570539083e2f680d1109604340bb85d9107a13e406184d5058a04f423b825908fe05142b585750096083c5a04157852a055a072cc0f0d2a0e3c1f8867f0d0203921b5c0e7109a0ce440241cd839a0f221b4c31f071a0a141a48cd10d210d96109831f14621a421b0c25302fd0d3e09383fa80a701540a2800d0226014c28e4349859e30f21a2c25f04ce07fc103825301061a5c1fe80550baa0dca1a0c21704bd0cde415844c83a307442b543358cf613f42948220810f021c58680e8866718045d1432b83520f5a18ac9310222020a189c22907ad00ae109802a8613049c43d4303824e0c1a180c22306090bae26a82ea85ff00940938105068a0bee238830485d70c7401e42e98446048a173c29509810b7e1698156856308b416b423d847a0ac202dc05b02890b5e32f8111068d0b4602a80828443230411042cd81860bf2029c05308ca117423682708587084c12783de856308d41a2426f889606120e8c0070012194c278826f03a108de1f789c682a3123c5684007800e175427c8a56800f08dc1688007092606b417d81510caa0ac4170882b0452094c12e42b186ce06b42ea84f90d3a0a9412841d584a60ac20a8c2fb06ce001c2ea84f90b6216dc161826102570d6434e410b802a)) (q (ReplayFast.packedGroup 6 0x6741ed4059814e2d1c004803500b2014405385e5004a0ebc05281cf12d9029e6df8059004a0fdc02881c70769019e1158337045101660798024806b17b41ae83c6804b002401280350bda029a029c5b50619009601280e100cd00960338035001203e401280e30112014c2ea85db0bd6016404b82c1061e02e408b87c70f75045e234825502e502e618780970a0e050202cc09701c60b046d88059017204f414a87b504e2015410740b98a0e2f240c3835b13ae1584610812480b3141c5e483ef1ab626dc257814906b6127c37d846e80a7022428380e303f201643dc81af017236c4277869d071e1ed41ad820f00a602140b881fc81f3002407c8034820b062c04440f98bc2029e04485070636082a02cc0890a0e0162033c0350012019c004803503f2022428380a701c601340c0843901760d5c41180f9012e0c3c0938303088a05940a0823b107903e62838dde814f141c0bc85e110760572033c7b7011207e4283806701c6025c4848469028220f2033c5070bc20166194820a806b00d407e803501c2016202ec4ef0ac20e3c1378c0e80b300d406e8009107602f442681c1011200fe28681810ac20e3c05d89d1013a06bc344817d0fb500d60048089006a03e43f8403580b200fc01a8117004900fe02c805d001205c4044850700ce00fc0ed8bc91b6215842ae847f0a4a029c0dc878f0f6a0edc107802f024e04141a7834700aa0fac133863b026a044c2358448814f05c4283855d0a4a15845e481af02c2029c0418223040e00b2053c38f010a068c1ad8c1f1a9e1f6a02ec05900ba00d4402805d00b200d405381178112019c004405d80b20224004805d01f31ec4033812d1b621fba02ec05901120024283803f067236c45e481db01f21e3c3da805d06b6014a07cc03f0a0e2f246d88339063a0b7c3cb805d01470d3426040678a0e26fa02cc7b70fe2002404480bd0276144c18e820108a206bc10583ef09c60e3c67785e1107a208c26d81db024e21b40f2823d00b208b40168169088901661fe8083092e016441d8799094616c4568865109be17545ab876480a70a5410782d9018e014a01fc2b70a0e0ce45a585e1004a06bc01f8bc9071e29bc27781170c66028c2a486e301f20a0c36c82490aba056c59a40098012093c033831f06ca0b0c48b8253055d042e23d811c80cf002412782af00ce03740048253034e084c18c89048213133c3fe409d8a2605e2033c067001202743d8824f00560d340c1409d8012093c0d9809d04260c8402883da813b019c188809d001206cc127831905120f6a04ec2130011022e0308bdf07b901ce2f08983000213e407240678012093c022c24700550106144802a8073046421f8270804b039c3e54009807202240048045008207641ca8025034e0c6c0cd81df0476038c0d0800505fe003c3da4025807201040448045000a00240ec839506b217b418d818d004a038c0d6849300ce1024105809d09f2144c0ab808280cf07cc0f28cbd052d00964c180df0d021ed4093802503890106022808900120424020404781a2030c164404180ce00e40048359064607640c6819f0082038c023840504aa022a020c323031a01cc339898300821a0412a8309104d019e0858008808b00e40448009008a069c0bf806701c606b404b831b0336063463d8083072a12640a084f90a26010c2bb4067807202240048067009905fe0048039008a042625c8072808b022400281f9021206b4071817f0f72178405c8a03072a1ed4093806705ae083c25f804482ff0c8c06f813c8213022400281090f1e0be4085867302fe038c1608097063605cc0da8395047616dc2498cbd0caa17e4146417f8ce600142f08a030f6a049c15282670bf214941468ad316c1042e0fc8036821304240444041833e01cc19180408213039c09e835b0a26353c6cb80e302fe042412a810a827b025c194807f852a0b3201cc03900fe17b4044810d86ba259a03fc10d0072002403f81ad01c607440d3831b05fe04f20e8c2c5027a049c18d8259038b29ac181419b843e29920abc19b04a60bca03fc10d0072002418d813d060601fc0ab82fe83130fbc2f684a11a3a171414f8590821b022400481c500e60c8c01c883b0312102c01d835d08f2212c0868baa831312e43cc883d080a05dc42581b5031207cc49941c5801200e40d680e302ee20f401d81a18a260ec20c6c1ef0601055e0d38c7882830fbc3168d4e811707cc0a040398112022c2898009007206b4071818d0112002401c81ad01c6055c04540398112022c28980090342212c0db883d09260424234800706ce0b543db8ad1017600e44ea856d099e21120dbc51303f20fbc0d887b7017612da0d8c51307de271c1e641a18112022c289800902ae06363db8179817616ba0abc1f91212037a0a7c5e10c120bd42c8412b818e0bf2085c1e5090d02e61f785c50942143c0e240a58186242417e408b8012013614a80c7090100ee0fc80d1018624241644009809a17b400487f100760224289812a809b002405280090fe200ec044851306b60c740288d4f0fea053c3fe82ef0ff22752018c5b10b510026026803b0112001404580670f921f2c0d68035006201340448005011600ec03387c90f960d6c2898d4f072a124c0d681a7099e00240b881b106ee099a018c35b0a26353c002878f0f72) (q (ReplayFast.packedGroup 6 0x5d44164017805600d4004867b000a0034313866f0bca00ec00b87f30f2601443fd87b1021a295c4c180610a02143c1aa814f0fde011c00d84ad0092014c3fe805707ae0a6c217863915ce15243a9876907fe122450f80850192216c04140538012001431385e5007600d401580170ff61ec4024879314ae143c280814f07d6011c33d898306aa1fbc086806100a21fd4267840319920e3449e80d903ea0f5c041809b05c5012618c8034802f012443381bd0092002400286270bca00ec00b4049864a002400286270bca00ec33d8053021a260c144806106aa01240ba882680a70c94029834d06ba018402481bc80af0ddc1c883cb0d4e021421a4049801219ec0028ab306ee0f5c14d8332805700d419380050c4e1794004803b00921fd4029835d0055014e4978008809303cc01a403b8cf629bc13f806a806b00d400280090112000c0bb4035806a00ec004867b000a000c41e898304a2011c43d888103e60e8402980da808f002433d800513060914199403b806a0ca402e8009000a0224001883d01be00ea01ac0350fe100f64e18503039e029a00dc00500360022016c0050012179414040258046023200dc6050541005e00480050bca18042bf8633002e18c2006c00d10e2001444c8947006d005e2c882b3070d0036004867b000a00341ae8982801b0024101884d002e01840028627051200dc0fc8b4700e220dc012802b015e33241c6893d03ea0f5c62082e5012a026c17e8495028a003400d83bd02aa31e2015c4d500c200f2012c00904060c64426400583b6002407b802505560224016802b000a1e640c4883c805b0224004867b0bda0efc023802b00120094002805701fa16dc03b831b104a07cc0a18cbd00921074016407780120094015800500ae03f40238093010201da049c00505260a3c0a84081804a0024015800500ae03f4023831b0b6e010c16581f117b901de0128009005603fc002805701fa011c18d84930cde15d42928dad1049011e0158009004a001402b80fd0bda24bc4b6810d069a073c18d812a805701dc01587b106220094155804680570094023843d064e00ac0b54077804a011c1928009087a0b7407b82b8808f17b4004838b008e00d41318077107a270c04440778112009424984d5008e01dc00480ff000620ec3f880090cde19ec2f6802514ae13e428985010a1e034420b877f0ae9011e0fc80470112002433d85ed000620f422083ef0b2e06fc0e7834d0149011e19480090cf617b4012804706ba32dc04440778bda01dc01a826080ef17b403b80890012000c4e2883c80ef0ca4012800901ee011a012c017004a01a201acc990011009601a8024808b1314434402d82a609e2012c02500ba0a2402280dd00ee031c01680170886002433d85ed0cde21543fd8a5709fa142c20b85970a92191c35187530e9e14b42a9840117b60fca03bc04f00b90116012805d008a0a243e087fb064e069403b870105c20f5c1c6896b105901de6df87fa808b011406187c080bb0224012c0250011013e063804585123012016c1cf03ae016417e402b81ee0022012c67b0aad005e00485ed0cf629bc44c400f8c0e172a004c009004a003c01580170a1a060401685e1013a273c02e4041862e32bc0c088e50a1a258c4d88aa901d2047c02e85eb09161da43748709009e04a4055810e805b00b40ed40178056002403b8045004a003c12383af0082178404080c70bc213bc1098319028e058c17e81e30a16073c69785d7002e0612040c5070125010603b80250082071c0344077808a00ac00480770bc21eac42f81e9113101de012800f005a22d2022c02b004a003c004804501ba016401683f701be14343fd8081105a0d5c6cb40458012009401580dd00b2003c02283f70bc2062c3fd8067818e117a02cc32501ad01160e3807701c6035a015c025001e002404c802b025e1ee43c7802d0f9201643e0402d838e0112015c009001e00941d7823f00560fdc2f0812f005900ae1d7823f048e071c0158066813300240078025075e02642f080b906a21ee42f0815d0f8102e61238327018601fc0d281cf132a02e40a284f90d2902e602a826506250266007802501f20262050c3ef005d026609787c8812738340ae408184260b3c142893d02ea262c1eb815f052213d4395407797be071c14380e080b31434040402b812e0b3c1928247094a0f8410b82290142024c04c81030b9e04da007c00900ee046403b81250012003c05c8059062e0c3c2f2802b005b062c3e0402b801e002403b80b900b20c3c0128213060e0a24015862703f20694061833b0e020f5c01680950396051400682ff022d049600480771132141c228402d87ae00b4217821d0c1a04fa08bc4f3133502e605c811700d104662f6850d05ed045e004800f004a071c0f2834100820d74286824a817322d40078025001222640e381e5068205bc41b4077801201dc2f681190012009403b85ed0ff60ebc484818a80cf019c3d84077804a003c109887a80b317b403b88be801f36fc00480350012009402c811707ee179400780b90233035c0c587fa81730c940c580b91059045e0e380350081038e144832501c60b6c48b822903320f6a07cc1c70081038e14480e187b20f840d4822881730a2c10b831f19a2262c0888315122e0caa053c3af05120292033c06707b2) (ReplayFast.packedGroup 6 0xbb40324013801200540028013003a006c52b84f90041006e004800d0006001c41d801d002a004c196801b00d2001432f85d500420a4c147844907f611f41d0813907fa078413840218cbe031c02d401d800e00240018015001a20ec009832d003601a4002865f0356007416a83670892044c3b1401d800a005402180070012000c006883b00260cb400d8069058e08d432f826d02660e7c1a1401b801206bc33d89830bc2295c5ab85010035004e00480070716003433781f90382000c3cc883b002a208c34381af002601a400e800109f20a4c1478695071e286455082bd08921dcc41e85890b1e00cc0168017007628cc3b286d30cda0cbc33285370a6611540108029142e03b2016c799107619bc2d887310e5a225442281e307f22f043208a4e803b001c0048003002601a4006838b0cde07e40e0882310761e6400a81af0d0e05c40218273003a20f40168a5716ae00c42bf859105da12b43698b1901de00a422a403183ea186c018402d800e0024001800d10761e641c581f9038219bc0d78171003a20f400a804304e6004c03488230d0e00142ea85db005a15fc17687730b1e00ec3b286d317ca1274336832f0cca14dc29984550042344201dc0090d0e19bc0f38783160a190424e8b190d9d00b624985b10295007627280b7135d004e0048003000e20ec006838b0cde07e40e088230f3206bc3438015000a07344c1801d0bc201cc0e980e502e214040a784ad0b1a2c6400980ef05da00a40674007800e00b40348039802a0184002843d0229001e002801500c200b40038037864e0ee40344007805a0024006801500c20014337800100d2001c143843d01160ddc04f8da8805b002433d800d0ee2005403080030bc2260c52b8e0d16ae13e4280801b01d6003400485e114ae13e4008801500c20014012cbdf0186051402a870080370014322800500121c9c11785be802719bc33d8086801b0024001800d002a001402687f0801b00140128009002a001414a80030026001400a800d00ce1ec2006c01500c20014004867b001a0c3c2f08627052a19bc0018a57130613e4280850f0196006c069835f18c60cb458184a70f0600b43fa8037052a0244063813e806f1e4c2f080091c1a19bc52b84f9002a0184002837711161d6c1e58085092a042c0f581090ae900b60028295059e025c1a4888b072e015401c811c801b001400a82950012000c006801385de0292006c009000619ec4c18005002a178452b85010a1e006c1af82950632032c06980130f621e3c3dd800d0379004e004866f16061784706867b002a000c0028acf1632021c00980c90dfa05b4183401b9c1a0014004873d0e7e1c6c2df85810bae17f40e185ca802b00b400d8015000a01ac21e88c9006e0c5c3e081950b3100de00a8005025e006c00a806b087a225c004867b13060d5c41688c914ae1f0405f80c9063224f2016c01b002a01ac21e8897001219ec3fd800506d220b41ab898280370054002801b005900d61c683d3000100b60a68068804f32140044025829a0fda00cc005025d00560448009002a006400285130cf60c3c0518698803300540048003011200643f880dd000a08fc04b81b1107a040400d83f68033022400c801b832e002200cc009011201a42898a570112144c004867b000619bc5a685eb0bb600543cc883b09c613943b9883d07d616242c784d5092600640bd818f108a009c24d820d041219b413b81c91651006628984e30ee60fac27280090cf619bc00b8a330cda169c0e482090776167a00bc9d50d121d942a48226802b001400480030716005c3f880970112144c52b81f70baa178441184db07ee24340db827104d228fc41e8015046a08e442284930b6e05ec13a8650802f022428980090176000c3cc883b0cde02744ea8a5703b621142ed85eb057a2a8438184b7107a1d442a4876507d61d4c276817a80230024300896d01ea2a0a006c0090cde178433d80050afe180465280cd15dd002e004867b07ee00dc33780050a0e005c00687f30f26006c02c80d50fea009453785db0bd6088429687fd080616c4123828705de0bf40058019002210ac138863d06c500963c987f30a0e002433d866f0afe29bc2ed85eb066a08842988b6d0616167c30581e30db205b40a3401b800a04bc00b400d800a005c283800d136e02cc22f400d801200dc00b801b0a0e19ec1fb866f000a00343ce885109ba05cc2038a6f0bb617ac11085250a5a0112006c0050019006e07980178a0e00241fb8003000a1fc404b80170636050200bc005012e0024001890d04fa141c33d883d02e60c6c11d81050d3201f42ea834d02ce09a42e88274801b16dc22f800b07d9001600b81d7000a002431385e5007600b400687c11386006a006c0050bca003400480171c1a0ab40eb8317015a0094102401b805a002400286270bca00ec00b801b08ee11440eb8bd716ae38345a382ad0f8214042f1871d0ed207b403c402d8012001431385e5001a00ec3378017003611440eb8bd7082e2d5c706818306aa0d741a684f9055a030c068813f028a012c126822504661ca421d84df0a021384044882d0eb604441bb8b92805737044224017801200142f28035002e00ac52b87fb0f261fcc1f7803d0a02143c0a787b0805700d41928017001219ec00285e5058a260c016834d0196)))) (q (q (ReplayFast.packedGroup 5 0x14014828717920d3452b85eb0bb617545e9878f0f6a0284110852d0f860c641c683d714ca046c0f081308023001c283800900162f2452b85eb0bb619ec34c8bd30006004418b801b003e008c031806d041208642c7872f0292152200dc00b062e001c28380090cde2f2452b85eb0bb619ec34c8bd300060014050801b066a088426580f115561d0c019835e8023001c004866f001619ec28388c11792295c2f585db17a6000c3c78211014200bc07885490442162438b87690a5a2db43e18011061e00ac042888b12e6051c4d081f48057122c5a740118012001c283866f00162f243c7867b17a6295c2f585db014200bc2c788c100221a64001800506be00cc0ac8d0c8053001c004867b17a601a2012c0070a0e002433d8699000a00a414380070012009433d834d06ae20dc060838d07f6064c02f4029803a1f2c00387ab10be002c69a81e8804b310418c800517be0902010c5290375007600580070a0e002433d8003003220ec3cc884d0cde2f4c52b85db0bd60284110883d0a5a031442284d30055002e004867b000e2f4c0054017800e00240908c590a5229dc3ed4011800e141c00480030e7e1d042df87150a5203ec0478190800f001c44c8007000a039c008401597be090c18a40118022001c004867b00062134002814d1a6a1a52008c011000a00240018007109a13e418c806117be31040a2813f00aa222c0484011802200240018007109a144c00280c1190a096a008c007106e0d5c0048003109a00140a68ca303b5003609787c0800f005c0068015000e0224030800500120f1401b88c914ae004427c8024802f0054003808900c2002400280170072232452b84f900270e040094017801a0054003808900c2002400084f900d6295c21e88c8802702245ef805a801b001c3fd8089000a00540334007802a00140098007061e0b9a003c009002a004c0688007001a000c0028017037e295c1a684f9018604fc0838021104600243378a570a022d5c33d87710f3220ec00e80330b2e164c63084ad094e16043a880b1087613dc1c2872108ea19044b681ec803b00140e7831d00fd005e00380090006005c00980150186001414a85e100d219ec337800d0ee203443cc883b00360084149828f15a2128c23e874b113e04e441e83eb03c236d200dc58b0b1e01ec3b980a90965005e00380090006208c2ed867b0cde00343b8801301ba1e6441d80150036007427c8293051e2b44014857f0e960bb4366801680530034004866f0006001c41d87990cf6006c0198013002a030c2f080690bb61dc4037802d108a08dc41e401d802a004c06880c3000a097a00dc58b0b1e) (ReplayFast.packedGroup 3 0x14a460d8dda8027002433780070cf61a542f588c1071e0c5c07886d90e0e344c6808aa8801f00145ef800904e600cc4b981cf00aa09c2000c00b063201ac004866f001a001c18b87a101ba13e427e850b0026000401a882d033206a45838083024609cc00786d911ea344a007c57f001219ec33785db067e181c00783311b51004e0058005002606a400a400d800a002c0064011801219ec003866f000a1a6452b838f06be17ac39f8735004216fa005c00b03f200240018007003a004415d80bd10760e2c0e0803e8023007400580070a0e00945e4801100360c5c01f401b800e002433d85070cde002c34c801106ae)) (q (ReplayFast.packedGroup 2 0x2400380010a1a32bc52b838f089e001c00480010cde31bc28680270cf6002c00281810082158459f84ff118202d43b281d300ea005a000c00b0112002c42a8001001b002c44c4001801219bc00680070016013c3fd83170f4219ec0028bdf075e01ac18c827f050e000434a801119021754448800f0026) (q (ReplayFast.packedGroup 1 0x2c0448005048e01ac00387c10012000413f850d050e003c18b8010801f0004003850d0016022400282470012003c008ca570ff6175422d8480801f) (ReplayFast.packedGroup 0 0xd0016000c42a80008007000c00440018002002c00c80888003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296181 : (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) p2296181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h62 h64 h66 h90 h91 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3994,(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,Z1791,Z2811⟩,⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z596,(R u91 Z1384 91),(R u62 Z2335 62),Z3424⟩,⟨Z771,Z1563,(R u57 (R u50 Z2493 50) 57),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,Z1861,Z2850⟩,⟨⟨(R u71 Z369 71),Z4143,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1186,(R u57 Z2076 57),Z3231⟩,⟨Z664,(R u91 Z1426 91),(R (R Z2380 u106 106) u126 126),Z3505⟩,⟨Z794,(R u91 Z1591 91),(R (R Z2619 u52 52) u179 179),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,Z1076,(R u101 Z1892 101),Z2893⟩,⟨(R u66 Z477 66),Z1206,(R (R Z2195 u44 44) u171 171),Z3300⟩,⟨Z702,Z1487,Z2409,Z3603⟩,⟨(R u1 Z814 1),(R (R Z1628 u64 64) u160 160),Z2700,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1111,(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨Z548,Z1228,(R u37 Z2278 37),Z3352⟩,⟨(R u71 Z739 71),(R u90 Z1527 90),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u90 (R u66 Z907 66) 90),Z1658,(R u62 (R u50 Z2764 50) 62),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4001,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R (R Z994 u52 52) u148 148),(R (R Z1817 u67 67) u97 97),Z2821⟩,⟨⟨(R u7 Z340 7),(R Z4126 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2033,(R u57 Z3123 57)⟩,⟨Z605,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2342,Z3443⟩,⟨Z775,(R Z1578 u27 27),(R u50 Z2547 50),Z3854⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z1028,Z1866,Z2862⟩,⟨⟨(R u1 Z395 1),Z4149,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1193,Z2124,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z674 u142 142),(R u90 Z1434 90),Z2385,Z3524⟩,⟨Z798,(R u91 Z1597 91),(R (R Z2642 u113 113) u123 123),Z3931⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4074,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1091,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2902⟩,⟨Z493,Z1213,(R (R Z2219 u105 105) u123 123),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z707 7),(R (R Z1498 u89 89) u125 125),Z2420,Z3610⟩,⟨(R u1 Z825 1),(R (R Z1632 u64 64) u160 160),(R u37 Z2716 37),Z3956⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4106,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1124,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R (R Z569 u44 44) u140 140),Z1233,(R u37 Z2287 37),Z3373⟩,⟨(R u71 Z746 71),(R u90 Z1532 90),Z2465,Z3690⟩,⟨Z924,(R u37 (R u1 Z1678 1) 37),(R u62 Z2768 62),(R Z3977 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4006,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1000,Z1831,Z2832⟩,⟨⟨(R u7 Z344 7),(R Z4132 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),Z2053,(R u62 Z3168 62)⟩,⟨Z628,Z1411,Z2347,Z3470⟩,⟨Z779,Z1582,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4058,(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z1046 u5 5),Z1870,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),(R Z4159 u124 124),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1197,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3257⟩,⟨Z679,Z1449,Z2392,Z3550⟩,⟨Z802,Z1607,Z2679,Z3940⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4079,(R u66 Z284 66),(R u66 Z284 66)⟩,(R Z1101 u150 150),(R u37 Z1909 37),Z2908⟩,⟨(R Z514 u27 27),Z1220,Z2256,Z3319⟩,⟨(R u7 Z716 7),Z1503,Z2435,Z3635⟩,⟨Z865,Z1641,(R u101 Z2742 101),Z3961⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4111 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,(R u37 (R u7 Z1971 7) 37),(R u57 Z3001 57)⟩,⟨Z576,(R u122 (R u90 Z1327 90) 122),(R u101 Z2304 101),Z3385⟩,⟨Z758,Z1540,Z2480,Z3696⟩,⟨Z950,(R u50 Z1729 50),Z2783,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4010,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1016,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2837⟩,⟨⟨(R u71 Z365 71),(R (R Z4137 u106 106) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,Z2057,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z651 u69 69) u73 73),(R u91 (R u90 Z1421 90) 91),Z2359,Z3488⟩,⟨Z787,(R u91 Z1586 91),Z2594,Z3909⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4064,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1058,(R u37 Z1883 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z447,(R Z4166 u124 124),Z447,Z447⟩,Z1201,Z2170,(R Z3262 u123 123)⟩,⟨Z687,(R Z1470 u157 157),Z2401,Z3559⟩,⟨Z807,Z1612,(R (R Z2694 u114 114) u124 124),Z3946⟩⟩,⟨⟨⟨Z289,Z4089,Z289,Z289⟩,Z1107,(R u37 Z1914 37),(R u57 Z2919 57)⟩,⟨(R u91 Z538 91),Z1224,(R (R Z2272 u106 106) u124 124),Z3324⟩,⟨(R u7 Z723 7),(R u62 Z1515 62),Z2450,Z3651⟩,⟨(R (R Z885 u2 2) u26 26),Z1654,(R u62 Z2755 62),Z3968⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57)⟩,⟨Z581,(R u122 (R u90 Z1333 90) 122),Z2329,Z3412⟩,⟨Z765,Z1555,Z2485,Z3753⟩,⟨Z970,Z1765,Z2806,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z991 u148 148),Z1799,Z2813⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4123,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u7 Z1148 7),Z2028,(R u57 Z3116 57)⟩,⟨Z597,(R u91 (R Z1388 u89 89) 91),Z2336,Z3425⟩,⟨Z772,Z1568,(R u57 (R u50 Z2497 50) 57),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1862,Z2855⟩,⟨⟨(R u71 Z370 71),(R Z4144 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z668,(R u91 Z1428 91),(R (R Z2381 u106 106) u126 126),Z3506⟩,⟨Z795,(R u91 Z1592 91),(R Z2620 u179 179),Z3923⟩⟩,⟨⟨⟨Z185,(R Z4070 u106 106),Z185,Z185⟩,Z1081,(R u101 Z1895 101),Z2894⟩,⟨(R u90 Z478 90),Z1209,Z2201,Z3310⟩,⟨Z703,(R Z1494 u89 89),Z2411,Z3604⟩,⟨(R u1 Z817 1),(R (R Z1629 u64 64) u160 160),(R u37 Z2703 37),Z3952⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4103,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1112,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨Z551,Z1229,(R u37 Z2281 37),Z3353⟩,⟨(R u71 Z740 71),Z1528,Z2462,Z3668⟩,⟨Z917,(R u37 (R u1 Z1666 1) 37),(R u50 Z2765 50),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4002,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R (R Z995 u52 52) u148 148),Z1818,Z2824⟩,⟨⟨(R u7 Z341 7),(R Z4127 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),Z2034,(R u57 Z3124 57)⟩,⟨(R Z620 u5 5),(R (R u91 Z1392 91) u123 123),(R u62 Z2343 62),Z3446⟩,⟨Z776,(R Z1579 u27 27),(R u50 Z2548 50),Z3866⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z1032,Z1867,Z2863⟩,⟨⟨(R u1 Z398 1),(R Z4150 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1194,Z2126,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z675 u142 142),Z1437,Z2386,Z3525⟩,⟨Z799,(R u91 Z1598 91),(R Z2643 u113 113),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z247,Z4075,Z247,Z247⟩,(R Z1097 u150 150),(R u37 Z1906 37),Z2903⟩,⟨Z494,Z1215,(R (R Z2220 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u7 Z710 7),(R (R Z1499 u89 89) u125 125),Z2430,Z3611⟩,⟨(R u1 Z830 1),Z1634,(R Z2722 u181 181),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4107,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1125,Z1957,(R u57 Z2928 57)⟩,⟨(R (R Z570 u44 44) u140 140),(R u57 Z1253 57),(R u37 Z2290 37),Z3380⟩,⟨(R u71 Z748 71),Z1534,Z2471,Z3691⟩,⟨(R Z938 u27 27),Z1712,(R u62 (R u50 Z2770 50) 62),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4007,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1002,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2833⟩,⟨⟨(R u71 Z362 71),(R Z4133 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2054,(R u62 Z3178 62)⟩,⟨Z635,Z1412,(R u62 Z2348 62),Z3472⟩,⟨Z780,Z1583,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4060,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1049 u5 5),(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,Z1198,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z680,Z1450,Z2394,Z3551⟩,⟨Z803,Z1608,Z2680,Z3941⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4082,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1103,(R u37 Z1910 37),Z2909⟩,⟨(R Z519 u27 27),Z1221,Z2258,Z3321⟩,⟨(R u7 Z719 7),(R u62 Z1504 62),Z2437,Z3644⟩,⟨(R u50 Z868 50),Z1642,(R (R Z2748 u113 113) u125 125),Z3964⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R u57 Z3002 57)⟩,⟨Z577,(R u90 Z1328 90),(R u101 Z2311 101),Z3386⟩,⟨Z761,(R u90 Z1543 90),Z2482,Z3699⟩,⟨(R u91 Z952 91),(R Z1734 u2 2),Z2795,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4012,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1017,Z1852,Z2839⟩,⟨⟨(R u71 Z366 71),(R Z4139 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R u57 Z2067 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z652,(R u91 (R u90 Z1422 90) 91),Z2370,Z3491⟩,⟨Z788,Z1588,(R (R Z2615 u52 52) u179 179),Z3911⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4065,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),Z2887⟩,⟨Z453,Z1202,(R (R Z2191 u44 44) u171 171),(R (R Z3263 u123 123) u125 125)⟩,⟨Z699,(R Z1471 u157 157),Z2404,Z3599⟩,⟨Z808,Z1614,(R (R Z2695 u114 114) u124 124),Z3948⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4093,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1108,(R u101 Z1932 101),(R u57 Z2920 57)⟩,⟨(R (R Z541 u67 67) u73 73),Z1225,(R (R Z2273 u106 106) u124 124),Z3327⟩,⟨(R u7 Z725 7),(R u62 Z1516 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u90 Z901 90),Z1655,(R u62 (R u50 Z2758 50) 62),Z3969⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4117,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z591,(R u122 (R u90 Z1334 90) 122),Z2330,Z3415⟩,⟨Z768,Z1556,Z2486,Z3754⟩,⟨Z971,Z1773,Z2807,(R Z3990 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z992 u52 52) u148 148),(R (R Z1813 u67 67) u97 97),Z2815⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,(R u7 Z1149 7),Z2029,(R u57 Z3117 57)⟩,⟨Z598,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u62 Z2339 62),Z3427⟩,⟨Z773,Z1569,(R u57 Z2499 57),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z1864,Z2858⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,Z1189,Z2086,(R (R Z3233 u64 64) u191 191)⟩,⟨Z671,(R u90 Z1431 90),Z2382,Z3519⟩,⟨Z796,Z1594,Z2639,Z3925⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,Z1087,(R u101 Z1896 101),Z2895⟩,⟨(R u90 (R u66 Z480 66) 90),Z1210,(R (R Z2217 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨Z704,(R (R Z1495 u89 89) u125 125),Z2414,Z3608⟩,⟨(R u1 Z819 1),(R (R Z1630 u64 64) u160 160),(R u37 Z2710 37),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1114,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z557,Z1231,(R u37 Z2284 37),Z3359⟩,⟨(R u71 Z742 71),Z1529,Z2463,Z3670⟩,⟨Z918,(R u37 (R u1 Z1672 1) 37),(R u50 Z2766 50),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4003,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R (R Z996 u52 52) u148 148),Z1819,Z2829⟩,⟨⟨(R u7 Z342 7),Z4130,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),Z2035,(R u62 Z3166 62)⟩,⟨(R Z621 u5 5),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u62 Z2345 62),Z3449⟩,⟨Z777,(R u91 Z1580 91),(R u50 Z2551 50),Z3868⟩⟩,⟨⟨⟨Z160,(R Z4056 u106 106),Z160,Z160⟩,Z1034,Z1868,Z2869⟩,⟨⟨(R u1 Z401 1),Z4152,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1195,Z2135,Z3245⟩,⟨(R Z676 u142 142),Z1447,Z2388,Z3545⟩,⟨Z800,Z1603,(R (R Z2644 u113 113) u123 123),Z3937⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z4076 u124 124),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R Z1099 u150 150),(R u37 Z1907 37),Z2906⟩,⟨Z497,Z1217,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨(R u7 Z713 7),Z1500,Z2432,Z3613⟩,⟨(R Z833 u145 145),Z1636,(R u101 Z2729 101),Z3959⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4109,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1126,Z1958,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z571 u44 44) u140 140),(R u57 Z1254 57),(R u37 Z2291 37),Z3382⟩,⟨(R u71 Z749 71),(R u90 Z1537 90),Z2473,Z3692⟩,⟨(R Z943 u27 27),(R u50 Z1724 50),(R u62 (R u50 Z2771 50) 62),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4008 u106 106),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1003,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2834⟩,⟨⟨(R u71 Z363 71),(R Z4135 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2055,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z641,Z1413,(R u62 Z2349 62),Z3473⟩,⟨Z782,(R u91 Z1584 91),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4061,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1051,(R u37 Z1879 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z441,(R Z4162 u124 124),Z441,Z441⟩,Z1199,(R (R Z2142 u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨Z682,Z1452,Z2395,Z3555⟩,⟨Z804,Z1609,Z2683,Z3944⟩⟩,⟨⟨⟨Z287,(R Z4085 u106 106),Z287,Z287⟩,Z1105,(R u37 Z1911 37),Z2910⟩,⟨(R u91 Z525 91),Z1222,Z2267,Z3322⟩,⟨(R u7 Z720 7),(R u62 Z1509 62),Z2439,Z3645⟩,⟨(R u50 Z871 50),Z1647,Z2753,Z3965⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4114 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57)⟩,⟨Z579,(R u122 (R u90 Z1329 90) 122),(R u101 Z2317 101),Z3388⟩,⟨Z762,(R Z1550 u126 126),Z2483,Z3746⟩,⟨(R u91 Z961 91),(R u66 Z1751 66),(R (R Z2800 u114 114) u126 126),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4013,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1018,Z1853,Z2841⟩,⟨⟨(R u71 Z367 71),Z4140,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1183,(R u57 Z2070 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z659,(R u91 (R u90 Z1423 90) 91),(R (R Z2376 u106 106) u126 126),Z3500⟩,⟨Z790,Z1589,(R (R Z2616 u52 52) u179 179),Z3915⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4067,(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1889 101),Z2888⟩,⟨(R (R Z461 u2 2) u26 26),Z1203,(R (R Z2193 u44 44) u171 171),Z3298⟩,⟨Z700,(R Z1472 u157 157),Z2406,Z3601⟩,⟨Z809,Z1620,(R (R Z2697 u114 114) u124 124),Z3949⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4095,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1109,(R u101 Z1933 101),(R u57 Z2921 57)⟩,⟨Z546,Z1226,(R (R Z2275 u106 106) u124 124),Z3328⟩,⟨(R u71 Z733 71),(R u62 Z1520 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u66 Z902 66),Z1656,(R u50 Z2760 50),Z3970⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z593,(R u90 (R Z1335 u89 89) 90),(R u62 Z2332 62),Z3417⟩,⟨Z769,Z1557,Z2487,Z3756⟩,⟨Z973,Z1787,Z2808,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3998,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z993 u52 52) u148 148),(R (R Z1814 u67 67) u97 97),Z2817⟩,⟨⟨(R u7 Z339 7),Z4125,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2031,(R u57 Z3118 57)⟩,⟨Z599,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u62 Z2341 62),Z3430⟩,⟨Z774,(R Z1574 u27 27),(R u57 Z2503 57),Z3825⟩⟩,⟨⟨⟨Z141,Z4053,Z141,Z141⟩,Z1025,Z1865,Z2859⟩,⟨⟨(R u1 Z389 1),Z4148,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1191,Z2122,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z673 u142 142),(R u90 Z1432 90),Z2383,Z3522⟩,⟨Z797,Z1595,(R (R Z2641 u113 113) u123 123),Z3929⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,Z1089,(R u101 Z1901 101),Z2896⟩,⟨(R u90 (R u66 Z483 66) 90),Z1212,(R Z2218 u105 105),(R (R Z3312 u124 124) u126 126)⟩,⟨Z705,(R (R Z1496 u89 89) u125 125),Z2418,Z3609⟩,⟨(R u1 Z823 1),(R (R Z1631 u64 64) u160 160),(R u37 Z2712 37),Z3955⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4105 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1123,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R (R Z568 u44 44) u140 140),Z1232,(R u37 Z2285 37),Z3372⟩,⟨(R u71 Z745 71),(R u90 Z1531 90),Z2464,Z3689⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u62 Z2767 62),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4005,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z999,Z1822,Z2830⟩,⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2051,(R u62 Z3167 62)⟩,⟨(R Z625 u5 5),Z1394,(R u62 Z2346 62),Z3469⟩,⟨Z778,Z1581,(R u50 Z2560 50),Z3895⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R Z1044 u5 5),Z1869,Z2875⟩,⟨⟨(R u1 Z402 1),Z4158,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3247⟩,⟨(R Z678 u142 142),Z1448,Z2389,Z3546⟩,⟨Z801,Z1606,(R (R Z2646 u113 113) u123 123),Z3939⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4078,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R Z1100 u150 150),(R u37 Z1908 37),Z2907⟩,⟨Z500,Z1219,Z2254,Z3318⟩,⟨(R u7 Z714 7),Z1502,Z2434,Z3632⟩,⟨Z864,Z1639,(R u101 Z2736 101),Z3960⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4110,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),(R u57 Z3000 57)⟩,⟨(R (R Z572 u44 44) u140 140),(R (R Z1256 u26 26) u27 27),(R Z2299 u173 173),Z3384⟩,⟨(R u71 Z751 71),(R u90 Z1538 90),Z2477,Z3694⟩,⟨(R u91 Z948 91),(R u50 Z1726 50),(R u62 Z2773 62),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4009,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1006,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2836⟩,⟨⟨(R u71 Z364 71),(R Z4136 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2056,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z647 u69 69) u73 73),Z1414,Z2351,Z3475⟩,⟨Z785,(R u91 Z1585 91),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z4062 u124 124),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1053,(R u37 Z1880 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z444,Z4164,Z444,Z444⟩,Z1200,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125)⟩,⟨Z685,(R Z1469 u157 157),Z2398,Z3557⟩,⟨Z806,Z1611,Z2692,Z3945⟩⟩,⟨⟨⟨Z288,Z4087,Z288,Z288⟩,Z1106,(R u37 Z1913 37),Z2911⟩,⟨(R u91 Z529 91),Z1223,(R (R Z2270 u106 106) u124 124),Z3323⟩,⟨(R u7 Z722 7),(R u62 Z1510 62),Z2444,Z3647⟩,⟨(R u50 Z877 50),Z1653,(R u50 Z2754 50),Z3966⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4115 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z3011 57)⟩,⟨Z580,(R u122 (R u90 Z1332 90) 122),(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨Z764,Z1553,Z2484,Z3752⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z1759 u97 97) u106 106) u114 114),(R (R Z2804 u114 114) u126 126),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,Z1858,Z2843⟩,⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R u57 Z2074 57),Z3211⟩,⟨Z661,(R u91 Z1425 91),(R (R Z2378 u106 106) u126 126),Z3501⟩,⟨Z791,(R u91 Z1590 91),(R (R Z2618 u52 52) u179 179),Z3918⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4068,(R u66 Z183 66),(R u66 Z183 66)⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1891 101),Z2890⟩,⟨(R (R Z465 u2 2) u26 26),Z1205,(R (R Z2194 u44 44) u171 171),Z3299⟩,⟨Z701,(R Z1473 u157 157),Z2408,Z3602⟩,⟨Z810,(R Z1627 u160 160),(R (R Z2699 u114 114) u124 124),Z3950⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z4097 u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1110,(R u101 Z1934 101),(R u57 Z2922 57)⟩,⟨Z547,Z1227,Z2276,Z3351⟩,⟨(R u71 Z736 71),(R Z1521 u26 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u90 (R u66 Z904 66) 90),Z1657,(R u62 Z2762 62),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),Z2011,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z595,(R u91 Z1372 91),Z2333,Z3420⟩,⟨Z770,Z1562,(R u57 (R u50 Z2490 50) 57),Z3757⟩,⟨Z976,Z1788,Z2810,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296181 ok2296181)
