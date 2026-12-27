import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980582625) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 126456051843126) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 53332555767885)) (node (node (lf 24740957921293) (lf 3457315) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540153895) (lf 16913399932) (lf 56628540153895) (lf 56628540153895)) (lf 127008023060679) (lf 13134568226422340206660)) (node (node (lf 15944596496389) (lf 3424597) (lf 15944596496389) (lf 15944596496389)) (lf 15906218125) (lf 8707854109071898083468) (lf 7449960547)) (node (node (lf 84628054252200188107210772) (lf 1572871) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 169328549208084) (lf 119311441649815) (lf 811059))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 14362869846) (lf 106113677910169) (lf 106113677910169)) (lf 864796144299262110) (lf 139103053717661)) (node (node (lf 1433745) (lf 3375413) (lf 1433745) (lf 1433745)) (lf 8486285992611741450374) (lf 99135754527523827993837576) (lf 61029808136231)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 132506252353737) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (lf 105015642841255) (lf 48933972287513) (lf 974935))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 1400995) (lf 123158724870216) (lf 1400995) (lf 1400995)) (lf 1859779) (lf 1843297)) (node (node (lf 10805715085) (lf 3211583) (lf 10805715085) (lf 10805715085)) (lf 15637749927) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 47830433718291) (lf 3309933) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 14698602707) (lf 9298240007368016167116)) (node (node (lf 18143888236565) (lf 138548935098396) (lf 18143888236565) (lf 18143888236565)) (lf 11585104749883086422042) (lf 119311307448473) (lf 2056315))) (node (node (node (lf 92918464454789) (lf 3424537) (lf 92918464454789) (lf 92918464454789)) (node (lf 15369314437) (lf 126458199326806) (lf 15369314437) (lf 15369314437)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (lf 129205167055019) (lf 5436448837) (lf 132506789388489)) (node (node (lf 118209782145171) (lf 3391869) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 121510599237829) (lf 16175194349)) (node (node (lf 8117414157133615890572) (lf 16107536428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 14967087323) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 16712081633) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 12886425658) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 53332555702301)) (node (node (lf 9887797121270329483268) (lf 3408169) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 88858040197222780681601030) (lf 1646665) (lf 1603340847951945796)) (node (node (lf 46730922074117) (lf 3359063) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 909391) (lf 15906726115)) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 9076770979996205891734) (lf 2023651))) (node (node (node (lf 1122437) (lf 3391749) (lf 1122437) (lf 1122437)) (node (lf 123708011454621) (lf 1966272) (lf 123708011454621) (lf 123708011454621)) (lf 12953575585) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (lf 31338833174537) (lf 110514274869385) (lf 108203214782563847118569510)) (node (node (lf 99516071190661) (lf 3391845) (lf 99516071190661) (lf 99516071190661)) (lf 26941189365801) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 87421711769747) (lf 16107372568) (lf 87421711769747) (lf 87421711769747)) (lf 1107989974220161190) (lf 136903762043093) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 1966159) (lf 15235080355) (lf 15235080355)) (lf 42336097181701) (lf 53332689952801)) (node (node (lf 14026940553) (lf 3178821) (lf 14026940553) (lf 14026940553)) (lf 25841543503907) (lf 876621) (lf 1621353597059760200)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 88521223397525) (lf 13087604776) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 136904298930329) (lf 8389615675))) (node (node (node (lf 110512261111941) (lf 3195163) (lf 110512261111941) (lf 110512261111941)) (node (lf 15369412741) (lf 125359358771296) (lf 15369412741) (lf 15369412741)) (lf 125907571875973) (lf 106993846205060452603936802)) (node (node (lf 10403111059) (lf 3293515) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 7315628109) (lf 128108474212521)) (node (node (lf 7896026205551422750854) (lf 3506557) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 990910679573217476) (lf 16175194289)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 103916399599773) (lf 14967070931) (lf 1711436586065690716)))) (node (node (node (node (lf 1335431) (lf 138555110064352) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 16644522042) (lf 53328528793625) (lf 53328528793625)) (lf 11732412989545260630046) (lf 68725718491165)) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774371) (lf 57729796874311) (lf 15906709733)) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 1958095) (lf 16040943787)) (node (node (lf 88520954912905) (lf 2031623) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 53332287348821) (lf 2056403))) (node (node (node (lf 13221601413) (lf 3490053) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 14228676692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305052832) (lf 53332690001951)) (node (node (lf 2214731785) (lf 3424567) (lf 2214731785) (lf 2214731785)) (lf 57728185999369) (lf 128106595147913) (lf 127008828350631)) (node (node (lf 117108525670533) (lf 3539301) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 6107603027) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 102265050841116) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 123709622509721) (lf 16577781975))) (node (node (node (lf 40134925950981) (lf 3178773) (lf 40134925950981) (lf 40134925950981)) (node (lf 12148121763) (lf 16913129596) (lf 12148121763) (lf 12148121763)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 7674638256168252833928) (lf 3227975) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 1679555) (lf 128108608659625)) (node (node (lf 84023517546408279781031942) (lf 3359091) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855301943827497287824) (lf 12544200349672429731908) (lf 13503516619794991923246)) (node (node (lf 121506572230805) (lf 125355600674856) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029098) (lf 9150593986187843240088) (lf 8255266875))) (node (node (node (lf 110512261243017) (lf 3326235) (lf 110512261243017) (lf 110512261243017)) (node (lf 1026919682362589316) (lf 126459138850916) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 7822338331541218279556) (lf 15772475619)) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1351139264859291660) (lf 14832771277) (lf 136904835670185)) (node (node (lf 31338296188951) (lf 3408255) (lf 31338296188951) (lf 31338296188951)) (lf 12282388627) (lf 990910679573102740) (lf 1007735)) (node (node (lf 6375596059) (lf 16107601972) (lf 6375596059) (lf 6375596059)) (lf 106115557073053) (lf 16846119067) (lf 7449862207)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528744465) (lf 13423345736) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 121510733455517)) (node (node (lf 918828891648401540) (lf 3457325) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 57730333745221) (lf 1892455)) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 53331750363153) (lf 68726792478821)) (node (node (lf 972865490711134344) (lf 100065759117336) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730989123407855638) (lf 53332287348761) (lf 1728691))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 2031683) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 1008928926708973774)) (node (node (lf 5436088337) (lf 3359035) (lf 5436088337) (lf 5436088337)) (lf 10920940896786378440712) (lf 128106595131529) (lf 9076843046387410583718)) (node (node (lf 7822230218758660702340) (lf 3506535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607919) (lf 102157552558725185994768402) (lf 132507057627309)) (node (node (lf 981871590655615122) (lf 123155772080156) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 123709622493385) (lf 16712130793))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611218053) (lf 16644735060) (lf 11611218053) (lf 11611218053)) (lf 97926090784102505085681668) (lf 15101272225)) (node (node (lf 5570207763) (lf 3424585) (lf 5570207763) (lf 5570207763)) (lf 102816082665643) (lf 1925315) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 12544200349672429617172) (lf 1080995317913796814)) (node (node (lf 8117288054694580748428) (lf 12886310956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227823600260169882) (lf 6241869907) (lf 16980598971))) (node (node (node (lf 7379454317793297612932) (lf 3522847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 30239321546787) (lf 16108011622) (lf 30239321546787) (lf 30239321546787)) (lf 56630687899719) (lf 1876069)) (node (node (lf 46730922074131) (lf 3277139) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577771) (lf 13758931085) (lf 1925227)) (node (node (lf 48932092846101) (lf 3539327) (lf 48932092846101) (lf 48932092846101)) (lf 169328549208114) (lf 103367511432038939215151126) (lf 1007715)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 68725987057755) (lf 1720442135247568958))))) (node (node (node (node (node (lf 286739) (lf 16980582593) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 16107618358) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 68725987057749)) (node (node (lf 42334217707533) (lf 3211559) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239724199971) (lf 16913465468) (lf 30239724199971) (lf 30239724199971)) (lf 7896134315035445444742) (lf 1603340847951945826)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486540) (lf 663631) (lf 7449960491)) (node (node (lf 84628054252196339615170568) (lf 1572999) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12148170901) (lf 9076798002144061571270) (lf 679987))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 15033958496) (lf 88521223381137) (lf 88521223381137)) (lf 864796144030826654) (lf 139103053652125)) (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (lf 8486322024707295297670) (lf 99135754527527676485877768) (lf 108203214782563847118798918)) (node (node (lf 86321931657349) (lf 3539297) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 123709085524113) (lf 59930162339885)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 53332287234073) (lf 974903))) (node (node (node (lf 1237127) (lf 3162383) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 126457259802696) (lf 1466531) (lf 1466531)) (lf 1613893) (lf 53332690051161)) (node (node (lf 14026940557) (lf 3277119) (lf 14026940557) (lf 14026940557)) (lf 15637749897) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 14430134419) (lf 9298240007368016167084)) (node (node (lf 15944730714125) (lf 94569274638376) (lf 15944730714125) (lf 15944730714125)) (lf 94905178124557991190806554) (lf 136903762026649) (lf 1024123))) (node (node (node (lf 110510650499205) (lf 3490073) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148121733) (lf 16107880534) (lf 12148121733) (lf 12148121733)) (lf 112713432342661) (lf 7181475939)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (lf 129205167022243) (lf 6241787981) (lf 132506789388457)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 1302559) (lf 16644407340) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 14832853203) (lf 1711436586065690716)))) (node (node (node (node (lf 1335429) (lf 16712081601) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 68725987057693)) (node (node (lf 9887797121271134814221) (lf 3457321) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 88859811084653856798556166) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 1712335) (lf 16846266603)) (node (node (lf 84122774184073) (lf 14362402902) (lf 84122774184073) (lf 84122774184073)) (lf 34638441930775) (lf 9076798002144061472918) (lf 2023635))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 2031808) (lf 106113677861009) (lf 106113677861009)) (lf 12953559217) (lf 53332690034775)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (lf 57728185999399) (lf 119311039013063) (lf 108203214782563297027211302)) (node (node (lf 117108257235077) (lf 3424613) (lf 117108257235077) (lf 117108257235077)) (lf 26941055115281) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 16644243480) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161174) (lf 119311441764505) (lf 16712130791))) (node (node (node (lf 40133315338245) (lf 3293455) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611218083) (lf 1966287) (lf 11611218083) (lf 11611218083)) (lf 55531042054213) (lf 53332555735073)) (node (node (lf 11879587985) (lf 3227973) (lf 11879587985) (lf 11879587985)) (lf 32438747504683) (lf 876611) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 3309935) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 48933972369477) (lf 1957999)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 102816351084699) (lf 136903761928345) (lf 1007723))) (node (node (node (lf 92919001391241) (lf 3244315) (lf 92919001391241) (lf 92919001391241)) (node (lf 810742502202294404) (lf 126458870415456) (lf 810742502202294404) (lf 810742502202294404)) (lf 125908377247941) (lf 15504023779)) (node (node (lf 12013723795) (lf 3342667) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 7315496973) (lf 136905372803273)) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 990910679573217428) (lf 16175177937)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 16846151899) (lf 208915598770268)))) (node (node (node (node (lf 1335443) (lf 138554573062336) (lf 1335443) (lf 1335443)) (node (lf 18143888220177) (lf 138550948364346) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405495) (lf 123709890978005)) (node (node (lf 112711552868493) (lf 3244331) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 44535120453641) (lf 15638241477)) (node (node (lf 46732801122309) (lf 3539287) (lf 46732801122309) (lf 46732801122309)) (lf 11879702695) (lf 1712209) (lf 16846250155)) (node (node (lf 720660063086346376) (lf 2031751) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 48934106603593) (lf 2056371))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 8265006124671624773776) (lf 14362894422) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 565315) (lf 6510338079)) (node (node (lf 3288473609) (lf 3473719) (lf 3288473609) (lf 3288473609)) (lf 10920724719606218145800) (lf 114912455598217) (lf 9076870068535266394310)) (node (node (lf 117110136348821) (lf 3359079) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 5704933395) (lf 139104396091621)) (node (node (lf 120409073885339) (lf 12886179868) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 136903762043081) (lf 16577781943))) (node (node (node (lf 22541666230281) (lf 3227925) (lf 22541666230281) (lf 22541666230281)) (node (lf 15369347235) (lf 117661971955796) (lf 15369347235) (lf 15369347235)) (lf 46734412128261) (lf 12986944728738332016672)) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 1794253) (lf 136905372803303)) (node (node (lf 87421443301523) (lf 3391859) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 12544200349672429731860) (lf 132507192090855)) (node (node (lf 121506572230797) (lf 16107503656) (lf 121506572230797) (lf 121506572230797)) (lf 9224227824150620029082) (lf 9150593986187843141784) (lf 8255135803))) (node (node (node (lf 6198790635083801870468) (lf 3375389) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1026919682631024772) (lf 16107995236) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 8412634141899923931268) (lf 15504007331)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 1351139265060642828) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 31337759301641) (lf 3441023) (lf 31337759301641) (lf 31337759301641)) (lf 12550824099) (lf 1761367) (lf 974947)) (node (node (lf 4228112407) (lf 16644472884) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 9224371956933029675162) (lf 1720442135784570974)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 10625473221738958618640) (lf 1572943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691372703) (lf 123709890928797)) (node (node (lf 918828892453707908) (lf 3522861) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875298467) (lf 48933703852041) (lf 61029942616135)) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 12396576851988690042896) (lf 59930565189677)) (node (node (lf 972865490711117960) (lf 12886147096) (lf 972865490711117960) (lf 972865490711117960)) (lf 93696104703966975552176150) (lf 48934106505241) (lf 1126035161941164210))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 2031811) (lf 6644097059) (lf 6644097059)) (lf 1614019) (lf 1008928926708908190)) (node (node (lf 5436219409) (lf 3391803) (lf 5436219409) (lf 5436219409)) (lf 10920940896786848227336) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 7822230220957683957892) (lf 3178857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766697) (lf 14430150867) (lf 139104127590605)) (node (node (lf 981886983952629915) (lf 126454307012636) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 136904298930389) (lf 16712130777))) (node (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347241) (lf 138552693194836) (lf 15369347241) (lf 15369347241)) (lf 97926681079912863791333380) (lf 15101206689)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 1925339) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 119311307530437) (lf 1080995317913600174)) (node (node (lf 8117414157133615939732) (lf 13087637548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 6376087635) (lf 16846250171))) (node (node (node (lf 1155085) (lf 3178785) (lf 1155085) (lf 1155085)) (node (lf 56627600613411) (lf 16644882534) (lf 56627600613411) (lf 56627600613411)) (lf 98530627489893313900199942) (lf 59930430972003)) (node (node (lf 29139004465171) (lf 3342675) (lf 29139004465171) (lf 29139004465171)) (lf 12684992683) (lf 15906611405) (lf 7449976939)) (node (node (lf 31338296188937) (lf 10200743943) (lf 31338296188937) (lf 31338296188937)) (lf 1387139475112869908) (lf 103367511405016791359471638) (lf 1007699)) (node (node (lf 10805829783) (lf 117659958689846) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401632412) (lf 53332555816989) (lf 1720439936224313406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980517057) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12819095703) (lf 16644489270) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 53332555767837)) (node (node (lf 24740957888517) (lf 3326247) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137507) (lf 8486430125394151096454) (lf 1603338648727339076)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 647239) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107210760) (lf 1597575) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058197) (lf 8191327264458147414166) (lf 13651140118577370775602))) (node (node (node (lf 9592613174099549683717) (lf 3326211) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 106113677893785) (lf 15302393956) (lf 106113677893785) (lf 106113677893785)) (lf 12953575613) (lf 9298167940976811344076)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 99135754527527676485861384) (lf 108203214782563847118798886)) (node (node (lf 99516339658901) (lf 3309923) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 132505178546321) (lf 68726792233005)) (node (node (lf 10404368998033204142098) (lf 125354526933016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322663) (lf 123709622509781) (lf 7986798679))) (node (node (node (lf 1368199) (lf 3211535) (lf 1368199) (lf 1368199)) (node (lf 1859747) (lf 16107765832) (lf 1859747) (lf 1859747)) (lf 46734412161093) (lf 53332690051153)) (node (node (lf 10805715081) (lf 3350935) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957384) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 47830836387863) (lf 3211631) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 10478164982626875818004) (lf 98967321215016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 138001528627387) (lf 136904298930377) (lf 8389615723))) (node (node (node (lf 92919001325701) (lf 3522841) (lf 92919001325701) (lf 92919001325701)) (node (lf 15369412781) (lf 16644751446) (lf 15369412781) (lf 15369412781)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 12013707411) (lf 3244363) (lf 12013707411) (lf 12013707411)) (lf 1053937981860438178) (lf 7315497029) (lf 136904835899593)) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 119311307415701) (lf 16175194345)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 16846135515) (lf 208915598884972)))) (node (node (node (node (lf 1597573) (lf 16711950529) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 68725718556749)) (node (node (lf 86321394720901) (lf 3506473) (lf 86321394720901) (lf 86321394720901)) (lf 96218610196643) (lf 57729259987013) (lf 15906676963)) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (lf 7449468971) (lf 1695943) (lf 15906726059)) (node (node (lf 88520954929289) (lf 1966087) (lf 88520954929289) (lf 88520954929289)) (lf 34638307680295) (lf 9076798001593970114710) (lf 2023603))) (node (node (node (lf 10000375941) (lf 3457285) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 16913006716) (lf 123705863905425) (lf 123705863905425)) (lf 12953559201) (lf 6510338139)) (node (node (lf 1140957193) (lf 3359031) (lf 1140957193) (lf 1140957193)) (lf 57727112241161) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (lf 1369121227842879528) (lf 1728595) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 1107986125593821334) (lf 123709622509769) (lf 16712130775))) (node (node (node (lf 22541666164741) (lf 3326223) (lf 22541666164741) (lf 22541666164741)) (node (lf 12148088995) (lf 2031695) (lf 12148088995) (lf 12148088995)) (lf 46734143692805) (lf 12986944728738600517712)) (node (node (lf 14027071633) (lf 3162439) (lf 14027071633) (lf 14027071633)) (lf 32438613270563) (lf 876635) (lf 136904835916005)) (node (node (lf 84022336846697872777953286) (lf 3342703) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607889) (lf 51132995624981) (lf 7449960551)) (node (node (lf 121506840682651) (lf 117659019165736) (lf 121506840682651) (lf 121506840682651)) (lf 138001260044443) (lf 9150593986187843240136) (lf 1007707))) (node (node (node (lf 110511187435657) (lf 3277083) (lf 110511187435657) (lf 110511187435657)) (node (lf 1026919682631073954) (lf 16107962464) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 117111747289221) (lf 15772459235)) (node (node (lf 14161207443) (lf 3457357) (lf 14161207443) (lf 14161207443)) (lf 59926672416811) (lf 100344827939109294114897932) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3359103) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 972894631594852500) (lf 16174948529)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 14967070875) (lf 1139548160517701820)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 1572931) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405487) (lf 123709890977949)) (node (node (lf 95118293049477) (lf 3309867) (lf 95118293049477) (lf 95118293049477)) (lf 127005338443943) (lf 57729796874309) (lf 15906676933)) (node (node (lf 83418980732527781374738436) (lf 3359067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 53331750395977) (lf 9224444023324234498218)) (node (node (lf 972865490711134356) (lf 16912539772) (lf 972865490711134356) (lf 972865490711134356)) (lf 93694038668630720082395158) (lf 48934106603545) (lf 1859795))) (node (node (node (lf 13221666949) (lf 3522821) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 1966147) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 581699) (lf 123710025195735)) (node (node (lf 5435957257) (lf 3506487) (lf 5435957257) (lf 5435957257)) (lf 10920940896786848227366) (lf 128107668906181) (lf 9076870068535266394278)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 6107619411) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 116558702215196) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 119311441666201) (lf 16577650871))) (node (node (node (lf 40133852274697) (lf 3211543) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412771) (lf 126458065109076) (lf 15369412771) (lf 15369412771)) (lf 55530505150469) (lf 12986944727638820388896)) (node (node (lf 1543675923) (lf 3375433) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 1925325) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 12544182333624451366932) (lf 132507192058031)) (node (node (lf 121508719763613) (lf 16644374568) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150619963546) (lf 9150593986187708924056) (lf 16980599019))) (node (node (node (lf 7379382255801213173892) (lf 3490077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1026919682631073924) (lf 16644866148) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 15944596496403) (lf 3195219) (lf 15944596496403) (lf 15944596496403)) (lf 11879686315) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 31338296188949) (lf 3473791) (lf 31338296188949) (lf 31338296188949)) (lf 12550824083) (lf 48934106587159) (lf 974931)) (node (node (lf 6375596055) (lf 138550545711156) (lf 6375596055) (lf 6375596055)) (lf 103915996946589) (lf 1810525) (lf 1720442135784570942)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 1695936) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309487) (lf 139103053717709)) (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875364007) (lf 99135754527527676485877828) (lf 61029942616103)) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 1269787) (lf 10201096216) (lf 1269787) (lf 1269787)) (lf 93696104730989123407757334) (lf 53332287332425) (lf 2023543))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 10699552943005631823907) (lf 16913031292) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1630403) (lf 1008928926440472734)) (node (node (lf 82209907429036952849055752) (lf 3440955) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879653543) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 14698586323) (lf 130307497500845)) (node (node (lf 981886983952621714) (lf 16107405340) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957909034) (lf 123709622493337) (lf 16712016089))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12148088965) (lf 123159664394326) (lf 12148088965) (lf 12148088965)) (lf 97926681115943859833552900) (lf 8302034753247350751392)) (node (node (lf 5570224147) (lf 3490121) (lf 5570224147) (lf 5570224147)) (lf 129205167038635) (lf 1053962173398220994) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 121510330785989) (lf 1080995317645164718)) (node (node (lf 8117414157133615939724) (lf 123156845821996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 6376087579) (lf 16846119099))) (node (node (node (lf 15944059559941) (lf 3359011) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239724216359) (lf 138553901154406) (lf 30239724216359) (lf 30239724216359)) (lf 98531217785703672605851654) (lf 57731139264581)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (lf 15906218155) (lf 14832738445) (lf 7315742819)) (node (node (lf 84626873552489231146975240) (lf 11275395112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139475112869908) (lf 103367511432038939215052822) (lf 1007667)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 9298010295745849426076) (lf 68725718605909) (lf 14093861976347205419070))))) (node (node (node (node (node (lf 1106053) (lf 16980385985) (lf 1106053) (lf 1106053)) (node (lf 14966579351) (lf 138550679928886) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 68725987057741)) (node (node (lf 42334217805837) (lf 3375401) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 8486466157489704943750) (lf 1603340847750594628)) (node (node (lf 29138736029701) (lf 3539285) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 778319) (lf 16040960235)) (node (node (lf 84628054252200188107194376) (lf 1695879) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103366241173652) (lf 9076798002144061571222) (lf 2056439))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 15436611686) (lf 106113677893777) (lf 106113677893777)) (lf 12953575601) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (lf 57727649128487) (lf 114912455614661) (lf 108203214755541699262988326)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 8855446076609906966728) (lf 13429720636300764741676)) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855784546461073558) (lf 119311441764553) (lf 7986798647))) (node (node (node (lf 1630343) (lf 3244303) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 16644636744) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 53332690051105)) (node (node (lf 11879456905) (lf 3547567) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 745549) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 3244399) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 8043744303020015894674) (lf 9298226494919463764140)) (node (node (lf 10478164982626875768844) (lf 12886278184) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015911211163) (lf 123709622395033) (lf 8389615707))) (node (node (node (lf 110511187370117) (lf 3162395) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369347205) (lf 138552827412566) (lf 15369347205) (lf 15369347205)) (lf 117111478853765) (lf 6913024035)) (node (node (lf 14161191059) (lf 3260747) (lf 14161191059) (lf 14161191059)) (lf 1053944578930204834) (lf 5167947789) (lf 136904835899561)) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 121510330671253) (lf 16175194321)) (node (node (lf 2214846487) (lf 12886376500) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 14832853147) (lf 208915598884956)))) (node (node (node (node (lf 1204359) (lf 16175079617) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 16107651130) (lf 53328528793629) (lf 53328528793629)) (lf 4228309023) (lf 68725718556701)) (node (node (lf 95117487743109) (lf 3522857) (lf 95117487743109) (lf 95117487743109)) (lf 100616656707747) (lf 40136939708425) (lf 15369789637)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (lf 7449468967) (lf 1827023) (lf 16846282987)) (node (node (lf 119307280507017) (lf 1966215) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680279) (lf 1777753) (lf 2056419))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 123708011454617) (lf 14227767363) (lf 123708011454617) (lf 123708011454617)) (lf 12953460897) (lf 6510338135)) (node (node (lf 5435957261) (lf 3408183) (lf 5435957261) (lf 5435957261)) (lf 57728186064937) (lf 119310502125705) (lf 131407143526599)) (node (node (lf 99516339626117) (lf 3506533) (lf 99516339626117) (lf 99516339626117)) (lf 1369121227842879504) (lf 5839167571) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (lf 1107989974220062870) (lf 136904298930391) (lf 16712130743))) (node (node (node (lf 40133852209157) (lf 3490065) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369314467) (lf 2031823) (lf 15369314467) (lf 15369314467)) (lf 55530236715013) (lf 12986944728738600517664)) (node (node (lf 14027202705) (lf 3211591) (lf 14027202705) (lf 14027202705)) (lf 58826892337187) (lf 12175328519692063703106) (lf 128108608659657)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320592) (lf 46734814781461) (lf 7449927727)) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (lf 7010609527555859234970) (lf 8265118743802991411352) (lf 1007675))) (node (node (node (lf 110512261177481) (lf 3293467) (lf 110512261177481) (lf 110512261177481)) (node (lf 1026915284316078212) (lf 16644833376) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 125908377182341) (lf 15369789603)) (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 1351139265060642858) (lf 14027432133) (lf 132506789159081)) (node (node (lf 31337759301653) (lf 3383707) (lf 31337759301653) (lf 31337759301653)) (lf 12282388643) (lf 990909030104334484) (lf 8892402629997261095088)) (node (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (lf 139101174472885) (lf 14698569883) (lf 8255299647)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 53328528777233) (lf 1597632) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405471) (lf 139103053766869)) (node (node (lf 112711552966797) (lf 3326251) (lf 112711552966797) (lf 112711552966797)) (lf 127005875314855) (lf 44535120437257) (lf 1062977070778040516)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 53331750395921) (lf 1941613)) (node (node (lf 972861642219094152) (lf 85772107743256) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104730989123407855654) (lf 53332287348809) (lf 1859763))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 1335331) (lf 1966275) (lf 1335331) (lf 1335331)) (lf 680003) (lf 122610245099679)) (node (node (lf 3288604689) (lf 3522871) (lf 3288604689) (lf 3288604689)) (lf 10920940892388331929608) (lf 119310502109321) (lf 8781695141208057757862)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 5839151123) (lf 132507057823917)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 136903762043033) (lf 1117028512710705334))) (node (node (node (lf 40134926016521) (lf 3227927) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148121769) (lf 16107864148) (lf 12148121769) (lf 12148121769)) (lf 55531042021381) (lf 15101304993)) (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318601250) (lf 1794243) (lf 132506789404841)) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224218816401005428890) (lf 1794139) (lf 16980599003))) (node (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 29138736029715) (lf 3227987) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292621) (lf 15906480325) (lf 9150666052578913616040)) (node (node (lf 31337759285257) (lf 3506559) (lf 31337759285257) (lf 31337759285257)) (lf 1482805) (lf 103367511432038939215151174) (lf 974899)) (node (node (lf 86441664369572614550798358) (lf 12886392886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905906333) (lf 53332555817045) (lf 1720442135784439870)))) (node (node (node (node (lf 1409392645) (lf 3260675) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910173) (lf 14228652116) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 121510330736797)) (node (node (lf 1302673) (lf 3309873) (lf 1302673) (lf 1302673)) (lf 6715398561535624495238) (lf 99135164195684672269221896) (lf 61029808365639)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 109961363914776) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730988573316399126) (lf 53332287332377) (lf 974951))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 117661166649416) (lf 1368227) (lf 1368227)) (lf 1728707) (lf 1004422578034032798)) (node (node (lf 9731940489) (lf 3522875) (lf 9731940489) (lf 9731940489)) (lf 11342766217) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 30238247673875) (lf 3359083) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 14295916691) (lf 139104127393965)) (node (node (lf 1286173) (lf 16644276252) (lf 1286173) (lf 1286173)) (lf 11585104751532957909018) (lf 136903762026697) (lf 136905708339416))) (node (node (node (lf 84122371432581) (lf 3408153) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369412777) (lf 125358687682646) (lf 15369412777) (lf 15369412777)) (lf 117111747322053) (lf 1859683)) (node (node (lf 5570256915) (lf 3539273) (lf 5570256915) (lf 5570256915)) (lf 102816082649251) (lf 1679437) (lf 136905372803301)) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 117112149942421) (lf 1076488969238724782)) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 104576584825608357357961242) (lf 1135045110511911098))) (node (node (node (lf 24740152582149) (lf 3424547) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628003282983) (lf 2031856) (lf 56628003282983) (lf 56628003282983)) (lf 98531217821735768159698950) (lf 59930430971973)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 15906480269) (lf 7315742763)) (node (node (lf 84628054144109948558278664) (lf 11543830572) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 169328347856916) (lf 103367511432038389123694614) (lf 811091)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 68725718605853) (lf 16980582641))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f2619c59f021630ba618c7bf15931bac40948a38b3e042c30181871592228a5f8c6610d862f0c5f88682985f061c565837a985b0d541cd4c2b8f1615a2614c51909452cee1d683ab063e2cea613c2bf074d2d6e60c8b5b0fcd30963ed827498471e642b64c218efa1e043f48c1f925a1a0a60ec5cb0de2306e03884c09833180c2a94c178ef6154a60ac35506f12fbe0a1813f153923fe2258bee9147228c47f8b3586fa1e0c2a9488b966a222a609c7e918232d6c2a94c0f851e2bf2606c1470f520e62605c4790d4d30262188c0786820cc40544bdb842a19525aac7e3125b2d5449648658b462f6a431cb3f10c521864ac8860906f20dc4324845908a0272602cacb030d300e0968386980304cc1c34bff8ade110c250482f905e222a5fec15701e12fee14b83a897f303841c34bf7820a2f6a5fac1610759239647284ce858f0b1c1de4bf3959223fa5f8c92911112fbe330868097db1e443c38beb82ba16225f4c5cb0f7d2f460748bd097cf16dc3df4be582222f8e3028bde97c31a143bf855497bf16745ef4b2588962c925efc44b0ab12f760ae83aa97b7085402c818697b308940f04bd782161552473c28f07512086267882111cd2f5613e8403072d2f4e3c8845f0b4e15a25e8c1ff03792f3e490886290572294453882b105e259449687e90ef21a0a5e6c35706f12f2e0ae83ac979319ac3d884810d9e1ae25e3c7a705020e5a5e2c6830ef21f925e1c6c305020ad25dfc79b07b214f45df4bc187a20f3c3ee8bbf83fe06e25dec2810d8a0ae25ddc617177524264b7890884eb0db420983d284db09b40058274918721244a488c290a3001408a881512b621425ddc53d0add2ee63a986710d6518d631a85410b052ede0ac80a8958f2b1c45c4bb595662e924b6c96d12de22825d9caa512bd2ec6387879a866f0cdc0544baf8e5219b434b4bad825615b25d5c06708ce1302470c34d067202a240bc81711c2133a5d4c15d090216225d3c95d10312e963e187e497470d5c1bf8ab30fc92e864ac8964973f1c1c3ad8323063a0f425cec48116c61e5435c47fb8a5e15e23fcc7fb0ee21fe25cdc7cf07792e663bb877d0fed2e4e3018b92972f1e1c3df4b9586420c5c1624b9390660dfc3be87830fce155c5adc965120325644804833914a22a4415883312ca24145ad423383f608ca5c8c7a3080e0e625c7c77d0fcd2dfe5bf80a90356107c1e94b7f85b22dfa5c6c31f05892e2e232869697131ed41d54b87890216325c2c1af16212e0e47184ce97030f8c1e94b7f883a0f4243ac83310e920e641c88b9077d2df616d83d6969310545a44b7b8c5e1fda0fcc1f916cf0f4c1eb81fd16cd2de6573895e96ef08fc1624b7588260eaa5b9c6f116d92dc614980a896df2b142aa4b6d8f5e1efa5b5cac506fd2da61ba837300312d9e18d80a896cb19ac34b4b6389021ec42c44b618f861c843f24b5f8a7e15b25aec7c90fcd2d6e2ab877b0fcd196e3d587ad090d08ce32d823296b30eac5abc78707a5226617988990fc92d564a7896696a70a3c1b783ac96a300645a7c43b087a13025a6c37d16972a643424b49882e02a25a3c92d129e240a5a2c29316732ce420c8b438f1a0eba5a0c28f06de0e9a59fc92112d12cf618a8b3b83fa02a259cc419074d2cde19a829305892cd641788a690ef20dc43b489992ce253c44c4b33866a02a2494c96312512cc6162823f04e52cbe29e856a965b130c26084ef08e92cae08c80f0965320ac48e4b278c16071a589c7950cde2c4c2b64b258a5e1552591c60f0fd12c8624086b8963f2154434c95d10d12c760908b1095e72bcc47f4b1b86d604641c34b1996320cec19f8a28963327641a489e0962f170408d8196912325744484a319462006258ac5cb0b822962589c11b00312c4629f80f0925725644954b0f938e274c40589d4961b1eb43df4b0b8b9616d45324b0995ce2462583c36b070d2c1655288869607101c3fb48ad830222b44b7885c96030274267884512ba238a57fc4db0c4d2bf61d483ad040a059a57dc4430ad92be630d856a923f248448f46938f7a1a4c2b64af78b861efa57ac64f12c32584579c96312352bc629d858895df29144058a1895db0dac0908386926b256449a4aeb82aa0eaa574c46f0add22de41b88b695cf25bc4b64ae586ca0eaa571c53f0f352b8633586d10d692b7e0ff80e902c92b763178839121215e256dc62f0c9d2b664b988b192b222c256bc365052e0ea435c86bb0ce20c8c3ad4ad592e62b4e4ac890c95a314f43cd48ab906e22aa567c53b0b052b360c18acb91462b264b1885e92a31e143f38951158f25bc4af4ac5956222a2561c11b0a7e15aa560c60f0fcd2afe4a88784909b234c413c09d104e213255ec60b0c9d2aee04880d09573091c1514ab7869601ac1624ab58b6e28fa559ca8f12c92ac64198904955f0d5c1bd42e9860609041744aad92c62582555c5450f352aa63d3866105021a0c3528aa7924e24ce4b78932954b25bc4564aa38012004c1374aa1848a19da54fc1c7038a02140d0819f153b001404e881912ba211240ec0051037207440d4a9b8d062a664538a97929e24b254ac35506f52a4e4b188fe95230014267881b12ae2392547c82b11492a363e487e49517258c4514a8987d20f1c1814a878dae0a5c16244d989b20062542c4650ad1) (ReplayFast.packedGroup 6 0x20943328abe92df0dd4588415386ea14fc0a981b501e1258e5a480a903560f3a4a7c5e70fba253c4aec37307ad256e3c8856c92b3066c0c985ab02d1255e3cc856e92ab0d541cc495386aa0e5a4a7c7dd09ae25241ba83d68d6f1adc3c486ba929306dc26b49438f320dcc49fc43b0add24f6181872b0e6e005c0068270926f287416e800d143a0b6c16e801511f124961f48b6892431ecc56b491787d22d3a053c7c91745028e05180a6922b1ea45d54019931e0062488c995122123ee4c988fa91f3260c47c48f7931228c247ac98b11ed23164be88f48c7725fc46244dd930e137221ec047087914a61918b9e8a1b14342944487808a18ea242c50d090d120e286848288ff143424244358a0a10d223ec50508f911ee282847a886b10d423f447d886a11f223dc43508f513764c284dc802f005c26e400d801a137200ac01509b9006651b8018922328f400c48fb9476006247cca17003123de519801891eb272400c48c593b6006226bc4d7003110f621e8018887f10fc00c44d189a2006221dc43b003111062208018904b23144124897918a225a442c8c5110921c6462887090b7231442d4841918a2102267c917099d027648b809c800b245c002486f922e21ba40fc949103d14e64ab853891db255c49e485792ae215a429c95710a523464ab88d09097257442548e992ba2e0a40cc95d103120fe4ae883e906b256c41a48cd92b6250a433c95b10cd231e4ad88cc83ef231c0fb4025918e0092447c8c7111d226e463889a8f0b25643c2484792b2211a46cc95911b121f64b1887c9047258c41148bb92c622ea05ec921017920a6490882891bb248448848db92422372276c94f09d9210e4a78842905b253c4164881929e24da43fc94f11b51c164b787048bbf25bc2ef423d92de08f23c2c9550f0921f64a987848e0b24fc3824669924a19a22efc9150bbd14e647b853890f323ec29c484f91f214e2425c8f50a7113b647684ec899f23a4267423d90fa08f2423c87f0479210e440823c83ef21e40fb40bd909e02f204ec84b013920d6421809c9063211c04e4025906a0092416c82d004920a64188024904720a401240059046001240fc81f000920964128004973f1c1c3b0875a8917165c2454b6989ae2da25bfc03b17dd2d3e1b68b7e91c7142447145118b3a2fda0fcc511173d029e05381f8962711045894b2d969e2cb2554c6c315512eae2ca8cae973b1ec45ce4b5986da2d6210ec21d19092cfe2098b3e97231bbc6264ae58b822eaa119c0cd04652ae61ae8b90851300f4144414d80760532145c03d051514e621b85388cd310e4334451b8a06146a22dc43308b51d46284875088bb10cc22e44598866116202dc03900b5017601c805c88ff00fc23f447d807e11f223dc03f08f5054601d8150829f00ec0a7465b8f5e2b92294c43d0cb511c621d847080ef010403b4073808201ca03ac04100e9142e28585288a57142c29545278a16149a0b3c04302cd05a6021816882cb010c0b2463b86322ae2150c04505410a7e022829e85470114151450f8a1e18ea2a3c43f0a8d11ce21d84728eb314443ac475b8a221d6a3aec5110eb92a862208aa08cef110433b463f8a1e18fa31ec50f0c7918e62878638890f10f42434483887a120a3afc5110ebd121621e848480f3010403c431d863a314256fc04315bd32d633086a49967305c3f34cb18f6212043594caf8a5e051c2bc4c1b8902306a1eac3d501392e9e0028ba710a9162e307858a90932124208481990320012656c8bb12c625c2655c44b09412cf64b583bf117f231c45f48b992de22e2065c0cb167932a60b083aa867b0cf40544abf92de2afa199c345066602a2653c2db07a132963ed83d0957701b455d4ca38226206e0d28005103621aa471c4cf0ea2238c4ae894499431ed40b183aa993f13ec27e8302993b30443f34c9b80e2066a64cc7950f221c5264bc36d0fb60b741e84c9583720f4a43dcc7f0aa1122e326848b0aed086e04e821b1086256c43d458b82222e822c2c5850f16162a649c7c30fcd230e3d884810b152126461809c87ab252442443cf87aa1e4c1e74c918e2e1f8a647c343044e2aea646c355178d2da62f38c8b03ae02545b44c8b8bca179c1e94abb8a4a2aea644c09103ad321e3e18355174111d621d8474990b045c0a9819499070df4445c88b056932065e1888b06f931fe3bf854f0d0931f60ab858698f714bc2a94c6198c20efa63cc5110a1a1aea5b8c3ab075205645b84c7782ba0652634c47718d131d614983a8914b1f0c4524c73806604ea56ecadd12bd31c6200874b0fe9178e2f185e10b0531be27a84f1097531b6091819a98d7106c20c80a898d3110c25d4c67808a011c35d4b33868e2cca632c15d0331318e03580d098c306740eb4b3f86da0f7c1e94905920a2cfc3f54c5f8fce1dec2a84c5d8a5e15ea62dc72114e53166014819298af1b8434b4ba186f622964528ba10fcd315609e86290b0d314e3da879a98a31c441724c4f835e076a626c34b189701bc1624c4986ae0dfa315c5350c5615da623c7c30fed20564ad88150009232e4ab88ca988b01c4162483d92ae20f224ec49d0aee310e48488d49653193c486cb29121931062c4858b0a8218ea61fc5a90b0d30f61bd8c3b958a154a61cc7c9186f182c3f348eb91d6133a61ac37b1596)) (q (ReplayFast.packedGroup 6 0x185c2b54e178f9a1fca70ac4671759384e0a38599181a1e0c2bc4e118efe1a1a707c10310c938362bc877b16f5382e3c187751ac5340e2fb86011a05382601b84709c0f1b04330890b1c0b24a434249358d4624e449a88dd12e615dc3bd8dbe9c071814700c52f0aa615dc6ffca9312152d1e5a3855096df042c5b74dfd8af2347c0c04dfb842a06026fcc8dd127137de68b865a9beb19ac35c4df3827a18a456b4df18f3215aa6f7c5c10ad937b64058a0e9bd70f641e883df03711e163c289649bcf167c6f34de98de21efa6f3c35502160ed460c8de5958a0dea608c1050c1e30445604de38f5a16a45674de18a3e14026efc44b0d8e2f7c5a3868886970c641a54ca786e6329a6eec375035e0f4a1a5c24705c90cde1a583369a670d941d44b7586da2dd25b7c3b91a661e043bf8b6f06f9376e5e7891f0302315432748b3910222ca6ecc56b1baf00d42394dd5809a04040c34dd38efa1fd25dbcc6b07520eac14e8bb69b171c6c6c54dd186ca0eb26e7c5350a6e2a426e6c7b502ba2bc26e5c36f06e210ea6e4c35f06c220626e3c7950ad92ca62cf8b29122926c61f689b09b8b218448e4dc386f2229c4178bbc9b8336dc3908a9712ce1f926dfc7a10c5e1fca697c7a112122b9c2bb8d2f0fe536f61db8d929b77167430187e712ca24ac480844b0d8e21ee43d8bde9b1f04143078d8f1581355e6ab8db995662d726dbc7210d0536562cf8d949b6b0fb41c34db38f561ae4359832186420a7a6d8cbf3030536be22586c71b5b1a043bf85509b570efc06d8da9877a0efc37f81a510e223aa6d3c5310bfa36343f34da58b2a180c3f1895f12ca25a44848901123e3652689c7ad1a25368e0b0854316c536862cf86031b3f363c3f14d9d90fe240a68dc3f51a35366e1db89f69b330dac1b488fa9b2f165463d4d958c0614bc3d0862f183215e40b6864e9b27101c1ae8d1515b230326c8c8d912c9346e1b283870066094468d4d578772355a202c59f1831100e20284031061351e0d18d469b1f259448085589b1b259448085509b17198c3414d89812207826c3c629188d36160f681a483eb079c0fa864e912322444a2c9450ea1227e183889e95831f245604bd586ba2f526afc35d0286357a6c1c77f0d4d36064728665103935fe36a8d7d8f6619cc14d86b497c324a4549845717c135ee37d8b009af3101c3fa4941880e0f0a44fc09d065f227c19747278e4e133c4a04d7787820ef40f781a49aeb14c42a84d73931a28d45804d718422050c0c24d6f886232846034d6d83da0efa6b5c0590945140e28185070c9935a621b84330aa1359e33286829a6334c46a58b00970f1ec45c34d65834a0efa6b1c397196e0e626b0c48908e1357e20283989abb1d2c38a4a5194a2005c00680151221356e19582ba8427014c10981869ab3292c00b800d002a00626abc35719953556207840d1089354e2fb864e9aa30d941c34d4f89c613842ac4d4d887e11043cd4d4b886e10cc2aa4d498c5e05426a3c5310bee18b42ef4d458a5e14cc5d3cba702a107ae0f481eb0fed350e21b8439157d34de3e786331a6d35063a586b49a7f25d444086a29a7b171467a4bf986ca0ea41d68afd084a2fe269dc805145534e629885f70aa534de20587f698af118462b4d358f422992699c685126224bc4558ab106fa1e0c5eb4cd5943a3352698c03b0072060a68ecd1d0b1134be23b874b0d6534b644088a69a57198436186829a53146c40b88ee9a4f0414302851110be2a4c5ef4d2587520eb41028d2381c2059a690c5791a3f242442e4d1d82c6143c2c14d1b823a23e268cc59f020a18142a94d17863e0a8268ac7cf16f5344e3728d118b661efa687cb7b13f5343635986b906421d6a685c4430d0934263598d078642341611f829e9a0703fc0898a909a031fcc67fcad50aed33f6225868499f717dc30088ea99f3146428a8cde96f71e845bd4cf78b6633d636c87be99e733946744cf19062234423e4cef8f4e0a043618ced8cc21a9a675c6c708962f82674ca8319cf28b44058a8099cb334c6714cbb801a32ea671ca2b19c3201453f4cdf8c5a18cc5804cdd80a608640c34cdb859a199c11e4cd9865602041794cd78a66154a66ac017002a003447c4cd3900633463ff8a28999f200c4cd4ccd825e047447d4ccb82160dea664c7950d65331e1b5811d070d331609e8ab899571b1c6554cc388ee1612002c703000a225416a4b1f81b6069458f814e9983101c3d1835d076e2ae465b8396997f120425e4cbd85a2238a65bc27d196d32ee00b801511f532e61658a9c996f09e45bf4caf889a1562642c27905712136282884d08693146383875a989b020428c80bc97fb1e8c1cb4bf783fe03a40b44bab8f2215aa198c41307ba2fbc2188331180e05645d54bef867610c25d5c36d074e0eac3c387b307a20b6c1504ba385b6329400b4b9f86ea322c30f81af002a1f6c1e94b838a4603425b4c35512aa2d5e1bd8b4f951622ba2f9c7dd0be50f1e1ee83c7084e0c0a56bc5850b0e1ec423f4a3d8cda1e6a51dc37506e6135a51bc06d0a4a0342519c11b17f928c60d987dd167d285e1ac835b1039276e4ca8c9f0606272627c856e932b13ec27b856e93171f744a483d2931306ac20f83ce930f0184068498587ba0cc41a0896292ff1e345ab497d8c5a18bc4758821109e) (ReplayFast.packedGroup 6 0x3bd62b58569024210ea779c80d1de320245144eef94423bb64058a629dd70c6c1724ee993d60ed44fe4ee78e42304a772c041008a0b12771c8ab18913b863d18d55108a3b7e31987f69dbb1f8c4b2892b0d0e153c4a84edb96ee0a8a76cc5f5041a193a76bc80b13353b56511880b14d93b4e50f8ed19016295a767c5c50f7d3aee1b88c6b1d753af675e89f69d773aec054486390c605fa766ca03076a27c2765c60b1d93085457a4ec7955a2d82761cec3144228a42cc8ec59012288a761c80d101629b42cc8a629d830d74203839e9d7f266c40589a89d7b279c1da899a9d77057c1d54eb787aa21b458081a50fa20efa75ac7b50c5e299269ec1ff02cd319e09385c10ae12e561b7829b07592dbe03b8198804f065401381989383271c4dcc3b9133526d64e389af876627da4d2c8a9151e2ac44b28cb2932f183c6cb492186de10f2357c5a10d8e2dba257c6b90d6e1da45fc434f8012004c138433d852e1b6c3df858f1242269419e8c670d5e0ea41d3879706a60dbc1b680430d7210f46f68477090612bc2e58e531a7a0b145ca816704b21da404f834f10063ad44db8997137226d44d789c10f4218bc08586031c013ad653689f118f20dfc4548a8f1562259461c8a5b14ce181463d4c798222040c4d046af8db61efc63382970646018435c8047090612bc2e582c515fa1da475a4061852e1b6c3578bf900c21da41624c67852e1b6c35d86b518ce120c3cb85cb15f90cf64d289210db61efc14b8c790012003c0098371075a0ea41028eb70d761ad4257866b058a09cc18a833c9d6f0a5c1b883a9075a0554102813d001e248436d87bf0b1e31e45d8880910161ffc19b8a87009226cc51189e71d6e266a75cc60b15e93ade10a810302fe217c5568a2d186f1f0c61b4bb186e20ea419183ad01da2fe45d8875a934b0a5c4d28bf586e22fd24d2c6db0f7e29a414b89a5058a2e543b4829717f21ae42c083ad074e3ad61b7836d084e10f47218259013e0d3a5fcc6710eb529a614b86db0d761ad42c08797075927763358261049e10f435c49a58db61efc14b80610b020eb41b780290879018602082970db631e435d86b90f1e1e5c33983ad07523534102832300c202a2490c6db0f7e0a5c63c8365075a0ea40218205134a27742c086bb0d720c8c3c78673124202a46a6833700c22a1a4eec29706ca0eb402186db15fa2fa424186b904ba09343c78d4c934b0a5c1b283a908020eb402186db0f7e163c63c816102aa2fe412f82571d6a0b1425786bb12421d2c40487ff1366288c5168a210c5e26943fc44af895e120a4d2c7c312e225dc556891f134a2d843f3860b13b926964d28a6914be08543178abc9d6b0d9414b83a9075a081419b831501c20e1c0b086db1242108424183e71d6734f44094b8186ce2e025a1c7ab0db61efa1d3cb43074d24d623c87a10b2e18bc49a87790efe340239dc29f0f660a82396ca4f0e5a1cec65d4eb180b2168c0c34eaf982e1f8a72ec35b1cb93ab63e287190fc917ee2fd862d0c9d36063318d80875f0d1c19a8c6b015205641d74eab82aa2c5a754c15d0f6a16ac5784e6b983e2d822ffc5ff1cd5395e1c0837901f604343be8359171e20743f285ff0c22395a5dbc7b3176d205640a88c908b13a9e0cd81fb032d3a962b5856901e6110c5a583808d4b0c2c18386a49d3f089c74f4ea38ea619c46584ea18ea619c435a4e9f843e02a227ec1db03ae13f404c43218cd62f241908cb09d3b13e42384e9b89023732058c0b50162194a508cded1421360e6c185769d3316a43df4e978a7616a42b54e958f8a1c743f24e938c06167c61d4d21842218c469081849d2309f413c8a9c9d1f081c0b24e6186f639843f34cf78f5633da746caa512660e6c353813d08ee1622745c7a7028e166c23c8e890af61e0c3bf839b11661a9a744c7a71226243c45b888107361e043534e0b876e382a743c59f0c06193a742cdc910892c263fb8b090c9d3a0e29d85a90f5a378c5788e2b040e15ac740c5e10a1d39fe0c18e7d81f2042440c4e7b9b920e6a73ccae71b7d39de3d68e3e9ceb1f1c3158e630fcd1b9e37387be9ce70894738c127032939be3c5856c9cdb17e4735c7c70fcd39a63f387e509d217e44724e67880208342184e658f561b343df4e63955a242a481c8811205398607985f50ad5397e42288311032285c72ec0f706f5396e3bc87e29877042c61d8e5992d625944558901166930ee0858b8f0fce332c3bd8c3a9caf1c644724b6f88962dba6dac3651b6939562ad8dcb0f35394e3788e518b7e1efa727c52f16b7180c5ad4c4398861282726c52f0216306257acaf50fcd392e5738c469c93002401b803312ae2bf2723c9610fcd391610a8abc8d771b6c35d4e43864610820bbc49702ee1562720cddb12d136766ce84a49c7f16cc6f44e3d96f22e9271dc91f0916154271cc7e312c219326f6cded141138de37587be9c6b1b643d587be9c6719843418e31925a1faa717c05917790ec61b787b305360ec26fccdf90af938b6455837e915b22b44aa4e2b8b12160c10380e102c9383645a88b111ba25cc7064c418b0a1624620879904123282579caf30c9d38a624285b308fd382670486969c4f160435c4e218f963882712c52f0aed388e29d85689c431f345804e1f824a0e1a70ec12b0ada386e01581969c33))) (q (q (ReplayFast.packedGroup 6 0x38ce0508075166d37b621283aa994331ac65080a89baf0db4149841d075136762b4856b006a03842204ced9b3a1542648cb7b13d130663cc858297ff109c1d349d189a6178474b8dd70ad119de4f983b5140913be4e889ed076627fa210c173145105d633982910d6905ce4b186ed10161ffc4048ed702e63af450c8a2d1446168c2108a1f04be28942d186030f861f9c4b4891f0a0625944808d6912be22e42258bdf1b4e15440ba810501f21e0c57a8655136618cc28a851909de093412e8cc71ded13be4d983f507ca37b44c089f713b2101c5cd82cb1d6d10863e1817b144218bc76589b3049a097412f82571dee289457683e5057a37b21e2cec712e10af63e189f713b2101c5b08b7916f505ee3d68e9882e73b5c40487ff1016258c3d78f1b1e4a288c5108a2d1432168c571817302f600cc47c417b9832287c3e1862f06e2047c07083ab08022dec4bb891f1c8a26ca0b9c7af1e36202c1e28f2515c63b5c3ff8a2d12c628644048a230b46288460c8a1f0c5e1e8424186ed09de289c23c8bff04ee0a4c15e817311f20dc429f817b0afa04f433b8b110756182c1008421035e26ca0bdc4790b46306450f87c30c5e1e84485890f12122b4c556887f110224644b98dbf0e96303c512817b0ade17d4326851319221dba0bdc5a308861a543b785130ca605ec24f4c0f8d8233b20b9cbff04ee258c4058ed7078a286478d8a211e4a120c3ff8a2d1012288c2d18c19143e1ebc57184ef144e11e431787a104c228940b986c10cc217d435386771bf12ffe4b1880b1dae0f1450c8f1b14423c9424187ff145a202451185a31832287c3d78ae309de289c23c87c30c5e1e845ff837111f239242fa86770fce398c2be4bff8c5e1e841d683a9027a10042be8ad516f513be3d786ed067a0a5c35b86b90ed21d543cb866b150e0184277802900ea02fc06281af04e60fa40eb4ae38026303a382c74d05a21c1233bc7c302e22bd20b9ca211e4a392413b8297144e11e436086610d4e24e446d88dd0aee15f4296817317fd0f1678d880910161bb44b18b6d049a173c12e87ff145a1ebc1b28f2309061bb440487ff1e860e1c12f8257078a0f94277867709a614f430c84730add19de1b287af0cee17d450c8a2513b2289c550c7210d8238ca33bc67715421f7c5718d4c9543135426c84730a7e15ba33bc7950cee15bc26a847289df0a5c76786b6878b1ebc79186ed067a0fec7a5853f15423d342b7847309aa13dc27783c49e9b3d343134aa189b61f745508ad09e9b13544ca84f1078b2a843cd83c507520a4c15e875f0edd3d2e21d84d109ae10fc313856e9e87048477b4f3f921215da78dc7af0dda3a6476987ff101628b476b88091016258c3e18f3f1446180c50c85a31e353cfe3d78f3f0802239c32d81611e853cfe40589631e7e28627a4c20108413cfe4048ed50f86180c79f89711e8b2ab43f34f3f8c061f0c3d786ed12c63cfc3a58a691e8a003c2a1816108fe163431487f71e8f1e7c7844f458c063b5c3e1880b1e8e09347a24f1b9e36279a7a3cf430c061f0c7a2c9e70b423c6a7a1c25d1ded3cfe76b87c310161bb43fa879f1e7e29a47844f418a8605842c64f3f8f3e1da451387c30b421dd47a08297150e00a43d789e706ca093479f4f418216327279fc3ad02c23bda534c7af14d21efa79ec5190ca53cee1f481af03bd3ce601b895698171b043308c0a9e6f3ab47344f358a321292799c447089e2a42798c7c30fe53cbe297860f020a304a718c5470f3536b63f48965120224ac6d648ff8c0638c447f4f2d8a7e3cae126825d087d317e5498aad18bd3ca630f861900193c9e2b6856b09ea11ca792c00f000e004447c4f23808601141d64f21842a182c32a8f0792c21faa77fc0290589303e1b78c0e91cf0dbc4734ec38a7e03842b7496392c61f0c78549639d7e3b0c4b18efe9c7f166460c49639d7e258c7838e3f1e153c7e14b83ac9e3b34bc5134e3f8f5e394c71f8a1e9e37042c787cf0f193938fe2cf87af183238fc5104f0792c63afc7618f0d1e36167c40587af1c7e3c1a774c59f06ae3ba278dc7af1ca63b4a78cc513009212fa69ec0e91a793c1e4f8810b1c9e298a774c10b0c063c1a612cee507520b140378c6a92c730943d789629d9f0ea41d682051c85309675f8ec31dd2203475e49639d9e3b520ffc36d08260f7c1d583a905260a3c788833b068e02a44b181ff184a0b92767c6f11d9d1fc63f886509e2f13cc2954c198f4218bc60c4f15880e3452781c3e5070d2416082860f120a154a764c1050c1e3272761ce771e2e3c2c77987a11daa18bc764880b13363b0c60c8ed30b7e394c3c587ab1e12093412e825f04ae3bdc77c89d902421984390856d174a110c4b2892b0d0d30662978f1502ea05c47818c189d933c5c4d48e771d863bcc78587e110263b5431787c3049a097412f8257003229cc4f087211b4a3b4c2df812115da14fc2b583ed0bea3b244de4f158b32180c78a4f179cee3bba78ac64f1232246c4848a930ff605bc6cb4f1389ee11d2788c3df1d3e10c2787c7831e0d3c2e7858f0d9016200c5404f0b94521ffc5164f0994f2202c5134f07934a0dfa782c59f0c5e3934781cdff0ff53c064f8880b13cd3bfe75e880b1d993bf621883251d3d3bee50f880314b53be6512880b14e53bde47c880b0031) (ReplayFast.packedGroup 6 0x1af429d8e4895f30b6c008800b16fa0fa404b8091002e2d2433a895d0fb6080448b842306460c0438a49fd84961cfc12882db0022002c5be83e913fa2624209841d0152024449e88128e7f00440058b7d07d21f6431087ed0e631cfc398801693fb27d40bd8e49001601e412882db002227f457c823f048a1ae44e38a21144e28644fb8f5113352be61f4842916920244068830309e6149a4fec2db0022002c5be83e9101624f404b80170cea25743ed872b04021c54191842293eb1e2c3dd84ee93d7073c2b7493d86061ce449e473d8e7a005a277c2db0022002c5be83e906e63eb47d48017174619d44ae87db080208043cd87af04a629c47d7830304a21cc4395824b1f5e0c0c38b81d108861eb43d587af140e13bc57c80f3101a271c5128689126222ac4f88da713ed13be50383030e2e13bc2fa856b01e6274c4fa87c314e61a24493893115ce22ac4fe8da7192227aa4fecd0f13f93ebe0e981cf0ad529c618a8fae89df0c0c49e871709de281e4e98a7313ff1b0c53c44ef93a627d43e187e312be2594552892b0d1213bc4f689ff191a29c24fac9f514ee281c53e83b30d123dd61aa8f75178d3ebe4c2842283a315a40e8856c9f5b094c7d682db0022002c5be83e91e4e3ebc2b4861f03a23ec64ae80169f5f0b6c1f483730022002c23984f709ea13e4181824501960c544c281dd079208043cd87af08453eb616d801100162df41f48ba3079e187c04b81ab0ad213dc1818333180e28a27d5ca730d8e29127d4c45f0c3e15a27d3c467026215b2614c5b70b96392202bc05718513e960ed81df018202625fec40717f90dee5458aad171e0dea7d1c367070d2bfe26a8afe96fb0fa40d987dd14762df27d0c5bf15093e7e085855297c304245f04f9d81f2335a7c3cf8714053e6e20a83ce9aaf180c6ab4f8b8c063e2a7ccc6030ab13e5e39088989f2b1fdc18887f29f27086402981849f231f6c170c41505c20f4241cc19d107136b6390844b1b593e3e3cb87149f1b2a4c5568eae966b2a4c59a4f8b8e423e2a4aec7db12b93e2e3e48c491f132acc3f44f87901628127c2c7dd03660f4a652c70d19493e0e113808d03c131f62a18c7c82a30f5442c81509f031c7c30387ea9eff183c297859319393df66a684d909ae1f7a7bdc6eb1ca13de65cc8bc69e5315ac7948f269eef14ec5678e2b040e3c9c00481649a5b1b0c6964f75916e24c2696c6610f4e0a046d38d2d0d4d350613b8d4094a31ce43958a509ee706cc0ef4f7185ba1cac3a98714987b1814088852f0b2230f27b7c7db0e1a0f627b6c1b30be53dae3ca86969ed3371c34b4f65971611942e08dc69c3f01ac0c94d438f1a387a283cd430a0d173e3d585ce9b870ecc6e14f338f0e3cca6a2c4371a892ea63da8ba894d31b6c534498b876630524bec00f13150cf63d9833c8e93180c3e187e712be2b9c6df8591121214bc3d0862f12ca24042a88969123e122c5bd83110ff607cc284803b0c9e193405c84e1106a23bc28d47438e8613543a445078a0e25f2742c3b71c5d358e1db8d629b870d546e1403980723a127a7c7a51ec93cce3c68f4e96431ecc5904ebb88663cca67cc50719f112be3d984ae97631ecc5d848ff8d8223fa456c3b511593a4601e8e909c1710dc7054e138f52384a680c7a11a01337e2838cde96af0ed45ab4d9d8f2a3672727c00f1d75126e2c88e4e82ef126c0bb4815886620526e7c4371b9d351601d8d449ae729246b94d1d8f6a3472626c21718992e8e1b98ba296773c8c59d4ba98b6a2ea272ec3b91cb9277636889dc95c7004457143218d9e0c82726c59f1c99369e1d98a949a8f1f1c6d347d38fa6351a66dc36319b5250e1ba89429ea30edc7a8498b8fba262a760c7a31d8110860b5842097d71ed45f546bb8f561aea62bc73518ad213601f884c9467150c51940a3813e028a75ac7af1d692fd63da8bf49e831ed47a04ed59de63b52763cec713a93a8e36a8ea29977293c65d41538236054a714c0471c511436023850c890b011c242447f808e11fa5c1c09117053d9e12382a097e72fcc68c4e8580a601347424b5786aa042c5ab839a920703840cc45558cc214bc23c859308961a9c48185549ecb164c23c852f0cc21b042258685124e24bc48488db156215ec2508555027a012407981969ec709745964f619d4e05a27afc0c500ed2bee0798afa9ebb0b741eb4f5b819201ca7acc4650ad908ce038819b098608cc0cb4dfb828e16646fd4f5185023d4254ec7170fd5014602b805115393d5e55987ea9eab027c035816903313d4e22786849ea31b1474542fb94b214ec53242f58cc21b04341408f811e002401b802905f60bd417e83d301a214040e681b89dd710541eb824105c937362c785a30b2e16744d58a651b9a29624c5c1b706ea004c00484db13163bac1eb4f4f92fe0f5c20a82e49e9b047c4df4f4b86e223ea7a1c2970f6637d2792c13111f53b96085844b0aa93b5e209836d07513b3e3da8d3c984b3bfc12588fa96430a5c36e8b210f2e1e2414b86dd184937d63688df49d8f0ee44f94ebd9b962b425ffc04313062ffc7724eb7884e3bfa719cb37005238ca74cc80314f9398e4018a669cab1ae435b879717622bf67918afc8b9f19ac3598d0d09aa1c1c70444838cd6173c24186b31a1a1c3c383869708de3952724c0470905)) (q (ReplayFast.packedGroup 6 0x1a2452a844b14850c9e16d83e90022261411f8efc819712b416d83e900220c9c06583cf035627f2193c1f907d20b6c277839d0605032e00880cb064e10041f484ef04a609443b484b11a1e0f240eb80f313ce289451389f706aa32021cec73914510c567a88a4483f30fa4008800b16fa0b6c2778017174619d44ae87db03560e74181871506660c540fc875c896329e45018a730c7e27c20fcc39d05b60fa4008800b16fa005c4ae81ab03f226ba256c24b138d0e76008800b16fa005c395871707d2092c5d1840104a629cc51489d313b6104c5038a791406094433089f10d060ecc7ba4395873a1ddc1ca4475914e2a3c54b896517890d461a889db04960ddc27782db0022002c5be83e91a1e24f43c3823f0abe28aa20ec4811c6107e61f482db131200440fc833306a3276c51441f986e60b6c14d82510f660fa44ed824b06a201e4008800b16fa13bc1298303127a107423a86f703f235f223ac24b07d20b6c339829b04a20c0c4e387b313de289220ec3e90022002c5be82db06e619cc14d8251049613bc49e83030f66107424086bd03f307e423a832386460ea220ec4ad09620dcc16d867304a21ecc1f4898900f213bc008800b16fa004c2a3879b192210741e480a903be088c09c44b185b600440058b7d07d2327c0e68fb0895b0b6c27783e906061ecc14d867306a21f8403c801100162df42568c9f15f2005c3ed8707122e35f435e89c509622e0a4e2c3e90022002c5be82db09de094c1258251127a01e41a884ad193e005c18187071afa1bdc4fa82db07d20c0c339829b04a21ecc12589ed13de27124fac24b07d200440058b7d05b613bc1298303095a327c00b87071afa0dcc339829b04a224f437b80790f66276c4e38a7313ea295a256c3e90022002c5be82db06e619cc14d8251049613bc49e83030f66262403c801303ba078409c8c91083a0f2405481f91afa1af41d6815d0316392425680d099231ecc62ac29b075131461d98a0493b7276c1f4801100162df416d8985049613bc128893d101a29fa4edc3510f86276c00880790016004c16d83e909de26141288b7d06a21f8457c81e102720cc4079824b127a0c0c38b8a0314ae27c44e98a6d0c063e246d34c09861e0c2c15b4af9993e18924edc3e90022002c5be82db130a092c2778251127a094c03c83031e261c5c1a88229044a3a7c1138f1700e6105465387c113b52b2e08586030b3e39643f149db94e6295c4f889d314da26a46d286af14c629144ed8a7e94e32b2c0c049ef8fc20dcc3118a7113ce27bc39f83a91c92107462886bc93df27bc50f4a718c463aca528c7a113d127d66be86bd0db23924522873f0d5e26a24d7c2db09de0fa4181801100162df45388ba28ed326bc4f3455f848a1b4c3b486b486a313bc16d801100162df41f483510abe0c0c12889851a1e1f6451643518022002c5be83510e622a022bdc5950af5188e3d78ed68af714bc0a3857a86a30fa400882db09de0c0c4c28351145911d63ed875a884731543fb4317862e1d6a1a8c2db002213bc1f48303130a092c1288245047e01e40058b7d04a60dcc00987d907a20f5c18a820106a2031c0678a2b13ce271c5128a1f0fda188c2118475002e1ebc38a879b0eba151c39f89db13df266c3578a1893b716cc65f473f8f5e2f2a397cd6901fe206232ec10b135518fe5e18b051919157e3988a508a530d5450244ef8022002c5be83e9012e2be45d1407985b60fa42948ca70022002c5be8ba30f2201e42af84ef13b5157e03c83e900220b6c1e781ab03923024515452995f2092c1f4801100162df416d807904a214a449e8a7e8a53004416d807909df261451541fd8c3e140203cc3e906e60b6c03c85bf09de1e441eb89f50f2a0f4411f8af900221cbc1008c91060614a40fe82511a1e10a451445298db214a435a41fd80f216fc008800b16fa0dcc128873f0e5e13bc3c882db07d20f4468783d704022be412989f51ca6324418181fd0abe18fc32e871713dd197630d865c8abf03247d641fd87d201e42df84ef06e60b6c3c883d115f207f4008872f07ae080464883030e2e08fc4fa87951ca6002c5be825304a2343c39f855f09e6005c3838fa90d7a3eb45c189ef93de104c51449ef8802274c5408a6314da1f0c5bd897912e222ac4948aad0fc617d40f080f313de34ac53949ef93de369c5004fad9de63c5a7d4c4ad0d6a1212648c5bf01960c5405480c7019e07f42afc4c5097a1b6424241fd8abe15740f040799de627d41b9825105b600440058b7d07d201e409385c31f5a1e543c883d107ae2be4687824b1f520c0c0fe823f0b86324437a87be9f53080406583150152031c0cd4d0f86e60b6c1f483d107ae080457c801100162df47d4407984a20b6c008800b16fa0fa403c8ba3079e025c0d58d0f1f530ccc125893c9a1f0fa4008800b16fa01e45d18ca705b60f3c3c881ab1452301c4ed81c9086127f61998a288e7b2a04348c7c316f501e6008807915f2032c348820106660b6c4c28a288e5f14ec2d484ee8d230b6c008800b16fa0fa40ee895d0c3e005a0fec72f0e7901e657c89f506e6094416d801100162df41f489fd049601e4181893d0d2208fc12286f51a1e005c30f81fd09e602840688e9f145107f65a48c91079207740fe823499231e6c0fc8c909a1f1f6c383879b1923) (q (ReplayFast.packedGroup 6 0x2a62af80a894ab19ac39b8b8a939f2a6c1bc4635812e327c01981e088c704c4236857086fb110c2b841818f460604502879f14f60df44ea82970f4229943ba87770f3a273c2318a4717ea277453a8635021616845b58ee4939f06044e78a830eea1dc453786350216180c2cf8c9c8c6b157c0c089cf14aa284451587a114ca1e8c502879f14f60df44ea829717ea0ddc3ce8a5905f618d44b588ab189203cc08189bf14fe1b5c7508349164227745348f288c6b1e8453287a3140a1e7c53d829717ea2a0c3ce89dd14ea29fc5b086d7069216b661289e288c70a5c36e85ad1b46120431a86b90ce219cc65d846311f529a614b8bf50dae0d244ee8c251dfe09cc1b786731c4d29560c087a3140a1e7c53d837d13aa0a5c3ce8ed71455273e0c08ce28a3b15a401a856a83031e8c500851d0b1e1e843cf818114c216a42d78a5514d6042c53489cf14f929a63ba877116b5273e3cf81811006289a0c0c51d06fa1e840b5879d139e16bc0c089cd0db60a5c4048e54939f30bc08589cf052e1b6c669851d0b1e05ac3ce8c810b6629a45d08a1117fe2fe478d8ed51e162abc30189a497f30a5c5fa88131c662fe43ad86b91c4e16041b783a71d6e1362640c10b0a3a163c3d087750ee229745ad8a66985f14745ee85a91da52f763d08eee939f334c28e858f06fa1e843ba8771139a273c4eb85a91396042c5ad4ba1852e2fd453486db06da375c0308e2694033e1c4fb451d8f3e3c241be851c8dff167c2d08a408c97032406782c48a3b2d0c4e9880b138d0df61be85f517420ee450043b19d461b542408acf18de178465d437d87621bfc53a879d0a3a1e7c53d87a114ca1e8c502854905f629fc5ee8a470d8e2e844c88a4d07721dcc3bb864b0b1e1694537837d01e615bc22186851262227e455837886fb1b1c02c83b90ee61ddc1be88a9114e2f3c4178a9719ba060c0c382bb057236dc0f3889e97bb169c7518da309022d8c56780430ad615a401a845f1b9623ec65d8673178b17ac3cd4ba18dfe38c25beca2b169b2014541464b8ee61ddc2b4864b0ad51bfe1d8851d07723c2c3d08eef02f63be435f86ff0bea28063bb88a5914a0de24ddc6710fb63dc237fc5a90a761dcc3bb8e970ad2192e079844316990ec61dc83b11422280432585f51b721ddc1bc464b937628ac6b489bb0f3e29ec64089bb0a3a1e84532854905f6290c5238a01076228443cf8a7b0cd61e8c5028a2b07721e7453f864b0e6e1bfc34b846f04a623ec1b88161159b10a41d5464b8b46280402c83b114221e7c4dd8a7b0cd6264451c8a4d0a3a0ee415287a106ee1dc43bb89e306f222a454788db12ca2d7474a87e50c0e17e4734871711d6234434b8435088611bc135849f046e192c6178b7d01ee209237fca7f1472293433c87710eee0bac39b869708de094c47d837911422a3c45c896516ba30e43f286070bf226fc39383f1023e1bfc0ed819d0781290e2d38a84940326ec54189bb19c50ec63cf89bb14f619ac3d0851d0a920bec3d18a0514ca28ac1dc87710eee1e74209836d0f361f643ed87dd150632ec1d885f50c3e26fc0818ba0876311ac1dc87770ad22f4c2b7858f0b4a291c0798a6f00b228044df8131023e23ec1d8813d159a0de2500c777042a30ba4ddc51d0f421e7c4dd8a271b4a28824ddc51d0a921e843cf816b0ee21e745ee8a01101a202c2418a6114d614ec2d4817b1a26290c23f85a315e2378c68e80430c5217ac2f08ecb178a15a44dd81310d163af2241c66b0d9a39940bd81f91ca2120c02286b894031e7c3d187a10a3a28044fd8da58d9a05ea5eece990d9a05ec731451d9b4a147450f810b14520ee43ba87770ffe28b47068ed48a3b36943cf8f090f3a1e8c3d08da510060ee43ba87771cce3acc5408a6314ae042c5ee8e6514e61abc1be8a4511521474558840514d92f763d08a6315020ee43ce85af0b6629b452286031aae01645ee8ecf942204f45ba4eb390163692713ce270759399e4058a029cb333845414da594b23694718cce3150538366f284049b6300cc47d4cbf94de32fc5154da594561dd408587770772332c4548ab1080a35a65378cbf901e29fa648ca7b19031b2c53f451d8db216bc3df446388c6147425d4bfd8b42291a5eec775021616846d88f9e978b298474b8a54974729ec5328a47179229d25c1c4650ae12df61dc8777009a041c6174af994b226fc3108a8289c7193c2718652949f1b6c3d58af6949718bc7064a1d904a234a4fec0f7020e20924fac5b70f5a1b9a4f7c4790aed276e2db8584938b3bac1e949af87523b3c1d34989844a10c24aec0f31b4d20f60968af70d261d7612a82690def14fc21f467586ce300231fc247053d157e5278a4b101628722a3c13d0af913ce3da8bdc89df0f9c1c3405b80b620f441844b185020e52256c35d17f90f260998db4873b18bc5bd8e670c9d0d461d982b886670ecc6464327917622ba0fcc17b1ca239220c0c5c50b5e3922065c0cb06a2276c12889e6827307cc0c040cb87d2004416d84ef03f2032c4c4813906661ce41814139819607e426a87591452104c19340cb83f2135403c83e90022002c16d84ef04a6004c065898504960c0c64f87170e7213cc1288759064e10045a4822701a20784079813900da280c4e98a0714e627c41d98da71142229c5528a97191a) (ReplayFast.packedGroup 6 0x22ac4948aad10fa31247a98f370a6e214c08a49618b2e18bc69b89610bea17e430385710ad62c04221852d0a3212724b0c7c316ba25847b8405f8f5e2bdc3698a270d7e28b47bd8a1908fe3aa451089350e9e165c31789831302286c1c483bb00be26cc61b8eb912be085c1078ae71092311a02fc7af1ef62bdc36f8127170a2ffc02f4bf9945a088e6e089d880bf1ebc48b8bf90446017c0cd4ac999a6271c51587af19a2287c5648e65144a3f9c67a8a189fcf28b43e18dba9593334c5168a1f1456334456487491441334e6698a2a9bf3302c2cb84791bf12ffe3c887db17fd017e1b6891700be35327f2c52509852b263d787bf16e22b2423f4b718f5e18760ae8b708c2f185c30e4fe386ca05747ec8b951f890dee305837a9fc319843618db69fbf119437084ba9fbb08dc16a4fdb8e9229927ecc7b502ba065c0ca80c514f93f5e31785789fab1b847b24fd38176194a6a9c62d1aa5380e3cc892117d5220e0888e0285132064441828899432b9c6504fd1849a374612e88f891eb093412e88f49943242449985770ef61dfc3fb8ca10d4d24fe21f893e9a2f345c6e84b478cc2112c5a386849f73183c7dc4e078896381a61ec111187a1df424d4fcf8a2a193259aca8b16693f3653285c314a53f2e1b683d107523f2618c8f669ee33e54327864d03d602e410d4f3d807600fc2be4e2580823dc2644c00f035e32240544c7b8c0a044463d45f7842e3cf2271c64f09c617dc4744cf18c5e3892282c50519e13f1e7ca8b009a07143c2c64ceb889624a45498cea972b1ecc5ca4ceb8d0a21ec67586630cca340a43dc44b12522a4c43d4fc5823204a447d4fbb8052027c03b43178d721adc338831699a33eec6688a2a9f8727343a489ca99a333445114fc19f2a238c3f94cd18b86288450f8cd11f7f1d245164e3b8a5e25c44bb8a9311ba38ea2e7c6cd0b9d3ae63e18eb89edb14f47b64fbd835e075a5c2c36d02aa2e127ddc5b714553ee608887c30b161e0c64e4f878c66311a6d5c24d04ba23ea6b6cd6d1b553d1e12e8f269beb2db46d8c6d3102531861268db1070d31563398f86983f00a401b84be94a306045284bad835e03c259cc15d0b563aa470e843c958309846fa49a797ce0a7459c448388de2eb21d7c297075d060624181810f3e29ea3bbc297075e0b123b8cc1f0fc91ac66dc8c5511f511c6238809709ea07820c0c181090626ac4d3879d0f461e845028a6502ba3ed450886b10b6208bc4038195004e2a0c0798db9075a0a6c47d811b022e29644df8ac11dc625aa358c79d134e060424189ab0f4628143d08a651f6a28440ae89930eea1dc43bb8a6f0d62163c2d58a591f722a0c3018c93193a257c4b280f3022222e448089bf044a064c7a38b5b075602fc200842518c13d1e7a38db89f73120c67089a69e8f1dd42a980f318b11ac6241879d134e06044d587a3140a1e84532815d16e23d1c20d8429004e36e41d686b1053623ec2a18587178a143a7a3c99307560e9c6dc829d004e2f9e115822101512f763d08a628907120c7a34acd87562b34557806d0331120e0c089a71016120c5f38bdc8907269c24181811006202c406877117ba26a45408a6d14e61e8c5018b430d5a33dc5878ed31b7629127dbc19b0ada00ac7934fb582ba2dd2789c06d0335120e0c0880b101a39942418be78b6e26a2241ce650d9a1e744fd8be709063c4a7d9c9e30e721cac65d4fb18e6a1ca465d4faf85f615b27d6c157032d3ea6130824f11f53e7e0ca819b02b601ac0544f898246045c47d4abb868a088c55d4f1b8ae6180c52c82fb0b563c6a7c3c29b0d713dde51e8e8e9eeb017c0cd4f7180da02a24d3c9a71e971e8c4fb49fb8f461e844fd4f298066065a792c6db0de211fa4d3c9a714553c6e2fa860b0ad6049c4df4e37955a324a4d3cef3134d1ab60ae86ad02f52f9e3d089a2934f06043ce8cd310262f9c4d38a610b6e05745b88e3708fd2f9e66988130da62f9a6c6cd8d19252f9e0c0879d0f42266c5f38eee9e2f1e8451046ad8a763aa470e86ad12421cfa530c79f0f4229824d3c79f134d3c4e2e58c290b9d120e73285c309053c4644f896a9dfb36e465488fa83ff047c792404583fe011476b4eeb8dc629fa772ca650f4a29ea75ec797052e1ae477f89209beb0a5c4908df49d6f187c11ac619002903060ed81df03f6030411a4eb38a861e6a490c37112413a7e30387e29d33146c3264e8f88de11ac733c4dd1cc7005400b843a9cab17d45ae4e4f8cde1e6a719cc571975383630c861f1975118e30f846288eb11d41bc4db986de3d2a023c043008e16226d2c043008a0e9a6b7c1f30309343e09e8ca184ee10041d3461d8c3a335264fc7a514c531ae3d38c6a9903280c3d48a6298d71e944fd4c418a763ddc2c44c2f9d1e160a603c62915e9290e2328f6b1f41157e29d8a428197157c0654bff8abe3ca2599c55f16651cc62af8730927b157c49e4bf98abe343a03cc55f00f12ede2af8f10875f157c1d741ff8abe07fa5d0c55f1c9d2e7e2af8ca096e3157c6204b678abe3a7a5adc55f176d0cde2af83369693157c6b7400d8abe003200ac55f00292cee2af8b9e9643157c60349858abe261200bc55f002d0cc62af8330955f157c6354a9b8abe2dc253ec55f167523862af88e094d7157c5b349178abe245a534c55f1691))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac5bb82c51dee121c08d87150ad608d41194b47968e01e46438cd300be27dc515896f144218bc5278a270b8628b450c8a290b2e11e43768af70f163844348838b0afa242c5568e570ad63a262fa8c929c2318bc516897112ee2ab446e891f0afa04f47088e57824e3cda708c56b1db206525a3cc8713ce017c4fb8cd3168e01e451585c3145a0d5451486ed15ee1e2c7084e1986f22acc5b04dd18a7a38620eac0710de208cc0ea819a808304b42d5853b0ada15ac6e884f51cae075431385e10446010272bc53b0ada0e1c576824d04ba1e34023843a9c2315ac702c5f5114925be4b7817a808301047954223801e088a6ecc25f1e8d37460968041033535762e180cf80e21bc460e84c308be033a646cdd91c45321e50f8cd300f228ac5168749144216dc3d687bf12df1bb4409496192ca13be49589011c221542067c52b0142033c76d864a89c7093458d8dd088c709347e2838706d636aa111c1190a86055c0cb807115ad01e651184e31456334c4298cd3145a1f0c2778a2b1306271c02f89f709c6289c03c89e7025a25842b5856d09ea110c4b78a250d8619842318a2104461a447028970844728b43e18401080e282468483670c4e322c1f1822288c704b4231496f825a28b43e18a2712c215b42b584f50bea017c4fb82810906157423282551442286447c862f0b2e1b1423c896f136a1a441c5857d17f338dc48549b592ee25d446e88811b0525be31785f5025a0a0451689b5080e282468486270bce25bc09e8e890af926d631786911ece25e44af88b7171e2f1a4b0c12d145a260c3cc878b070e2bdc618883d0d7e28944b08661044501e64e3805f13ee334c27784e3136a0d5403c8bf9168f28b40938b470c1626ca5fcca2d0f863fd42b54b4781e6321a4aacab3152915763d68e970ada119423f8de30b12081c7404079945a017c4fb8355144e1f0c29d8a21191a101c5048079144a157409389b30c162d1a03cc407141210042968a2d06aa1f0c4c18981142a286c361866112aa2fe4450895f00f2395c4d9455d8a76288429f853d0f221e545138a2d0f86260c4098ff70aba11bc2328e8f127e286439482e30d8a357449a4ff78ae23fd62fa8b46991b1a4456c8c8c9b07165c36284791b052556361866112662afc3f78cb488472a94573842312a937ce6f987f690a71eac42944638a761eb4618883d19a101e603c83e90f321e4429e853f087e0f4423182dd00193fc61e88ff107ad3fae3728b8a98d31d44471894d0a2e209a43dcaa515ce0e646f98c4689df017c4fb887b080e28242008a1f138e28ac2718cd3145a1f0c5148c6913ce13bc51087ad18621efc50c86df1b762892634c05f13ee0d5450f8cd3145a1f0c4da8603168f28b478887e690f7287c51584e319a628b43018a2910f6288431785910a5e1a447f5897112ee286454988dd123e1bac634487b9452287c6698a2d0c0628ac27187ad1862214c3df8f09143211fc35f86df0b3a289443d86290b0614b45a3487b8b3a180c623887b12e13fce7858a2a99af03fc66b4ff1840206e2634c64d0aa233c42898c689f7f1f3c2568ad90fed2aae1ba8aaa99d716746754f038db22fa271dce491fa5374e1ba81af1eba0052684c12506ce3c0a65ac281196921365ea884c86170a042564307860e0c2c6e9839698332cb401b84c09813095413488fa816b02d432a47fb8f1a3062271cfed1446138c2c7805f13ee271c50f89b3145616dc2e58a2114323fc44f38fbf0c5e18144c08a15143638ec6848b7b0ff223f448389011212223c48e8cf10ff619342fb81f50a2a12442498c091c413efe2008407141213be7df83670fb20f9c27783d1023204a412088f89fe3287c4e389f718f6044448388ab1b4d34267f58a2d0a5e18bc3028e3b1a2a282463d855313ce03cc6844fef82222a52271c4e31fdb170c5154f719d1e15ba018c03108e5138e51189c7145630a42e585b7037e163c02f816b143628544c089f7143e288450c852f0c5e334c51687c30c063fac71d8f7109c6246c5138a931fa615442258a249fa71eac3668fd29a130d9c2774a1d943a11f243fc6c5148d0006000814e8d53342435c44e3881a103c317828108f21b14678890f121221fc440891900ae1aa410d8d550e9a138a7f5c62f0c0638ec3484fd38cd636cc11f86b8816f02dc7e94fe788ae1a127bcc1af1bba1e440784f67954a2b9c7bc4cd19e4e00dc2b646f785b23d9a02fccd100be28ac7f38b6c808301c40328041025a093412f86f71e4d3cae096819704ba010c1268f2b087615b27f4c59114b13f9e3768a28970b1bb45c24f37986e26ca6d8caad16b933d658b812b087932860388bff88ca1ba42604b85866e0b125b8c12b11f5273e0668a7c80bf017c51148539b621efa08ac77d0ef2273a02fca2b0f5e334402f836516da3c8c35f8cd31bea204c36f86eb08fe2dc408a812d070e25844ec8f0b144e28943e1885295930d943d7865b075204f413b8df892c30f8c13182511e4e14fc7be48538cc2370208aca1f144e289450c8f4f1441017e51587af19a2286c50a898113ce334c51687c315922bdc40986bf0da61b7c7bd8a27144a11fc50c86611d5228843178597126a11e43a6874f17f2017c5048115136630e44af85479212151c650411586ae15243e1816b037e049c4b0897912e2) (ReplayFast.packedGroup 6 0x71c27587e88c0318043ae405580de12fa027c055009e0a1a32dc65b054122ce5e388b319dd418e0d881dea0c3137400a9008a0bf09ec66d4e7d8c0a071209cc1e902710cde5928dff1d3508ee73e8dc9047621f2068c33701a12e260b08b888c1b183439287ea84771dcc11d839a88a704242294dab8f8e36aa82ec363059a2e6a068c06f01a10c3e18787f48bfb17f482dc4390d093d763ed8f5c9ef304747bc4e378bea38da82cca1702260e026bacdd90fe5285e50b83788bfb17f46ba505784c62c6c824505586ca13ca143c39707320a1c1428b7e95b71e0434347ed8b322b6a1f3c7d907ce1fb2829c56f0cde07fa1d8c3b114f541460908c08a09f0f8c5768ff8a09b04040be50458bea4112606c1470b3218bc606504b8b7e1b948234df7802637da733c51d0ad2117c7334e8189022d8c2c18e2b15be081c74080c0a093006412889e0a08f119426084bb019200a403950458196408a821c7950ce6409232dc7af06ca3494052831f1a46196a7a4cc3702064012709c0f31529290e64987170bea290a5ccc7cf033e18cc5cc83be981b292c6068f491c2540ce1b29032a07f16a481f50418206301281fce6508fe3a0a602cc05070140f609a812111f540ee2fc90398e4a1c7447550378fb628f281ac5fd0a623272819caed18c13646223871f094236443f246f786da1bdc1d54d1d8e6a1a5a023c7af0a76011c1b6847f0aba2bc46f18d1d01c217843ee8e230a3a1e6c337843aa0633a3c52ec7dd15a1290652e8a4114ba166451f502f8fba1e6a816c7dd1d1d407e1b6901e9a831e8c6a0502b8302395a37bcd3d0ded408e811856aa05304c40f04df395ce2a943e78df31571409e0188570a04b147477a50238ad2147408f843aa0430d9c80fc3e51801407609a8121003137d680d8df508fd406e2d4853b1bc6347426985e1191929762d1859b14b939ae3908e6a96e3046c5b85019a0322b0c47d501988de04ac2b850178cd61b2c34b8c55202b00dc21d468b8ad21a2c3cd501395ce3e52752c52d1d4940464c58b4f0665403e0958f74a01b16dc2e48a5100813986450895f1cc11cc639887ec9e773cec6e9c61f0c32374a78fc7af2019244636186610d0a24b43f3488584ba244201fc03f007a1a9a145c35d154a22e457384ad17361fd4187870305161d44442894c8d031c7c34047b38f663c7a804c00d002e3532800c1e703d61df41cc4fbf9f124022145c35d0f9e0a2c256445388a615627dac7b10cd63acc6044e7595ce2a940f881ed17320e62708c97d1811023e269808e8e5f044c39747778f661dda1d8c5a7076134862cc8d209b031e8c6c048838302220a65ac7a7196931ee2c88c7a99e316446784c1b8dba306a675c7b51f69140e2818e1088470604211408f813e023a634c6c719d514262848c6880c31ecc0304e278bf239d26c1c7a51b050ec63d883b09b4b1ed47134d21828a34825a4cda516913d8e2e58f629b03101c7df49b58f4a26d221cc4391b01220e2c888829bf31e946fc4c8987d2322277ec7b51df91ac63d986b0967314ec59c4f058f423c12456c18111592da60c08b68996b1b0c65a4cf18f4233c27bcc3751ef10ebe3d983ae9d7b1e3475e4c1b8b6a306a356c5b70d5915563d2855496af06045ab4f7186e2400274dc7a51ee1141601f85049c2b170470a4c0b8f4a302a6e9c3e91ba5387e2d38e9a95831e345604a438dca290a52ac6cb14a936761158e1e8087010c6ce49538302254a7a3c7b51e8d31563d98c5483f314340fc4d4387da350a018c4f9006118fe18c863ea01b1ecc53d41638086058c054500b85b20c92804c1e1012a23ea5e5c7b51795332e1aa8cca964b164c59250078e2e2e9237bc36d07523f2c1e787db0dee0d2a145c3bd04720a2a802cab30701374e6e987db0029400e019801898db019c636500182be06a40784fff8f6a239c77e4ffd837603c27b1c6f11bd201c42868f629ff701ac0cd4ff984c6094447d4911849a24427fbcfc5070d3fd636289d49fdb095413480189ee314bc2c989ee9b5717f43f345558d82155264ac31917812fee26d87db1929270e6d589d4918b1ecc5fd463b918a095c126825d0c7523164e1826304a22312176c7c311762ab45cd82ed0fc935065528ae7095a35043fa4f3b835e030479d80f1012e1e442a28dd29ecf16cc37584c49eaf33344df4f2393c63cdc4df4ed98f5a0d94791826904aa3df40b08bf50a863b6432d415180760542618c7ad0b6630c27a4cad517313d1e2a181610b0d3cde0658ccc9e57112c4b0c9610fc5347e62e8d1f03053b6e12e824d00313b66078831f1e913a6608e812f003137de0708df717e9395e50f8cd30082288c5cb899b0b3e28b43018c3a9147096447c40b58216167c3018b351236086405a88a29c23209c66f88f31d3137663a5876e9abb194c643c62f14412e5e4e08a29168f05cc5154a2f816206124ceca170a722afa4b7c533157d1db627a81de8ebb11442ac45578f9a18b43fb4437886e10cc5178bd71339138e1bc87211ead08d63c887dd0fb63dc2119c4650eba15b2020c041144507560878556808301e46438983046604b479684e319a601047f6856b1456293c24281d51bb108ce02f8c8700f2334c51585c3149e25bc2428b4700e21bc47298d5d183a2e5c2618ae50f121e2c22f87670eda)) (q (ReplayFast.packedGroup 6 0x1f9c5d28e950c0e0bb415b84910ca6084458084091b510bb65568e9506520bb42058b009d5b11e436284a10a8e235257ec7db20591a3612a826911f218bc1b2856f0d1a1a5c5b2878f144e3adc23c86c51366151c48c8e448d1b1ca44ca868d19aa17943cd4ac98c5e04a44cd85a30f5e0d944af896512d22424573892b123e1a44722840113660eac5648d1b027a289c4ec8579118a1dfc84089c694473ab429687950f7a163c3d78365025215cc4c185bb0b7e14fc7968a23143241f457e89c7144a08fc36388f904c627643e1862f1cd62d843308f1d12bd3ab650f86938e923b52323c25f138e3bc4094899b1cca095413488f90a7e15b4349846516da28644fb8a270aba191a39fcf51144d01067a58040825304a477980411e2e3d2c2db83651fb104a608c812911f20da477980410f3e3c5c7a58a2705361cfa744c7ab1e0507c63e287190fc500860f889e70042351648082c992ca30da0f8c16b172e3a4a010c1050b3e183c2ac8215182e1f9c4b58877038e0084659891b0caa02bc55e8e7d03e2259468c875d1f3a0b245154497919623c2164c443144208542cf891b157a18a430786550a26217c08282c9027a05fc024849714323d9c51442c994421eb43bf87830a5a167c32a816b1436161c2d98a190896125c5148a25030e05fc0b98265138e27646cd83b706ca0eb48328d4504ee0b244234cb395262ab46594e358fb61e6a669c7b10a761e6c1b49024986b18bc2be488b86aa0ecc140888b06f12d1e20583bf03e21fda56dc7211e55290e5348ca4945b0b744c2830293730fa45b382d91f35253e3908b6112d62594455892b15b60de2436c0cb1e7604c447c48098dca2fa232dc3650f5e196c6924769820a37ea20ec0130ce61072323cf51144113a65218ba480f301e4514856313ce060402f89c7168e421c020405f93ce06043b489b91456202402f40798ac6279c3238a2514520604019894f04da09c41a78cd309d204dc843807889d328b411b82eb138e03cc4c08a1b142a06fc09380cb1336282462488a1151e22e45738965186a324c75680a709d221b261ad087144521b60c087c306ae270469b85f91042133c475886d112a0b5441383c100a608640d280db1869270620483bd061a1fd24a7ca2b1452158c4f381811d1228a47628647144a266c2b189e7129e047c4d98f491e15253e2b189e7006603cc47c824b13b23c2c39090051749191e514856313ce00cc323824f11f2047c4d98a2b0ffe395c5164647929e158c4f389c71456191c3b489c10f5e2bda323ca2914561ffc516856313ce06040798381151e259471a8a190c8e3a2640480408c8f271c4cd8ec501e6158c4f3838111522f3c0c080331302286c50a85a31d62219466e82111366047c47c825313b22a3c4b288a115ce1f0c5d28c931d2a13a42fc86471f8d38d65148a2b0ffe28b44a78bd31d123e825e9c4650f2a14f47b58c570e52335254fc8651365253e51486df14550b9e3c7866d05ce0b9418d83d28ac700cc1c2838302423e1c47c825504a209042b189d890a716fc71a47d98b52388a30bc2150fb1158e512812111f208dc4e38133136604b44cd80f31302286c50a9089144608542b186171412334c51687d98c162a7a30bc99b1446271c7f989b3042a182c30b87dd07ae06740e2887512d230da30bc9b30c161c8410a898114363fc484287c119aa1fa426f896b12ca25a441b88771256247c0e281c70fda02145108bd31432168c02c90810bf605fc06d84388ac723e411b89c701e6260c2fa85630c2e28244a78ff10f821f6451687210fd225944958d2b144e214c51546178bea266c4d98a23042a271c4c08a1b142a422c54f861714592a7e39087c90fd225ac43b889b19b22a7c846c2cb06520bba845ccd315fd42265149087901228aa842c7db1fe13e9e26984db0e8d3e1e0908fd08b170d542c54e5f808206044f3416d826228a478587c302da25ac5b08ba50fce289438b85f50dbe11bc7b5856e82db12344e387c30262006c0c08981143628544558379142e0e043c18e6912be25a472f8909123e28642df84671f4e15c429d85f514421fb4317859902da15e2734ce951cd1397e02c85a3115630544fb87af06f20d643c08353111e20dc00d81811302286c50a895f12ca2b9c4959081144a11bc8418a270d8a0ae415d827f0656397c6b78f86a1071b7c3358b6514bb1ca439a8a5d19a942063638db6891b06043768261144a1c845b0895f12d6259448488ab12560de460a87810f0627dc73586870f5e2db40bd8f7b0b1e288450c862f091a15da79dc11f1e75395e0c086ed1daa3bcc3058c370082395c4b58969133605cc455891f0206085454a87ed13ee28842d48b6c97130d945c4507f944a28b44ec8a090e422a327b0cf61032d41f6134907c9b130fd46c4507d84aa10fa75bc1330a7e15bc51e8eb6a0f70954134843c82cf07ec0b35079925a1a2283bc23f04860ea2116c22d17ce01026b7c1e91add41d606c8abea0e7156c7b5463b95da18ea838c6db20df0a5c46287970d713cee1f483751e753dce30c8f729bd316a46f4817b0dce3c946204ca986e232a26d8c5f51b6129c65388a949a3b3a3c68e506d89f61d12835c6191ab141a639082f4a0cf0ba404880a8a0cb07d40a848ad828e22b24cbc8d509411d76082899689d7) (ReplayFast.packedGroup 6 0x1ebc027836d01960fa479d886d11f202547b9823b08da187c39c8e9703c2077c2808d3d139d08ee4c18cd5126e1f6c3958303068a245a0b6c6030f461f0c317852f181a051c5948915081e103410c89131216211445b8a93080a042411d40419de6013c4cd804113ee05b4023c4211b36271a020c0471de628a4027899b0082276476a87ff1e161ebc171901f1ef626cc3058215056e013c4cd8a2516c225a448f87ed07f328842d48df485c7011c779804f133601044ec8ed51e16287c1fc802105170f944d9416d808e3bcc514804f133601044ec8f0b0f863b541c4816d144a2d844b282e313660f948108a1f0d26288414583fe8847331c47c43ff8f5a013c4cd859f0c0624ac4ec8a250e42271c6958dbb09de289c50c84430da612042d984bb1d021d9c66442e396c225a448f8965125625ac41b895f12660e24027899b0f86260450d80210c16085450f87ed14421eb47418de908ee271c6778a27090228642d186c700b2219484085fb1baa36440c280d5087105b61c48ef31452013c4cd80470dbe05b417186470b5216fc0fc8a211432097c4e382e79fa61cfa0b6cef3009e266c02080471daa3c2c50f802113660f941348cc702d90b8e09a812102db095447c404793b23bcc514804f13363c2c76a89e720562e5c02389f706aa386451286df02da05ec510416d8dbe05b42df84e908ca2f4c4b5856d1156384a0b6c1470ae60d540c087c3143239240608a270f5619ac35986b90e9609dc6df8ad9073503060c081470b3218bc23c857d1226017e4558c14808f3bcc51489e72056013c76a8b970ffe3c2c0c0899b008227643e18981143628541b687af091a0b9c1ff816d008e288431784231432392402f8a250dbe030451384791c4e0b8c3ca866f11f2047c0d780f1027a15f4489890b12122b4c4558837155a24644b987e71cd23a541fd86911f2a181c50b8b01020e04e2023c7af20563dec023448d8f5e40ac027899b0b463dec50c42e78f5e3bcc514902b1ef60b9a229c92d1fc1108e2df8b73138e1bac3d78b970f8615cc3178423144a1c845b0894f12be25ac4b28443115624ac1bc83811a561e0c0798a271b8e34ba211c5bf16e61ebc1b6904b08ca420c24242e79de628a4027899b00820db476a8b972056276478587c31432011c5108e490c5e017c51280c1144e11e4171878f0cde0bb44d9816d11f206bc17383d685db085475c42e38dbe1ebc1b682e314ba1a5a171c7af06da11bc57e879b15a214b429f8e8f1a0223e439482e30e963262060c6df0f5e0db4841866b177240c202fc7af0e422d844af896b12ca2b9c455892b0d220de417a84010f02289c8409071138d011e50c902b0b52011c512901b16c211fc4b58965168622ac49589c706f21e0484040478a7616a43d7836d008e420c3358afd0f35013e0948e5e808301041c482ed14521ffc50489d91e161f0c76a8ef31302286c50a804f138e0fe406089e700be06045e68357114a228445488a7151e181c2fc88b915ce2f3c41789651a6e270483f8e691d2a215c5808219065613a402982bb14321b142d18eb11f823e4c07b8d4887f708647bd8a190b4605ec28c8d5c87f33c2c3e18a291daa3bcc3ff8a1f2056180c2cf80210d26279c4d98a211aa2331c618803314322b6c47c82551449013e0278a1f205600844f389b30517331c7e8404f8dda05ac3d7817b1ef6290402789e70183158c6a8404f8f5e3dec50c86ed02f62b8c78b8a2103f205cc72b89b3091a23e41b8811f009e10041d5906f027a34f451380c108f217d45fc8c34809f0d5c348889f12f101065148a0913b23c2c3e18ed51de627dc020835d080e266c2488a210f5a0a2c4e3804f02e6279c81585a9057b14ec2118e6085173b545048a291de601044cd849114421eb44fb84071e961ffc4ec8f0b0f86366c1458a1f0b5214ec15e89e7084622845e6428b93022854010828a857b01044cd8d9b1412124451089f7080e0d747a58983057a16a429d8a251862191c50c887b01e604cc42e8a9e85db28a43ff8a0913b23b547858981142a0fe41fd8129037e266c17689f71e961244510804f1b360a2c50f8133057a16a43238a248517101c1ae87c30c06167c649895f12ca2a9445c8ae71202357c5ea8bc7077e0ef482e87f5188e3e742ee82d11036114c471404f9daa04a44cd849114421eb44fb840706ba28a47a58f0b0f863bcc4c08a1b142a271c0b98de91cee287c50c86ff0c06324c4af8965154a22e4573828b11b212b41de89c10fea311c027869d0d420b4467c84a2892327dc6c98dbd0842271a15ec9f7080e04a44cd89d916c20af44af8a21154a2b9c3d685a90a76311c6f48629138e161c6cd8cc485db28a43ff83f913b23b5478587af05da287c7bd82b7143228943908b6112ca24ac17a8a270da605ec5108f1715910bb651487ff07f204a44cd89d91e161f0c76a8ef30c06167c3498a21186228641768adb14490bb63ff83851db10ade3d78a290dbe1efc2c78f0b0f861ffc76a83650252266c4c18981143628547bd826503f205ec03c8a1913b2288478b825f1aa2288c31789c704aa09a4346805911f2110c34780d30f362bf450483fb037e3dc47568a2717721acc35c8e8f0e961d5472182770bae36fc05483ab12f225c44bb80ab027a22fc4478aad11ba247c2bc8c350f06))) (q (q (ReplayFast.packedGroup 6 0x1a643af46f38d321bca23fc69908fd263e54387fe8d971b2c3ff47b78d321eda47cc1db07e20262008c62f10a5003e10c8a2e800f0044003800f11f2264c405898e862b26a44e98a63062a280a4e8c07102ba1d645a28be6939f16dc63b45678ac2159c0cd49c788260db41e849b38c462dd4209836d06620f747e48155044a2f024d2c9a5152926763018b5c9337089403885b50335117622e802306fd265e2e08ca08eb316d463241c9839226e2192c7c720690a361b9843117ce088414682df17f61d6419249839ba6076a4c0c3df0826262249bcb6713720b640e58302925b14ec2d5856a87830d5c1e049178302267248ace6911b3285c0838380916703cc095838116262a3c34b89651539228e2d1805920811ffe3ff8a2691231b845c5487b86d62c72436c7c70bf21f8a429c7cf160520f63a8894d0c5a18cc28488e30c0e195410c88269027051c7eb47ff8ffe29e2400c60517b51ffe4058a7a809f2404027477186ca004c0aa8d1707551da62058b988e7f0efc56387e48e6b224416a4727812a40a237fc3e913720772376c7290e6a0032375c5970a32193236fc7c31926404c4af46d38fce40ec3f241418af215dc0a08a1c81770864029865501760aea350c61f08be319a346c0710b561ed40ae8ea916a633d40cb460d9d2a18346d588e48ccf06041ab87cf157d187636b8ebd118917762a181570b11123624687fd0efe33fa251c7cf077e2e6c0cf81a119711086251880b084112460138b6e878b0f1434840478766011a210ca570922214c24885c313a6263c53c84210a761eb46898f0b1c2a29cc3e185dd140618740968e9709d217d4323cfe10e422d5230ec9d3202227c22eec15d1c062b32210ced514c6108409389bd1e16158e348855d92e214065568c36884314044f88a6313a6124476a862f14f21e7c2e1898f0aba0ccc50187af1ca23c2c35f86e5188e29cc4b8866112522ab46db842113c2110c4ad85710bea2d745078331082610b47e5455d94c63b5445889730d223c2a280ca630922274c280812d09d23b5453c83ef07da2a044de86910c1625c44948aad1fc21fac53987170dca3d92280c12d070e2c6c3cc82431c2a3bda274c9e107d6415a248c8031502170c4e98ed509d23994248853b0d5a280c28089bd0c16334409689f109df0d541d988a489232a0476a8a450b863bbc5ee862f0d22165c4b88977155a2374248813d0af214b427789bd0a03049c1128fb689df30dc54044e99daa3bcc52285c313a629e43cf84e91dde18bc348859708f226d44b8897704ee0a0455688dd140630d4311813d141e39cc61c89bc89d311fc2e189d3131e05ec29d87ad15e2187437a855d107a04f450180f313e20ecc5b444a39da6170c5278f0910163c2c7798ed509463bbc4fa817b0a761eb473b8f2515e2160c0ad84dd93a2143a251c5c30f3e293c2b98691090a25c44bb8aad11ba033c522859708f230d409e84919ce630dc4de40cf949e170c5b980ce891f302c55382f4891b34fc3fe447580820dfc223844f1142373c79f4423803e035440e44218d0a198453c440588ce117c73143ff99420984127843c802f137400b800d002a10ec21f8568822b11d408a87810ee10fee3e78d7887f3200481543f58c82204a1f1c60f0fc625a40828ab10ab10d1609e852d0b110b9e3e48abe857b008451542b7821232ba11dc52f17e61da2028c4790d8a0a041aa818106f222844538aa5126620bc5e3839b0d4e2ef4207840d0292199c028404f923a1fb2023cda7114e2a5c41786c70cc234b45de848f0d0901065a5837e80433bcc02080472056279c1318f0b1daa3bcc027899b0082011c50f902b13ce08ec01089b304a2108a010c021133508ee1fa8021136501e607183d2808f3bcc027899b0476011c7a589f700823b5415b89e7057a2824248835d080e28843d68e831bd211dc4e382e700f211dc29d85a90c8e3c9c51284811166289a173c53b0b52101c4c181350c8e15b4512844308ce28646f985a300b21b1c4cb42bd84a2098c1f18aed11f10ade11d89f706aa3bcc027899b008e3c2c3e18ed5056e16fc1738a090922101c51087ad05790b9e15b85bf14523c2c7798ed5008208ec4fb8355009e266c02389831ef63d24452878b208a26ca15bca291e163bcc76a804104760adc51289f706aa013c4cd80471e961f0c50a8a19068a282417389c70d8e01644c58f49114a11d445088a7136617d430385f90e322b9c417886d177a3a5c6438fc085cf01047798a29009e3c2c72b82e713650d164fb8355008e1f0c4c18491080e28842d4853b10f63982173c0cb1e76228a15bc04f0dbe0adc12d8a19009e266c4fb89c7207e07e41738a20856f1b7c12d81f9209508ee779804f13363b54785823b13660adc4f38b971e910ade7798a29009e266c7858ed5047626cc0108a1f042a182c3d787c30ffe0adc7bd8a190b462bd431783f8847728a47858ef31daa010468d89e7205608ec5048357009e2e5c0c087af05d61f0c50d8a15114a0de430385f911422a3c45c8ae712ca27041a28ba50a5a14ec55f8a210dfa36fc393866111c50d164f38b97133601e41ab81810f86260450d8a15114a0de42fa86070bf222844548a8f1d2e15ac45c8ae7123e259451087bd1a6e27046df83fb1af62e92171c4790d8a151c45083788477) (ReplayFast.packedGroup 6 0x29b427b89950fb215a408f811b14c6163c4de89a9138f18bc176428d8372059453f863513e20a3420987af0c46203427883ab138e14fc65480e91d86057c31e84f70be635624e3c16507560064473829b048e274c5b28bc107721e443ee89a91ab2049c4ca428d82ca06e453f863513e215245018ecd076626a456e89d30b86293c20084f115860064146824f0e850a36065833b051918d65768fed20920bac3a1430f80322524071863483730c3c0dc470b8a761ec43cd41b98e1a1c2c4e3854902ca32942008add09b606e476689f11502280c38b8a4386aa07467888ba483732bb46008ff082cb0dcc1ba8018811b28a40dc808d09b61c2c4e381d107ae0f3c3c6879906ce105c2008a03001215245148a7f15ba05ac76681651daa1e8c320850f181a30fc53141d1945206e40e8808c93a31f84384cf0b14fd074618780370e2e1c2c4e38a03150232e44f889d10f861be40048ae9148617d430d8a6d0fc6257c4b4890915ce247c384879903a229fc3d18a810f86163c5fc898d146a16a42df85c314c629144d481470e7a18bc61a8dbf081a15e432684790a6a1422384ca810e121c2c65284010d22298c29d8a7f0f5a1e6a521c9571f06290a574c4db210a1e644ab856d15fe16ec53f408d837228a4187808d00660f3c6588ae90f32255c4ca85e71ab12ba61e8879115d1023665c89f1080229a42098bb5137a04c40468f831ee613ec6ac4cb980123fb41318742976b280c54085490e2e0ddc56e8ecd02062ed454a4add94fe10844d441b9945206e4187c80314fd0be6187895283731c3451482f903722b7427d906a95bb04c417c8a030f461c346588a810e2e3e0c4ab857114d23e142c78d5909fe07841128229135229b42b7852d0a76298c5d2814715b90be63868cb106da104c27882f8996311bc27b8740863740741c342f980120c6c2b88a7f0b860be218dc009025629fc17cc4130e1a1ebc3118b7506961f640b382f9086106e6540870d0016002438b8cb108de0bf4836874505ca134c052831b037232e4662813513e1331650189d1976a274265cc23512ae0f4a658c2fd0e852746079812b152a0ed44d440a394d202a40518430800f001c4e84699800e1a620e4c00703910a36003828c926f001c49b48b3800e22ca37fc0070dfd08b6003822c945b001c5164caf800e41f2521c007148526e600389b89753001c5d44405800e1012650c007202932660039066990f001c8044c77800e408a633c0071be5034600380d0972f001c5cb4b6f800e2dba119c007046531960038f2c970b001c5c2493f800e24fa1d7c007075d2f9e0038be698ab001c7cf49a7800e269a3bbc0070eed2cce0038b329863001c7be4bb7800e2eda617c0071de92e7e0038b9e96cf001c5b34c1b800e372a511c00714452e9e0038d4c9293001c4a44a3b800e28ea590c0071641250e00389428877001c21d4441800e110226bc00709ad2d460038b5089b3001c26c443f800e10fa4c2c0071309134600384d095af001c56b4331800e0cc2557c007155d2a6e0038a9a924b001c49248e1800e2382535c00714d529a60038a689627001c58940a9800e02a2574c9951ab21d046458ae895130c4c14f4635932a3562278c4fb19163562236ce0302ba009a1e6cbcd13e10f2e097811d2091023e00383e909e213ec04a81ab039a2c8431a8a8905b20f341e5808f015107f623681fc807700ec5d34bf98c6607ac3274bf38b7e15b25eec80b0f7a29ea5eac5a70b052f4e3da8beb02ba16c468140558dde149402a4bc982062a525decc2f0b1124563e189149773183c0888bb106fe22a45478ab112ca3aba5d8c77d0f06304a4d9c3db14211a6634c89b2851b1a6414647718d321dc23ffce890ffd2ea666987fe8cb71a6432d461d8c3a1ffa20ec41d0ffd2e7634c8df68def1a6437b4b999a821ffa5cbd0430ffd2e565dc87fe970f3ed43ff4b6fa02e1ffa0bac1750ffd1ece3d987fe918b23143ff4b699e861ffa18bc3170ffd2d9634c8fca8d531aa43ff4b639c761ffa2e7c5cf0ffd2d6e7e987fe96ab387c3ff4b4b972a1ffa5a1cfe30ffd0ebe1d787fe96531a647724ae195c21ffa560cac10ffd2c7675e87fe94c31a6453049a7934e1ffa358c6b10ffd2c0e62a87fe95b3306c3ff47778eee1ffa356c6ad0ffd293e52787fe9187230c3ff4acd96861ffa564cda50ffd295652a87fe93bb27743ff49ff8d3227fa503c699140d26ee4dd87fe958f2e1c3ff406180c21ffa553cba90ffd12be25787fe953f2ec43ff433d867a1ffa54ec6991c512a1e65887fe94f734343ff4a7996ca1ffa52eccf70ffd0c8619087fe94833a8c3ff4a2f9d421ffa35dc6bb0ffd289e73287fe944b36cc3ff4a2396b61ffa510cda30ffd28766bf87fe943335f43ff4a15973a1ffa4fbcbc90ffd264e5b187fe853b0a743ff4295852a1ffa148c2910ffd0a6e14d87fe890312043ff47558eaa1ffa3a9c7530ffd1d5e3ab87fe8ce719cc3ff4297852e1ffa37ac6990de91b3636687fe8f631ec43ff47ab8f561ffa36bc6d70ffd1b4636887fe8db71b6c3ff46dd8dba1ffa36cc6d90ffd1b3e36787fe8dab1b543ff44878d32121a150c69905410a8e34c82a28d7b1af43ff46b78d6e1ffa35ac6b50ffd1ae635c87fe8d671acc3ff46718ce21ffa335c66b0ffd121634c84848ebf)) (q (ReplayFast.packedGroup 6 0x1fce78f8ed68fb30fb460047458e961af2173c35d05cd1d0e1158ffa86270c4c682474186ce0f6c1c346fd8456288a352c365168a36745f38aaf184e064a346c6d90f7d19d614b834917222abc30e463588ca01c44cb824f04c212145a8853b023615b22bdc66f0881151e76a8a6e85ef261459082f703561bfa27fc60f0fd513c6415837e89bb2c6c09685c3070e1e641b48ca10ad912be5138c2916b512361db830a88f71eac3398ad10181102e29f8cae881341ec090823287ff12042ee43cd8b4e264a1bed05d09450d463c5879917ce08ac20c8a9a868f17041ff431b8d1a11fc754431994d20f4a187c61d00d62aba17fc15901510b8e14d8a1918e20ea214cc033026d079e0f3817b1e4a16a43d686e71de6406a0f3c5a90f5a14ec0bd81e70dce3c946208de302b63bcc26e40cf825a24b2007c549027a003c0f385c30b7e16ec4d48a451c921ef406741eb8f9e10243a7848c819f04f40f38a63028e280c3d78b75141e2d1478580cf079227c40088297095e2c741d640cf94da04f40f38a63137a033c19e400f94ae04f40f38a63159a003c3d78a03028e26a473989bd101a3c2c0678ed4801f04f40f38acd193e298c3df8e530d7e29147858ef31daa11e42cb862f019e26f400781eb0a8e0a620f3c7ad0b5205ec7928af0819f15cc24281e70b7e033c5b982999352051c50141e78c5e1e7c3e18a4508f2079c5738f950fe61d3414c41e792be30da007c95f1232291423c8ed50c5e1e7c78587c31452003c4f78e9b186a18ac3c18c930fca181c17f89751102079c4e986c51b0624d413f82e283cf04f452b81bf03d626a40a381e71406283c184c7af008907ae2e18e728163331c76d400f9e161f0c3cf8ed50c5e2b4c4b987f30e9a28a42b989190fee07ac4af8a4508f21a4c52b87e70c5e1f0c56989731f2a246446a85f50bf2181c0078d73135202c428c85c3024e0df424f401188f23b542cc862f0f3e3c2c3e18a2905da0d5c4de86931c4e295c008891912be2d743f2860703ce30d44898ad3117e25cc5a389c10fe61d3400741e7937a11e4317879f149228d409e814714060bfc4bc8975117e22046b6840108120e9c0f382770e9a1bf435542ff8c5e1e7c7ca87f305c71d340f340119e161a4c52b8ed50c5e16641bb84790f3e1f0c514890915ce30d43fb8011027a100450183a70a8e1ebc171828f0d820eac539837104c20062171c9f106ae1ebc2cc816b0ae61214317879f0f86274c1dc82e3148a16fc728904b0d7e29cc17f8661114a228455f85f51d490b8e1dc85990c5e1e7c171400f8f8618bc56989730fee242448c8913106e28a45248a350bf2181c4748d73118208643298519148a003c2df8ad312e6244c455801114060f245b989f113a60ee45e6400f9452283c20883df0712051c33a8ecd001d07ae200879f0f86103c2058bf91406283c30187af008a0f7c52b81eb02d61bda0f3ca35149223a452b859703ce194c28c8d73028a07cc56e41e7827a29244c6820d03ce211410c89a90b8639c214cc60b0b2e18bc75c8563186e389c0f4821712d235cc48f8fce849318a43178de314c507ae3d78b750c46104c1b689a90b86055412381eb051e2a6c8078018848f10b41128c9517cd07ae3d789a91e162dd40ac81550b862bdc2a48add0c46104c1b6880d14da07ac14c8319003204ac0cd802b12b6371c5688dea83d70c244f88ceb14c618bc3e18b7502b205540c083bb071229244c680a90156403c00c829b0492091c18780f3024e26f43058c370dbe257c4b5884915ce21dc0f581ef03890c3e5ba815901520554209836d0336031c71289810dea2efc57e895a8613104c1b683db20ee0c6a17fc3cd07923b2c4de40b39e163a4c76a405b93a629244c689ff00b61abc17f405b93a627fc33083b3149226340598a95008e22844538aa5105e2a5c7f3805a8167274c4c588a1061e229a02dc28107660d540c0839b066607cc5e18351061202cc02d430f93a62a941998933196a0c4414083b306aa06041cd81f313fe1984524898d146a20bc54b8bc306a234ac3428c7f016613947108abe85ff0a0433083b306aa06040858b57152a34b4641814702862284453847b126620bc46986a506a2014c41342df88ee12042bd8a62851b167c76a41b9868e318a046ca0f13a20232060c01305b6032c7f8408d945202340dc82ff003203043a082530e890306540808d0c6a27c451482ff00320a340dc84fb09ee0b7c187858f14fe1f642df85c30b76298c5228e49135234f4536862f05da26f406587430cde13c43d587af0182280a278cb75140603045ee430f89ee13ec540808d02ca18d44f88a2905fe006414687170ad2388c2b8879114c603cc53f8a291daa2e944af896b15ce22ac3488a950802280c1e882470c450b7e27b84ff09f62a0438b8a7f0fb2298c5d2895f12d625a457388ab123e0c3c2c785c30b7626a453686910c5e100472283cf137a0b7c5b381dc861f15a42b8879101e609d454a8a0285ff059431a89f1051a06e4009853f061e29fc29f8a810a9213c4200841315ba280c4568d590e8a1f741eb82ff15d2186430989bd14da040c4aa8c3695d306042f986ff0c5226f40818a951c962282456c53f09f613dc4ca87d90ad203cc08f8a630b1e16ec4de88ad042a29b2278c53f09e20f4c3ee880d1ab2) (q (ReplayFast.packedGroup 6 0x3cc2e681591666055409e848908fe0e241528a39132229946e689c311f611e44f98237049e2ddc3178b3d14ea1afc485890f0cc237e449488810d063d4c35186fb0e9e11d41ad8288866f1ddc531833714ad2d0647d824f0de517365a28be71b9606646d98d691b662d145f38dcb0326299424485cd16e229fc125824f1682278c53a8401078a2d326d9c58f1b96170c6d985c89b970afc0358aaf074d36ce5a28be70326202c52b87af16a60c3c0198da9137a181453080f314c611e46d5c62f1c0136a608b8018956b2c2c55a8a468aab15545234da580e2171c0cc4da3901e366e4068a7e99371d2453b4c759dde299217fcbe70e860bfc0ca4a7796e22962506c60f196527b658a8a1114ca2a0c3e4849a806b00d460d49df869229fa1d7cdb914450c3e1d7830f00d60b0c58e8a228eef27b453b8a0d13be316c053430f8eee1b6c1d7830f14fd287e38b8a78941f21a40d3443f8a7e10fa306caad20b21832467c8ab17991fbe29f8467087d0a46339829114911a7613b86bf0e961a743d88c7482cb1e6470a81648f97171c64d42f7937a278417b8a0e829314dc0a485788e0302e410d864e8d3f2b9c34f847d1b7e233c3e588e88d3f1fbc55f869f0e01282e4848b3c8e031c0423e88d111c928265058a1e93630d24218428b93620f6c14549b193622822509c5c11509243648687ec805b076c01681dc80f3039403c40b98172193a3bcc6fb0ea10e3e3c1838f0af11a7e57389090c5e1dfc2bb87790d3e36fa442c7c30f9e26b4509888507b62c6a1f2c5f507c9275e03885c10335221644289d69b232c2405cc0b90c9936263cb86b49aff1c8408a4d7d852e1fca6bdc36b1d6535e60838a94836b0dd418c81b5015135b65f3819a839b07344dc4c1794760c62565c59f0c06042c565877d1bca305a6b1c3b91d25357e3668c758cd61ad2616c18118592e7e3da8aaf18ea2e7a6aec75902ba08b453e46a582320554352402380460e021f2c3e5189d35266a48a5691ef095458d826911ed282e1ed8a0a9aab29a41e84d4d8342068c5484bd9824a2f626a4ca591016287a6a0c7b10902178a69fc0a10a152a6654c9068960b0a041ae83b71c5e2c141cb4d3d8772272a698c60b114916be2e285af1c9119a62678a910cd241d2697c9470ea134b61138d889a53057453e4d1d80da2abc2794d1b825a334268bc5ed0a1d184e29e8613150934360d080f50389331e1f68cc697ab0d9478f879a93933e944e481de97532ed400a81b10c323e925cbc7b10a762f5222cc4591196239250dcb971751279e1fc89e686fb286c1be46d394361b4a41eca1b1079245650d891480a3286c028416d943605b2306ca1b0c19185e50d86168947286c2514d03943634a22feca1b0bf933fe50d90389523286c5484cfb9436416a143ca1b050d054650d81508873286c21c48499436212210dca1b043500e650d803899ef286c75d4cf5943633ea66aca1b1dc1334e50d8e909997286c7054cc9943635b2662ca1b1b9d330650d8da88807286c2014cb99436358a65bca1b1aa92c0650d8b00996b286c69844cf9436133a40bca1b102d208650d882091d3286c47448eb943623aa413ca1b104d0f5650d83d4908b286c422409d9436027241aca1b106932c650d8cb691cb286c4724831943620c264fca1b19812dfe50d8b7e8cbb197452c4c9588320a8611f82a0991b0024009826a99072da414b8bf51c9131fe55783aa98e31d2c1fd43f990060fe2634c3ab02aa1ac2633c2550242134209bc1bf026d30fe4018ce0978b2b9c78a46a78f020e4435345e98bd22f122f7c5ef0be21e6a346c7ab0d1930d61178194984f17842f48568881314ec64642338d9e16e420484650466130425d825f04d204b47ad4c0d8d9e19ac5c54bd589022f5223aca1b08e901461d98050850f1e9c14349758f46319a3d2c6d912e905b671f816c83d71e940f542478852091a451c3b911451cfe3e4873e93831f3c4e04b478f9e2d1a538c3b514e12f0e0f49000977f286c6344289807a0a225dac4d31a392e663d48c0c96e71e8c73a4a4b8f42292a31ac5c10c6927be3d289ee96cb0ee47074b3d8f4230d2068c09f01a12bfe3778afe87ff16d41ff41b9845606e21fdc7a307f5214e3d18852949b0ed466548118c323db2116c0a10459190640282bc8c7b190440845cd8c8217322eac6410ba9174632085d08463190411846278c82189a312c6410c49174e32085d28a171904285452b8c8214aa293c6410a4d143e320850e8c73190431e46158c8218e22a3c6150a8d195e32b85468c27184c2a3422f845e151a2d2c5a50a8d196632c85468b6316c42a345c78b8e151a291c5230a8d148629085468c37186c2a3480f901e151a2dec5bd0a8d17262e485468b5f16bc2a345bb8b76151a114c2290a8d201e40385468b7316e42a34a498f62120435c45c58b8a151a406c80d0a8d286e50d8a4d1016292257fc34918892ba63708997171507f60fe827095a30d4c1ab879b0fba2842537c6b314f61c1c53c4a6d8d8604524ffc5150c0e19524e8c407173104e609c8ede932f11942e08b12931f0d941f58386930724dc21849758f5a12045128013177913c661084f092ab173c6148a26861f0c3c4c748d3835e260a142c285103522b61ab88a490570d5c3e481e103ae17d40ce8b3d16b9) (ReplayFast.packedGroup 6 0x1f844d58a7f0dc63bfc162824f1f5236e429f83a90f12187452380750b3611e40628431101e0ff42e98b3d18ee36c4485461d9716315c23287170e523b0c0538015020618644df433797ea3ea217ac9f30a9206044d5899114721984390833714ca1ed476b8a1106ae1f2417a8927126224ac45c8abf1156259462487e90206041c07b85d9122e21e443589fd059a35da17ac6610cf20bac17a8683148e1afc77f833f20ee09ca19bc9f313560cdc6b485b1074e04f42e6c7210cc206043178e6b174a257c4848ae70afa1a6c79845b188020f1219bc5991ad109d64ea8a2b01da0d444d5836504ae097c4e1824d13c629d4330827514b20f24819903d0a7e26fc1ed83ef14222a0c3e7872114fe0cdc3f4896512d224ac48f868705ea1a0c2218a470d7e15b419f85b907523ad410a858f15790cde81983ef15060f244df82898c16203a13ac9d51456270c5fa8a6504be29d412b89e301da1e7c1a889ab0b2a14bc1448787198e26fc08283371aa2038407183a704ea100450887cf0b622a0c4038eb5042a181458445b18b2a1c84797433787b60fbc5088a830c1e1f3c773428986a226ac4ea8a2b13862fd4532859504be29d4076879f06ca34cc1d68aaf027a0a2419b8a468a4f1bbc53f4475842a218c61b442193aa277c515433f88362abc5998c4a83cb19c438a40ed9e3e275414b835114fe1b5c0f28257067e27cc0c08a2b1afa19d46128b1d0c3a28445238bf519060eb42008a651a4a392453a80ed0d6e1f3c3a5880f0c5e174c3fe8cd112e2296432e8a93164907964ea81e506ca1ecc4e180e114560d9446284251aa107964f189d514fe1b5c14b83511356264451c89f3030207945158d7d0cea0d245088a47163a0b1477f861d06ae012403a84010156108429d8bf5101e3ea447d85a314ea09145818a19159211dc3a5847506fe03cc66844758f9e228445488b915ce236c5cd87fd05960b4466f8cf9088e127a210cf1f15c639245b4827283cb27cc0c08a7f0dae3c7c14b89ab1322296432e8a2b1afa19d41a48a11148e2c741628eff0c3a0d5c2d083ad009201d4200813d06fe02ac45088a90f9e22e45738bcf077e0ef40bf81e505960b44413894d0ea21fd21adcc7b02222daa1a8c9d5000e28aa191ce490d79080600980a50f161cec0788201074d0c6e1498f1f0d6e2c74191430f8e961ad217fc1a3033e2c020c7c11b162106260178986802f1f0c78740078312001c00b880b1489001e3d7830f00e2001c3788e531012172c2428c188313005c523818f044a062409389d68313063c00b8a4714b2062418d8f888313063c112830f03123ea453a8661054a270c4f98017148e001c594807106b61f2c0ac8b33130228441ab835113120bfc1f983f11506278c30187c90e423b721a8caaf07460cde5c88a7e85ff063c00b8a4700e20d6c0ac8b33130208940cd87cb000e26241f989ec831f0a940c489c313e6005c523800714ca26fc19b8a11031e29640888c4911522ac463d8da2831f005c5238549031e0c6c53b418f802e291c2e082ff0526063a19bc189002e291c19b8ca111f60d4401985c105fe39bc6eb4351831226fc15289c3002e291c0388c7306a20d6e5a28be703250d4600b8a47000e299452c852f054a06244e189f3061e2ca409e8da31fd218bc63d8dff0af10cde00b8a47063708fc0c7caff14fd062600b8a47000e299403880130d4a3aac0aa89f314b22d145f38da50326326c079811701c62a0c4df8c7b120e22ac6248a1108260f845ac4017861e122423f8017063605743da8ceb168a372c5a98a1117ce06640c9858f0b6e16c407980331472264452c8fc51f1236e447d8fff13e626fc5cf80e71e82100420d818106ae18140558bd30c520dfc3e785d7114222a445c8ae715620efc3fe8559033e1d343a784451601005e244830f0b9a04f40aa81591666005c2c7818f0312299459484791f5229d41448a590b7a0d4447d824b16ee278c379833716790d460c4825913c6005c18785cd027a163c5948a6502aa3ea453a828914b216f423c8b3d14fe0cde485892920d22d32161c0ab06f906262e6815510160624130824f003106262e6801710160c3c53085c30b1e04f40c48a7314ae0a2623c8e0718b9062e33086c119f9062600b85cd02b22ccc2e48155061e3f3452f88f50896198436089e90d0a24bc4958ab112ca2f944db8981100628444ce8a66802f17340ac8489061e062c00b835117ce062414982890f5e1b9c5c28cd114c629cc7a78a568513062c00b8be7166e08ac55785cd03120d44112822f02aa0c3c1528a65138626fc4f982c31536239c6dc8ca104c215b41448a74858711e42448eb51106296453f86e319a1062e2e6815509120c3c014806b0586062c5578b6d1b72299447d8a9b049e1e2c53a8f2705133d3c52c40178b9a0564599815509120c3c0cd8033066e2abc05484311b462cdc1c2828916821ebc4738da9002d0cde0cd80330b9a0564599815509120c3c6d18289066e23ec5a08b76866f368c144819b006603cc18787af0dce2db4160862306b6049c09288031b52092c19b862f14c50d6e2e68159166600cc0aa8489002e095c12684d106b5005e3d780330b9a055409d85491006005c473840108410d6e293809b18c5005e26c84d709a2189c00b42898336202c1878a610066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c73d44a58d8e16842258a9312522f843f743a780b21b1c2d0844b19da129446b8a9312522f841d347ef874e15423ebce470c991f5602b88448c730d0c0b7449187ba05ba204c2070c72143c26985e10811081e04f8221040e124201ccf9305021e9c1cd84b106be10342078cb7007239fa3e8c7c30bb716743018ada828b11e44f7857d0a6a051458045d98bb6176432647cd8c5a385a3e5c7cf077e41746a647b3832a3d7c0cb43238ce60a6c78f8a1d06451dde3c887d50fae10142b7473b8b7e399a39acc011b3204cc79c46f39342258c69e46e79df6296235ec3771d8e26aa352c377099b19dc4d541ef86ae133416887d107820ef40f7881a8d03168c4d546578ade195c2b8437d8f6a0df233ac041140919663e789d08caf14ec2e9461d8c5204f44614613852a31122fec211081e13ca2e8c5c7045e066a2e6c60b17b505a629f853b02d10e3e5528909071e0e6a2d2c12d00da35b22c3c467026a15b2147c7b1051d0e8e40c83a283a319ac5c5871703a1155629d85a50ad5149e2dc861289e7050c5b9863303ed131e11b8b7e896f0d741fd89c117361c0c11c87348927080c68b448f83e21f8c38f88ea884319bc1b9879a874f1dfc29986810bf90e961b0896e874732dc65c43a19c4a1d620fdc1fb01510cfe14b86dd067d0a3e29d85a7051d0df61b78e4e866f1fbc2b842c1853619cc36a8a4885231b7414842938a4216e411984851fbd086e31687cd1aa63e5405c8bf904350a3e240899304122b3a13ac6711c6909ce33586a884bb16fc3464209840e143a0c4c281185905e63668a7882df27840b789e282e305742d58ea90f6a14ec23f8e1d0b0e24842798bcb1aba0c7c1048e2482df202c4ec40ed8b7a30d2068c085010203361ae837c80f72bb44e140558802101c4d98430808328ac6b4805513aa010451580ed06a201ec532862f019a2a0c3e180cd150626ac5328599090a09dc12b82bf0582097c4f18a750e42123c52380d107923b2c4df40d18ba23062066c48514ca09dc12f83ef14ea0afc160825d2066354452c85d101e62cb42aa407b9456396403d8a110f9e01541b289d514562e7c05580ed0f3e010413b89911472095c12f89c313c629d40698b8916c21984390840112be25945738cdb125634dc62387f50d0e18b43a7874d10622c0422a881c80f701541b289d51456104c1ed8b8918c101d66248a1080ab27541a880ed084228ac020827514b227cc1478293135629fc03a8055148e01ec407826111f63ffc29f8a6508f2190454187c3148e26ac532859b0ba618bc17a89bf176e31dc50885f506ae324c57a88a512be05c4505407b935609d403a805508fe291c52c89f3051e106c1d283a10746203c13085a311f614fc3208a8300f6174c2c686291a2e0bb47a680f080f72bc4532862f0802060454182f5188e26fc4b88e3718ed0156371827514b2119403d8aaf00de149402a80a3898a169c242407b851e098447d827514b2119437182931ffe121402a8ba10f12224415f876b097d01d64f98a7500f62df433082770146291c4078337074e01d2051c80f084a122406689bf05ea299405185251ffe10b40c440cd8cc2264451c83df07e228444f1835716c21c8470c895f12ca029c66d817902de199c495810701ee27f42e6868710f2131c40a40a382060bd461b8a6512d62e7c455835306fd01ee4f98a7514b20a3c1498277101e190454184930dde09cc4df810305ea085461b8a6512d6169c4558877164e01ec06884311ffe01a423384c518920dfc01980cd14220d4c4ad80a281a32abc214852501a109ce5b38431155e01bc2928189191e09ca249c66114b2291c1d389e3066e26fc5b381ff086210045578413012220ac5084337948e168c23f818102060bd430582151d7230dc53282fb0c523ad44af896b12d216344998837123e04f4607817f0926195213aca7f19c62a0c40780c58c0626ac2cf89f30216005a03ac33713c50106515835104ea01d452c8041018a26ac67189f3082628445418a7f1dd2203a1d3c6c11cd5031667183a915060e9c09e89f313561ed45328f051ad1010613a807513e60d4432e8a5913aa108407683531b723bfc0628eeb008112d6301880e866f0fc44df4041948e1afc53a866108960102062cdb90a4e3bfa03ace3104ea27cc4ea8a2b084203b41a88075018a10045578413096a35a44f183370c1626fc1f882270122078412581fe866f278c12c80ab066d12d620989e3155e096405584010bea35a419bca1106ae1f0c6dc87e1030226445ae895f11722b9c5a383bd1a2a27043fa8c470e06299404e8eb517ea22547ee8c30818b01d44f180c5075209646dc4167820611d2062c07513c6031450887c9074e26ac3da8a6502ce0fc44df8d6905eb16644e341678f1610c410681fb02ce348c17a85990c5e2bd42fa856b1d86174c25a84b705890bd63c586590cae15aa062c36d07ba3b5c4d7897e80eb27cc4d582eb05ea29d4062841306da3b5c4d78787167e26fc0818a7f06da26bc3c383d9074e04f44d586e31dfe0b141278fa90092038419b807508ca39bc2c784750b710cde18e80a10c960b947b7876e818b0bd453a833714ca28440628401155e29fc5c8880f049e174c34885631f5225c44df853f155a395463b40c5874e04f450882f514ea0cdc53289f305d6) (ReplayFast.packedGroup 6 0xd0c51c827d007a015421888ed14d21c6438f80dd0156337c7e043999492150c3c78b8115be124c56341d594560f744dd80cb03aa0e641e18cbb03661f741e688fb012a00cc0eb43cd87ba377420b841519123cdc1a743c387ba025c1e1834f023a3ef21e1c3dd012e032c47d8ca10066378404781d6873328ac1b083dd1376201454187170e721d844768cbb080206cc7c2897f1b1107561ee834303a90d861ee88051506203c1a185f50c16180c4df8a5902fa075649b8b6708521d84805417d819607fc39388d311f503764b88aad076205bc51581a907ba0e3453a8a7f100a2a0c3e1880f06861b1c3d18a39055a0aac35f8279007a1c5c33d867f0e321c7c06e817d10fa0d4c1b08355152227cc00d825111f607544df8f23126e0f9464941d592e22a4c4bc88370c160e644d58c0303aa29621ccc21520990e461ee8b1a82fb1afc1c68a750d8e0ec40d4867b0cfe28ac53f880515061c6438f80dd050228e447288d108fa23a44bc88b702de0f7440783430f460aac01e87830732100465b83911a6227cc1b3825102fa3fdc4d5417d842e23944bb88dd12f220dc15682ab121e3e4c0be859f01ea14e21c8c71702de28ac1ee8983137d03764bc88ab12e228ac53f880515061f0c0b787a314720a0413c827d04ee00f409e8393072221f429680dd1522006c1e689bf019623ec1ba83c3035e27cc4ae80f0879b037409e8a3911ca25dc48f8971152628ac53f880515061f0c4078a470c160f345328539142a043c2c78558879b1e8c31785750296364428143c386ce26fc7918bac835328ac1c68a7514fe201454187c3101e0ec40b786c7148e1e8c51c82ab0d7e0a0413c827d04ee28441ae8407096e1cd44f981a90bea23b433d87190e3e0f3447188eb07f621c444b897912e20b5445b88bf10fa0f0c55c80dd1b090f361ae87a30c5a214c4bc8971116e21f455c852d0a6a14c409e8a65079a296239acbcd115a17e44fb44b7880e1e8c61c895f11722b9c25b41a994560fac508880f06860a0413b89bf0e6a29946de89ab1a8604941128bd913a21ad45178ff90602076c3aa81a919311cd64df83eb068629242408a410ce61adc1318f570eaa1d844738b67193206a40ed43b1871a29d43638a4714fe28ac15586bf050209dc01e82a505d60ec44f9880f100a2a0c39089df1356297c51e8a11080e1cd45464a5f84ee0a0435f82ab071a29d43638a47076227cc15382ad14fe28ac40788051506277c4d587210f861e8c51c860b042a2d847cb88ed12d60214040840f072620dc66980f502f928f64df8a3d14ca292424086730d6e1d9c60f826e947b28ac4028a83101e28e40b6902114b1277e4ef89d1149229944fe8a1106ce300c505c74914b127f620383c493bf28ac1ed842d08562d8450880550e6b1cd44af49d18f2e19cc7fb43278f860d742038ab9064e0efa476c7c31456203c3f1895f15ce1a443fa8a650e96120435b4735954a2ae409e8ae70f861e8c1e28c4713a229943148795158d0ec61c68a7f14560aac39a8b4c808719cc3ca85a7079a0ec4021473594ea151e1aa8e18871b0e3453f41dd86aa34c2016c3dd0fba08a42a381b303ba00b40488c16871b28ac4078e310f860e342eb84db09a60a043358679145628e415682a705561afc13e803d13be09940b789ed142227f44df83ed11da27444af87eb0bea180c39a8a5893a32b9c4e88f150f622992476c9bf0cd61afc132816f0cf228e438b871d0e4a095453c88e51eae00dc60488ed1752358436449fd880e0d743e187a30c1627f467f871d0e4a239447188ed0fea25e44bb88b7117e1b246268ab9077e07b441349fd880e1fac4af896b1172226c06882f293db0f6c70849df8cd628ac51c86bf04ee27cc1aa8d31137e277c1bc85d70f46228457389f714220f7c4f649f7951e259445088b9154a0d543e1840716ba2a3455c8607199127b640881b30c52311c79884010e9625fc35a49e986aa29644f1c603114927866788ad51e290e3635f828104ee0e3453f89d98cd63ec45c589d8871b29fc65f8a591c621d241c6488184aa2c6c6508a78871b3ec414082ab197e2964718838d0c061f0c3f0866b0f461afc13b838914ca1ec44fb869d0d6a28bc4ef826504aa29e418e8ca10a8635ec58d87df0baa22045738f310fea18a42008ad715be0f3a4efca590c0627cc1aa88a4871b180c3e1866b14561e8c35f87490fce29944af87b10d3a2b9c4e887f514220e341ed88a513e5276653c8e8f138f28bc3a987b11c921ada4dbc53d1509094e129816e93673d645c187990a7e14f427d8c86935f2f345598a8c93270fbc4c3cb1b181125be4568a10922f41444f9490f828e1ea415682ab04fa00f42cc8d710c563e4c58049039eae3e8a47ac26502dd239e33984408de31e9c74644618de2172c60e807108c2130c295822b1eaa240c3a148c58b7e1bc460e807108be130c295822b1eaa046c3a147f995e631ea12dc25b02dd192e285864b01420324151cb770545189626884d70c491df656088c48c6318c40f486528d3f18bc57389091b7e1f343fc877d0ef61a7c2bb48c39e0227ca441c35d080e2e6a05ccf9501722112440c95f0fcd21e6641829713b9156e2ad87bd0f5619ac2378bdd0d66306c3878a3c905719ac53748078e0e1aca3fec6030fc51fbe3d1840f196e)) (q (ReplayFast.packedGroup 6 0x1c0c3a88509129a195410b8826801f29fc514800f002226a403289bd00ea27c40228a8107de2c6c76d4045901a003c00889a900ca26f403a89f1000e152403080451cee3d8c2428460808b01843f0800f002226a403289bd00ea27c41528885148a167402282ec80c3003c00889a9159a16dc38d40458c1e01d44f886c11b5a13a2008c00f02d600444f880b1016626f2008c16b001e02cc4de880d001e004450888031dd22a02008c00f0b3e042c1bb8f0b0c060c245018ecd1349003e76881e714c600445088045140601844f883551e1620340078ecd17320bd420089bd07be059c1758e1914e6093c1308019087e047c0d78b3b1391059e1ef816f16320724218400f9da2079c531880d0c5e0114640800f1352019452789bd090a059c462895f148a242423c85970af901861ed8aed1db501160088a111da21ebc022833d1379004676882211406001c4d4833d137a02c44f881e70f5e394c7248a4514c6004436d8297062e1aec18d86b9153e018219ec0071352079c53187af1ca629142cd800f037e0cf423c8f0b101a182c59e82151219088611089bd1da2079c531840715ba3c2c17a880c84433b440f3800f016201944f883b5080e2ae4458897304423c2a0f3ce7703cd08865318691101901964d48007140601941ef8a110442101c56e422180ca0f7c50883f3150226a40038a03016227c40df869d101901964068f0b0f8602c44f880651352001c5018355044a06fc301869d14221d243f38a6312d616dc455837f01e608843a18b3314d210c234ec7c306aa060451a898d080e26743a4895f12d62a9445c8ae711560efc4418b470aae2c7c760823906fe13f607f8ca280cb26a400382251da22b7409385c313ae10043a181950336079c5f78bf700ca13f212cc25902dd02c61f680b0816729fc7858a29101a02cc4f88d450d39095e12b816e8d3b26a40828a29101a3c2c3ae8a631cee29145f182ed84be29ca059c9a9020a29fc514880d0b3e3c2c61b8fb912ca258c4808a4501662f8c53940759452044453f8d9b00ea280c1aa816702ef38b44b54167986e3c2a03aca291b36044453f8f0b186e1d244b58a63115633ac03a40b394fe3c2c5148a7f02220ddc0df860f0e4e26a43ae8a630f5a1a7473b828d01662034522855319660bb476682150a5a246c314833d0caa11fc0bb858d027a059a34ec9d307721a72393c60f022228a440686931926298c4b585b713ea344c4558a2713a629146d3847f0b3a280c2a9852d17d51a7653f8f0b14521a745228d130e371a4c531469d901a16747dc43f98a920fe453f405b80b6280a110c0a50442315233dc5ab0cf50b6616c816e8cf714ec7118ac30a3a10ea31ac6050c5e1fe22bac6e90c6914163d883ff090201c436e829115ca2d4225bce1b0f6512be0cc80e1033510de3ca8e15132d10a60968caf0ad90f961ed8c02865f23dc58d8255025a09a449f409d813a0cba1eec82711e50f362408a7a87632a9457384ad0fea09dc3a24399999e26aa1c9c11118910cfe19f877c8723216c67f438d84a205ba18ec73702dd0aae48489ee84e71e1c3c687890f561c2c53241f78a4a01b426241cd9e3e291c5328ab509021d640ae846d07fe2fb40338b4b174d072606581cd044e2d9c4dc81c905b206bc65089570ade1e446aa41a995ce2a94319840f03ea2dcc5e181f683070fbc049cb1b1fd9022e7f280a880ab0d343b7403d80aa06a4139880b14ae024c0d48055007a3c04140880b01161eac35f87bf055609cc0c1831d020a29cc4de8361998e3fb218ec6791f5616cc777418381e620340c181051b260ab6508828b1f45060e6de8a1114123e8a045c05504e63b4c1c4828100aa1eac35f81a90f7e022c2d989fb0912163c4068093055a0aac13e8183028e18bc2978d211bfa347c10c850483070a0402a87ab0d7e06a43df808b0b663bb2045c28100aa1eac01e8f010d7e06a43df858f101a202c13b8389054a3eac5ad8b631abe1a7478586030f86022c659897081171e8c1fd87f5142210041ed825504ca3e8c134843d063a038c1e7403d84e606a40498055055a0aac140827d007a0e24152880b101a0d8454a808b114222a45738bcf1562295c2cf8d4b030635c466e8393027e334c1c88fab16c61a741c64391906a24ec24486c886c301540d4827306c2024a1c6c83512760e3422686c8871b06045eb877b0fe9022e1558a95114e2a5c4548ab1179e09cc0d4809302d60154156827d007a3b442cf8d39030e060c30084371ae2337410a813f196a21146698663107e115c343882d0e36022a1b0c10b1da109ce0d4828100aa0e241b087ab0d7e0a9440581f904e63eaa1b0c055050209721a1cf0b146a07560ee87348353008402a40938126015435f828107120a944d481a9095e3eaa0d4c7ab17d1024e02a80930041037629787c30c5e16446804093901601561c68a7514fe28ac1d8816f06861b1c52387a305561afc1408277007a0a944078805150606a44dd83dd03aa26fc0ee89f306c203742eb862d19760154218904f188e29a452c8971012614c45498a371a3226aa1b0ca2b100a2a0c4078429209e29647fc8a2b14720e241c889ab073205b453240dd85560e3453a8a7f1456203c4028a83054a09dc14086bf0f461b1c52383b102de06a40ea89bf03ba27cc1b083dd0f86) (ReplayFast.packedGroup 6 0x1f0c0b58eef0c5e1e8439c8a35131a2b745398a27090a0aac2ad80c908ca12e452240c9944e0b143158a45101210dc7f586e50f16072425d84c1019214aa315c2c5131a28d439c87a10c5e1f0c25cc6c50b2e11e449a874f0e9a12e459e862b03e63ae43eb82171087145458044b98a02242a155ca270c5e031c1628127044a39cc0cd813d009212e42b68e6f0a5a20246498a4512be165c15544b98e72110c2328a450d8a165c23c8c43167901de09380770ae1031e2fa884300ee182c2ad4077824e0894739819b0ad62cbc015878b15ee12e403b809f018e02fc0b481d913022f42426c2c5001d210e2fa860b0ae220fe093855a905b156c21f8c76901709142ad47f980be25aa30dc46915b10d1e2328347023614fc6f745cf8b6a1ec414844f18c36156a1fbc60f022213c2114c2290ab508160d78ddd14d60f5c07882d9040a0fda2adc55b137d0c3e13b830e85ab0b541e0442988ca17040968b5f0851169605085a48b8b09a463342e587b60d9c78f84131dae2dd45118b1b053a0a6c0ac8bc104562fec172833084a3094421842918dba01c414883ff16a116ee55689291b6e1c8472d45af84222c02229ca270d9a1eac16281f908a62d6a2c2c2c50b8a16ec2d785ce8ab70b144de45418b1216142a082070a1d13a62868a9d0f7d114e2ad882a811f04ac2418e1519a1003616289ab1422089406584531f120cec47d809503ae06cc047800d04ce13a219dc375035e11840eb8091012e29a419d8cba88a7032c7c48c4f08a51ef6198836d0df91ee63d5800709f60d946a88a23084a10b483b8f7504dd1a663d786988efb34fc3b742838506210a3aec1a510d221123a3c35514011d16489890b11562ab448a46fb8216183c2ac8ac51499054630185a3133a25944808f9d12d2247c4af8ae711721f0c0828ec902a21e0c4e043dd838e02bc28d89c107b91a8e10a88a286f70c7434b8f6900662c4a162c80b004109ee081837a807f1984361803f08f2302c351827b0df63312151c2a305891d0e5e68a1081b30364427417382e6010239cc00f13a51cde29980fd0aa51cc627d88fa809f013c6cb472b90060042393c8030ad113ee78584fb0fc215a6010880b002113ee131838d004201945768ef689ef08543f68dc51bf50cde19b856a839313dc27d856882df07240b743c3878605ba0bec17d02dd00b6016816e85d70bac4f6471b9a5a05ba37fc98f02dd11ee23d816e818303040b746db85d6323235dc93702dd1a9e4dd816e8d3b29540b746998d3205ba32dc2eb20d9023e047816e8a131bfc0b744e9945a05ba258c2eb1f4d12961758aa288e31cc40b744619eba05ba229cfbf02dd0ff67fc816e87ef32240b743f388e205ba1f8cabb02dd032e065816e87df24f40b743eb994e05ba1f4c2eb13890f2e1758f32878f0bac4be434b85d60d2a1d3cb4902dd0e565f7816e86c32c840b74341930a05ba19ec3c702dd0cc6198816e867724940b7431b992e05ba18bcc8f02dd0c261758b30812302440b7409b85d6026a16ec2dd02dd0c06180816e86070bac3a342fd85fa05ba04ac09502dd0b6e16d816e85db0fdc0b742e9867605ba137c2eb04dd09ae175826a81330bac04c42e585d60b9216fc2e902dd0b0e181816e812f025c0b7426d85d609b214bc2eb07f9099e395816e8497092c0b7426384c605ba132c26702dd09461a0816e848b0fc40b740e787d205ba032c3eb02dd004653f8a57001e274c51a898d150202cc301802100ca039c5018361137a004450883db1f46024c07989a902da0edc2cf8cb314c6217c68985111489004661c801104431d24531401192be2b9c4298629154a101c1ae87a3001e274c51a898d1a2629142ce8011050211fc1cf848d027a276c4d440e780ca29fc3d7824514221d2453180e71aa23fb40f3c4251951039e3a48a631a2629142ce860319262594480895f11721f0c0798f99193a11343c180e682a301642e684750a320542073c26502de1ebc51a898d04aa3fb474c8ca9137a10041618aae80cb29fc0078a7301ce280c0f38221148a059c36c816f07d6019412882631aa2196c5ce9048848b104c5ba83db1f4641dc070900284432db40f38a450b661c6a0f3c7c3001e36ec4e940e794e629fc3e18603001e274c0738a1103ce08844d4806502de1f444fe8a4514c6191c52e42218f46180c00789d3146a26340b683b70b3e298c3d687bf0b66291425283a700b222bc42f88d70a3232ac6b8830b1099079e0b3816f07d6079c1c3826306d641220f3ca35131a059c0b78065135205b453187ad0b3e003c4e983b70c0603cc1e587bd137a08546088c390a5a3902073c38914e6180c00789d3146a26341ed8fa301e600cc0f387b902ce1ef40b783cb209201944de80e7135208540b683b70b3e298c6938ddb1c56291449c847719de1b620f3c3db1f4600cc539800f13a628d44c681e702de0f2c03289bd135205b41db8a631a4e1eb46888a4483cf1e8c1c48a730f86180c00789d305d61f4462d826f148a1f8c122895f12ca24244958fe10f561aa43ff82df1351059e53987c30c06003c4e987d118b629143f184530db102ce76a8a7e81632f1c258813d19861a9a032c3eb1636098c128801880c3014c6ad40459f26334c3f78394802318141ae895f12d222e457387d3123e220c4e08b4707f6))) (q (q (ReplayFast.packedGroup 6 0xcbc3d88f1f1c920c4c35b432f94f211ac237866b0d661ad4724823f062614ec21d826b1836058431c870b0ede2bf428580c3013e079c747850f0e263d1c1f78565048a3ff20f3c1610a7617bc2f480f10aca3d1a067c2bd101e10b467982c510fe1afc2478255207a29e4237843f1b32302433588f5132228e452382bd0f860a940f382eb019e284438e8725065e281401e840706ba126c139862f1e2a36f46c0897912ee26ac15882af117e350c2ad8c4d04a1126e3cd85ef0d52179443d8e490b0215aa197d03d087e366478f8bd51aa217bc2f2842510f615ac77e81550ba5079e1628255207a302453c846b0cd63a3c4ec8753065e2e54724831303ce3542189c3130efa3412197c7871e3e18fc38a40cf94f211bc12a843f1b32302433582eb1422033c532832f185e17d42f287eb17aa13744af432f94ca11bc6cc85490ac2174c1978cc7084a156c30587eb12be2b9c78a8a051e3e2baa067c2a50f62033c2f7887b0b020584354448f885a0b1443f82bd19e61afc18e8fb105fe1d8424740cf8a7a291c3d8870b0bd2179406789ab0d02016424d448f8a7a1c5c33582a50d2a138c4618ba512d622ac4c58a051e3e28643598ad1091e3922271c53d0cd609a412a82eb1b3240f4508856f0bea17943f5879b17aa257c13984dd978a281225cca0511863144521449b8ad62b5c0798133027a156c305821510c61faa247c53d118609ac019856f0ada17d42d586bd114911861a9842d08de306c6cc8a3b140a230c10e8a11007a101c628898b169e0e5a216cfab058a291c3638a7488431b145224409858a2df21fbc1570f650f363d883cc87eb058407843c1848a18e44c483f1155d0ef62a28f1f0bde03c40aa816113450156292805482e317040b843b18c3e025c6f043a986da40ba1d0c6190ab50d463c587950f9e0ec2015c12b201e066c511802b18450d0e203897486832a6460a42ff858a203c5154173858a1af41dc817285a70d943da8d2883f70ea41d5829d03f5012e025882885572814628830a82e705cc33b4251877a0efc16582fe84932a2c3064221866a10c210ec1810f462792103c1330ab507a63e1835d080e25042ab81a510e2123a0f1ca69079d060e162873882e30d942d28a2282d305543d941678a76169c7ac415b890212ec25f85b5183e01ca063cf951a5d01de013805b00ee156c0888641030228ac541880f0f861c845918bb91f162e4c24d83f712be28442a58a650cfa33ac2948abe80ef016c320802714562a0c40782250f861c8430187fd0e9225ac53288ab0bb6291c03b8a050e8e262c1bf89d501e6266a03bc3510c8e073202dca7f004f0b1403b80c70e7228a40b88f0110062a043e18ed50c06016c01387d10d26191c5228ab50d19009e76a82c5145201d42ad82250e72091401380a906c210c420a8aaf1422280c1d98342804f0b14514807510062a0476a86030f8606044c68a350e7205ac0f180270b1e172c2db8a4514c62efc317891b12e205a2013c2c5145201d42ad880315023b54301821d004e056c1104027858a28a41128195004e03cc77b8c93019625ac7718a1080b70b14514807702e23c0403a855b044a031c0b3824504a201dc06381711e02027c0508ed5058a28a403a855b10062a043e18225001e1ce420081e903061a4c6dd8eef148a1b641d0805a83d33b5403b80c7058a28a40b88f011006263451a87390b9616dc5228a63177e25c439e4183858a01dc514880315021a4c5868eee82cf027c05082c5145201d42ad880315023b5430187c3044a1ce433c854902ce1f443498647148a3bbc55a848118da38945964171858a28a403b85490e5505a67ca8700825334746ae40c780ee152416280c7025205a45398183002105a606381290b9216dc2e5858f00ee1524162816b1e0229444c68a4514e6298c03a895508f218bc678890915a624644b9880315021f0c3018f9517f21c02094c1292019031e03b80c7058a29cc68980c994c61a4c78540c79daa031c3f082c507ea01dc16285490192255453940c988fe01dc06380c90f5a180c16287c30fc2152439c800f00221504780813d02ba280c1d9818902cb3d1445740c9858a0882063cce71006339c03b85490252279a03bcf0b058a01dc2e18a5680ef3b5476987e1058a0fd43e1816b109a031c064873915ba10040b4825d0cc201dc5088647192613ec4af896b1e02199c4558c49122214b457d407784ba198416287390d86213473580770d32280a03bc2c50e720974361866102e23c047358491109a059403b849307660774230855b0d423e146ac4169880219e43f082c507ea213420481691406101c508807780ee3c040b8c3db09b901de1628739018e0d541d984e303ba12442ad822500ee204430f84311ab20b741a04169858a1ce433c8fab148a263451a87e107ea213406387af15ee1bd40b486ad1e0239245288a63049205c448d8aad0b7630dc5ae855b1422089419841718b2e0e243e1816b0dd6193c0f48c930dbe257c4b588490e02209c41888b915ce22ac624894d1b7e043407d81c10ea2207416983c082d3097426e812d1a3610b40cd81950f723eec0b440c98fc20b141fa884d019214ec3d682c502d62b745398a271a26120c3cf817108fe280c6f185dd080e081c00c8a110a1e1f7421040c98fc20b141fa884d018e) (ReplayFast.packedGroup 6 0x156c2488a3b0fba08120fec53d1c2906b653a80430a7a170454182a5035a07f42c3826c83fb0a9425288fa8393248451141ad94ca170400981ad118605c40968def09523d820d6c7210f861f944af896b15ce22ac6df898b0e96287450241418a7a1704335869d085226dc241812784d61794121879a81170a94572808b14ea19ac34e84290d7208fc135408b9506022c0368ae50086299426987c30cf205043a587551b7e2f9c0548971155a30dc2ad8619024e06b447c81d882832a0c045806d0086299429e82a50d661adc3c787970ce6288c64d8a89046637bc25884b30edd022e572804314ca14f42e082a50982130c232852514ea1d9c35986b70f1e1e5c339844114462b0c502863f053e08cc2f3831f13fa0f6450840438b8212045cb8043150e18dc3aa8e25011504ce0c780a7019e017c35f82a5028214f409984810b4e2e5c0218a87149218dc3aa80a90a4a130c03181c90026288414f41c989022ef416088fa826705042eb80cf054a1afc02f8a2b014e05bc541818f1356072453a87c3147234d453281330c5e0a644618ec703a20bd438c871f0ab63f0430c897908a609020a0c303019e26ac0c7816f1506029c515805f0d7e0a941478d3514ca04cc31c81fd1232246c5738aad0c721f0c6df874b0ede147c65d86f90c5e072453a8a39028214d47e0871f1d3d07f62cc862f1c8a156c0fe8cbb0ea61a9c5ca876f142212ac25385131b7a193450285f5143207fc2b841fd88be0ec20a0c6390282166431781c9147212242bc8577028e11dc5028b95160632ec26f851f0ede1d2c34f89191c8a156c1e4809703f905062cc862f0f86264451c890915a624644b987f71f2a36fc3a5876f0a26147c329864d0c6232ec10c85f90c0e1be45804133819e299469a816f15060a9435f805f1456029c0c781c914ea122417a855b02820f4c14581331f4628420a0c7210b3218bc3e1899114720502181c0cf02de2a0c15286bf00be28ac053818f1356072453a87c3132228e4244871706060a3c69a8a650c5e16647d983e50283230c7638e19129e1d143c183590fca05044b588ab00450f965418a751f660bd42ad83d3204228421e9c9fd140a0bd41c1c3c90ab50c0e38b82a50d7e017c0678a2b014e05bc541818f1356072425881d10533033c515806515da0ff20e8c2a511863b1c7a4855b0c32090451889af14210726232866b181a1a7438b8fb109c614f44618ec715a207420c7c0cf14fd039612181ff01c905be067816f14fd03960728383053105be0678d3a814f033c515805f0d7e029c78f8a05007a063c53f880f169a29fc53a8f1f140a09cc3c3878b0f1a264451c87c3039205bc4fe872114220c0c2ad860b06021f8c4d5896b1156262c1f288c2860716c41ef8f8507a606ac181875305c2015405443039976101430f89eb1bc105be53f81c904e618bc78f8a050f3a1e1c3c5878d054a08cc181855b048a0fac4d58dbd14221a9c0b783c319750fae1228a0502d6350c00688c318a23602181c7c3132228e418089ab1c2a30dc4af8ae71e2a1a446df8a1108021d2c353849101820f4402a8cbb09a20b640da43018c1618bc2cc83b7028e13dc5cc8e45020203d4207891912462a9441b8044846729d43e1862f140a28e42eb83010ab608cc38c871f0aba3f02180c1bf0c321f6412041c98fc23c7c50282730f0e1e2c3c68717039212c4119855b048a1864120838d207a0ff418090628483156c1228a051472230c628873502fa05bc50842338f86182c3f1895f15ce3c543488a11080212441f583d31292385417a89aa83933ecc38b8a750fc23c7c50282730f0e1e2c3c6854904660c0c0e4899509722c5409989ab05ea156a119c9fd14221c5c3e1870d0466156c30587e3078a25ac20088ab07a2262c1ed88c284670f7c2d88ca4831f3c7c6068717031e08cc293872d09722a0a0c7ca2b1c62303438b84651e3e2814139878b0f1a1f840c7842911ea095427189ab207a3ec41db8dbd173215bc50884010cb60f6c652418f8e2e12e2053c7870f161e343c480cf1456017c35f82a50d8629d453f846517161c5c18e87331f622a0c0c78429142617046f78e15118609ac2fa85e701e6029c12088b31422314420983d8831f149c3c48b8b0e2e1e2c15289ab031e3d6454290470c3212142ad87b5140a0edc0ee8916831f149c2c785a714ca1edc317818f11863b1c17a8ba50ab625ac229ca31065f22ac3a1418f8792156c3058f071c89033e02f82a5058a009c067850d0f56412c50340cf80be1afc728405f80be108453f842d054a114c15e405f885a33cc3e186bf054a0b1415e887f0cd6123c53c844308de033c461880f065e1d2c3a98e8f0a7a017c568846118360ea42f78a110936094c21d81e714ca36fc4bc88ab179a1af40aa818e89370b144618a47054a1b6c1358b6f047e11dc724849b17961af224dc181132228e45e688a5114222a45478f1b11722b9c46d896513561a044e08f311d2a016467c849e88c3017c21686bf058a21fc2478a79054a0af4067832f0ea63a3c2eb880f118619ac51c8cf3140a314435481dd1c92118460a870b13ee2bf4508417d83ba156c51c8735048a05f4508405f885a1afc162887f091e0a9415e80cf065e1d2c679880f11861f0c78f8273140a31446df805f12f10cbe4078a7908d6)) (q (ReplayFast.packedGroup 6 0x341c54341b594b206b64078805031f1d24541416f8f62046624086a881bb148c262405580e629fc02a86bf002601cc08c8a2b091219e400586c91276231c23e8a6514b203743998a830e92203a06eca791942287440786410e960374541405580e61afc009811914ca3c7c0058a59145619ac244867906e205bc23b81ad0d9224ec46680550a8a1e6c0da880e80ab19ac62b8f1f1f6200543a9818f00aa2e820daccf115a625cc4858aad0f82338c54180dd0c061a4418887790fc506b60398a7e831f3c7c14e87570d6905be03986bf002604645328f1f001629645158a7f0d7e19ac359874b091219e4364893b118e11f46718a8301ba203a08ccf1f0cd612045438b03023223ec6dc85431e821e6c2f4870f1c660f3208cc66b150e1204234882b14f21d8c60f40738042004c01382c5091219e400586c91da226a4393893b1186231c0c0810b007211f454082c5101a344c14686031b56298a009c00b057a004c16280271da226a439388c3021600e4540880d1a2601cc53140a7807a051c5ab405f89ca138471c4039858a0fe2009c2bd0912002c52c8a7f00be20145418013101e00e438b831d1f6230242a2836b0f861ff44af8aa50bae28e4152874914ca029c4d58119078e28442468a0502c232a464a83ac8233167c3e187fd12d2247c4b2890112d621dc4af860307da0f6c2ad8a11042a04147648801038e353c3bf80af0e0a340a053c36b156a04640ab8c7d092603c201cca7f057a017c4028a830d7e002c009880f14b2180c3e18489181200e41ed84250e921f9c5088a6512be32a45528ae7140a214c246862913562ad463e403994b2201454187c318120954053836b132228e43cf8b1b135605bc1c380e1075628141db803882df167c12a880515061f0c200838701e63d5c506891b12e220043fa85131bb100e62cf80d30c061f0c3f3895f12d62a9441b848d1422049c2ad8f79027a00e2093c7c30c061f9c4b4891f12be25ac2fe8877106e2a942cf8215020a3b242fd8dd5042639f466580cf941e32da053c36b0c062384217842b084e2c6c1c389ab1eae0384071859f042a301c105401394fe0af44078a7f057a2014541800b14b2004c3da8fda802729fc15e805f100a2a0c35f88f500162964502803d019e1ca47d88c090026029c50883db036e0f2a067c78918ae23d43c3878d100a2a0c60480a714220bac1ed80cf1976015438883d701c60e1a053c7c3133a257c55288b9014d033e17583db19760b840da40a78f161e341ae84071d8212341df813d13560674595405f94fe2df402f88c314fe0af440787c30016296430187490fce29944b587b5019d017e461800b14fe296415e8b7d0f86017c4078603014e28443a487e714ca25ac67580cf915628146288c14814f180c3cf848916ba1d244af896b14ca2ad455288ab055604a423682250726156a02fc00b14fe296402f82bc80e716543e1879f0c0618bc7268e0111fa1a6c73c405f91860a9435e89ab1d26203a00fc717200a1fa2005c6bf00be033c51580a700161b0c53a8a7f003e2df423280a302de1524039855f090a29947ef8b150b7226ac17a855b024e22447b59052824f0c740938fb080e705bc23282a5035a00a403985c115d20dec7d8818f0a4d06b60b78465175e02843af82ff00aa063c18e40a3814612fa0c7c8c308ca2ebc15281271f6232ec448861f086e156c4d586bd1e9105be2328baf0852201412a89ab150640f40b38a650526102c2b782f5026738342ad401f819e002c3618a750d7e017c2328a7f175e029c51585130a42147c65d853d003e201454187c304aa40f40b38f590ade29942c785f50c5e1f5a00fc465175e147c65d8521054a19045418127063a22441328997003e26aa093c53d054a007c4d584371c2a049c509401f918614f42328ec71e92156c30c856f01e607fc1c0866f151e2e2c4b290068017002c0678cbe8017033c02f800b031e010c00f8a7480873ec4606401f8086017c0678a2b02de2a0c099800b051e29940d688c30c5e34d42e087c3014e264451c84890e422d841e2895f12d610044848ae71156226c7ca8dbf131628140e48a11179a3124157889905de007c16882cd0ea2251c468881d084611f429b857e83930db45ba87f302aa091c01586b0835b10a40b8812d14ea28144fe81418e822842021c0cf1456010c46180650117098c1c682048087033c0b78a83031e017c0058fb3145618e41478a650c5e04cc2e087c30d7e010c2ad8c3712be25ac57388ab1b7e262c3a58a0500aa1dbc511851f0f3236e4313851c808705ac0678a2b00be0f041228a0518a2003401e8d8080170a9402f80cf1456029c0c7813302821afc0b780431a6a022c0d681fd071a230c005801314ca2a0c0e482450922156c508860b0ac60d5c45284010d6231420e4c2a500be033c51580a7031e04cc0a086bf02de010c69a808b035a07f41c688c300162994317816b150608cc0e48a0518a200f46c081dd001a156a119c63907e208b42ad84310802158a0fec6bf00be033c515816f031e04cc05380431a6a022c1528141035a14f42e081fd00ca161c102caed0e6107f606786bf00be063c099804314ca05bc5418c9b1456029c69a808b054a05040d6862f0a7a170446181fd11f608141168f12840b28ac0e48a0518a200f46c081dd1422) (q (ReplayFast.packedGroup 6 0xb44d58a2b002629d453f800b14b20eec1ef800d1a12011603b88c2805b0a94009801f14ea29fc3618a2b085a002c02a88c300e60d9c1ed8079169a1f8402286a7014e1f7401681b300c60c62053c6391f6632ec35d83c280c706fc79180cb07b6089c38d83170676018c3124045803e28ac152801314ea29fc02a8079169a1f0c35f800b085a1b0c03980a7140a0edc3d1803d11860f6c52c899114721c840718a65101e167c07c89610fc6110c33e845712be25ac1d28aa5106e223c2fe804501fa100420a8d0511d903f609e8a4109020edc1b38a39054a3e147bc8cbb0a3e12fc0ad804900c602ac15988fb0652131a071ca05132228e40b6880e80f3007c15286bf0016004c2168a750d8629fc02a8073014e28141db80791455038610a859f020a0f8c7c6844310be246c0c38f190b9901e62ad8a050f46230c1ed836702d62964407859f01f2085411d8a650f62120407e8079080229a420b84150a4a0a7c524878f0f2a0e1c60f844104de03840718ac707ae18a428782fd0bc20f9c54187c3161101e61ed880f00f202840528339046210c207ec6730d5101e61b3829f14921e3c1c3803300f21102053c8c31456296478f880f08262dd43f980f9053a0a6c053855b042a04140278a650902058c77e8525183d029e1dd81bf199a0ab2039c0551186004c00f8a7514fe1b0c0058a59145626442168489142201cc07c80a7140a0d945a680fd0ab60fb4087812708020544532869112e225dc54988dd123e36520a8c2c1199a36d2093c3651e3e34cc21883ab053a0d340b18fda821f3c7c5b38227083207ea07ec59f0f9e30e46088d8f042a04144af896b0f061dd433f845115ea22e457388771e4218cc1ee40a7803e28ac0058a59002629d453f807301f2167c50886c3007a0edc25688af116a22c45498aad123e25cc05385590cfe20147578a8281f3180c5a640a7955a2a4c45d840706ba1e8c2cf87cf132228e4082810901f2029c43e854d169a311c69b83fb03e207a4186883c814f1dfc33286630cfa209467a855080e7007c65f4055803e29fc515880f003e29fc0058a5916fa00960b582a50d7a3a4a00fc013085a0a941628a07003e2974531401f8026009c15282c5140e28a400f88c31352002c768880d0f56029c5018f0b1dd23b3c782401f858a28a400587268027002c00982c5004e28a440689a9003e1cac780401f8772002c00982c514ae3a4c785801394fe28ac5a68055004a2814009887f0016296453f8a2b148e1afc15287c300e6230c00f86bd055e03f42ad8111021e29e42218b9305fd043e2ad88c30fc21c5c18e8bb9052e164c6758a6481fb230c0c087c3132228e4523867907be0914508835701fa1c5c7d8880f0bae1674301899d1132005c4af896b12ca044c45c8ae7113624044e08d3705de0b44166872f0cd2020c42240fd94f21b6c01b8b6f087639240ae8b4a803f1afc005801310fe28ac53f8025140a01543e180731186296400f855b07be28445e68a8f12ca03f200fc7c30c1e044400f81110c1e29e42218833070101ce1f683db0ab6284403989ab070a296452385a106ca3c7c3358c09021e29e42218d8e821f1c5c7d88f2f0bde15141fa8a6480e70d9478f8c0902aa37b202ac025140a002c52c801314fe28ac43f8a47100a2a0c039810f118609546a880551f8a01644d5410f900a2a0c52c81271356043c17f835313c5049e6b182fe821f06043e18a2305fe08b41a6860308621f9c209832f12d501ce51586bf002629fc012800b10fe0ac44028a83140a296452382a500aa230c35e82ff0b3a180c3a4801714ca03cc088815d0ab6269c5a58193005209ac18e83f314f101563e18a051e3e09546a8880f181203cc7ab8fc501c2167430289ab16ea3b245068f7f08ea28443ba891b03ea0542012c01314fe28ac43f800b0d7e0e2401e802500aa31441db88c3130e26aa02ac805150601540398a590c1e1f0c08787171f621fa44af896b154a22ac256898b14220bac461410f80aa20145418a591322291c087888114f226ac60484430b42034c17f8d8f024d043e3e1858b118501ce3e18a59071223d44618c510b1501564028a83071228e42ad807300aa23d4461831d0ab619ac53c8e0905fe094c1328e9d087613d439a8a11035e1422039cc511186331c60440558ab620145418a5900aa230c0398a11095a22bc55680fd933a203a039c66b04d23024175811d035e3ec453c8e091d3a1db202aca59100a2a0c1aa84b51149009601e8389145600944618c5100e6156c1ef8055142101ce1c4802511863144005803d14b229fc51581c91fde284454783e112ca03f45414025802621fc0058a5914fe28ac4c88a39148e201447a83ed07b62a0c2ad8a11004a01cc4b580fd986e203a039c35d080e1f0c3d1803d116e22fc44d84ad073e03441df83b7055e068c06d819f05e60e440a7402586ba101c30787c3007a1afc297859300e622dc45f889b095a03f4158802481fb1f0c1df81a320ba043c07e84a3104a07f667f8cd880e7241c4b585510fd2110c50f402586ba101c30787c30aa6304c47e89070e2e1c7439288b914f21f2c06884430049004e039801314fd07262568b4f1fdd06de1ed8986836b12441e84055895a2d3c5e6401380e6015451580130cd6122433c800b0d7e0a940da8a651746) (ReplayFast.packedGroup 6 0x6040b18151057a05ac112883f07a6061c21690810d121dfc6b38781089e0dfc42880d301aa0f5c015819511f60574136876506450f5e2c785ab1fae29921e9ca59107e089458a82a703360f4603683ae879b230c67980d7057a0f3440687c300f2358c30187d102b6191c3ff8186879b230c67980d7057a29fc1e68a01101e1f0c03c87491ac6180c3e889ab0c8e08940e643cd80f20ecc2a341a599d23c2c670412b8262047c00c40d78e720bfc46183cd19d21f0c0c1867506aa0af439c8b0f0692010403c81811c322d84266895f12d6259411288b915ce22ac495837f025629641de818720d21b5c06b8a11052626c420b8a6900d6002418440d7880e220c5a383fb13820efc2ab82d10ea2035c0d2886f129504ae07987c300f21c8430185db1dba1d245238661156a04aa1e6c2bd100a1ce21e5c3a10bda076a123c147048d0f2603282570c76272a0e5c1cb079d0f1609888fa86d30e846ac426f8b7e198429d86f117e6249c6854125851a32ea017cf571aa100a61488225024a0e1c7d1836904de00a401781930026075c2f38bd0866b16ac668412b80e21b74095819a862f1b744eb8be7066a0c5a1b1c21f06c50f0e03886dd162a275c095cea716660c5a004c00902562562143c35d08060a1a097c11d025e13621a0c2c513522a041dc8d7e840b230c33086751506010426689ab078a1c841a0860b042a040c45488a7151e21d45588a9712ca071c1e186870fd20214043854904090f1646186750082133460a43c38cba29642cf86031d5d0f064618675099a197454a4123827a048a1dec83f13ad0eee5c682a2824709dc1cf41178246045c47d43b18b6a2d0a1d6c1251aa10e96082860f0b42112c6cf439380ca01ea102c7c70f8a081217eca59148e0bf46d7407580ea056a1c8c4fb003e26aa1c7c6d50d690e16216873886e7025c16140e786e6039a18cc22706310dee56f8ac6847b08f404e436f851a025c0094363844e02a20efc4f903bd06ae0ac81aa869b144c3248d7485cb1454172433b8bde06ea19cc02715050cbe04a81230025091612281bb01e10c7e30d85ce862f184c5f3431580d629a2188d02700250a7e41f829f1ba211c2186c5a7143635041474307835e076a066c407019a1154128430386ca314a17ec2c517fa056a17bca83148e2a8453a42ed854a0102175c66b17a90b963918609010e111c27642e38a92299417d85ab02ba12dc2b642e1880e22e457389c1110641741fd82d1059b20644a242c18c5204f456342b7907e24b20bcc7ab0d9a201c0bc42b588f2166c250406f898212ec037852a81cf039c16d80c103660f5a159c47f18810aae238843e841308242c442a780ce048c0cd420b8cd61b3412a8a248357107c0d5820a837f06fc3134297837e0a5a09dc1bf0275026e0df809a837706fc0dd41d783ae156a0ecc1d90ab5077e0ef855a83b7076c2ad429f85da156a10fc21f0ab50246048855a812b02542ad41238246156a098c1310ab504be097855a844f089c2ad4225844a156a14cc6210ab50a4e1ef855a85230fb42ad4117822e156a08fc11f0ab5047608e855a824b04942ad4097812e156a146c61f0ab506ce0d9855a839f073c2ad41d383a6156a0d5c1ab0ab5072e0e5855a836306c42ad41af835e156a0a2cf3d028902e65fc80b885170ecc3fc40b18f4e02c20d4c7a3035107be26581ee84db0dbc171403f8eea00fa135c21109e5017e303805e848f1ea41c741e786e2079a122c3710779090e08884fc847b1034183423b8b661e920b4c00902d108ce2c8863484030dcc23d415f82be0802118c7a7160908b63dd8bdc84270ed45e441298c0a04a207cc2c501f10816219845883ff0ee46bc41fb8c720bda0fac59f100107b6007831483d31f7455540fd8fb603f2053c3b9014d06261d9818881830dcc06041498f5205220f2c5a1056d078627d8f22839310fc61741ad858a3eca0b9c37702e5068e1628fb0833f1ed4654401f89f6007a0b4c11b02d100161868004830f2bbc523416f8c2213aa0b1c991058a26320adcebf1355054651c82c5146904a60828215038d0396121854914ee0392093c4d51769039e073855a821f07b458f40fd85ba0792071c7850fc9032e2e08504814f040c1c040799df229d203bc9c10eba0efa039c8c3140a19dc54a406394ca1ec45858ad9006e0a4202ac665059a0d8c6b3823d054e0bba022cf850ab500b666982b4803f0e347e28a2b00ca098c6cc8386802707842ad400d84aa3fda005c6bf054a002c009842d003e28ac52c8a750d8629fc01689ab001a011446182ff100a2a0c02a8a1105ca0f6c4e8874902de299202ac01f002629d453f8a2b100a2a0c17f8045118600342ad802d13561b0c0058a59085a122461c874912be299455a8aa515ce2d0c502803d10a618747604045801a156c00f802d1356004c53a8a7f0d86002c52c8a2b085a04440228a051b4e2a3c4b2880f186e2d32022c181008a06b453240459e3e04a43cc8aa6801b007c01689ab002629d40058a591456003412283ed008900360068a11037e007c01689ab054a004c53a8a7f0d86002c52c8a2b147210b435f82ff100a2a0c02a83c1140a018c4618c510e69018e5028d4313a20ff435483ff08ee27845324055891201dc46187491a86299455a89d109022d0c354400d803e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc30580610c8e01ec52c80231402015450883db0fe63e8c14d903c80ab01e45b0896b11361c8466c8965125621dc4af8ae71172182c10a80550ed2343430b8101103242344224023858a00a40ad8409005e018403d8a590c1601e43e1864716c22594495896b106e259c4af82f514ca0854390816302a20af40048389076e1e8c0408a1107b602e40118c211b161a240c380590d022194172844f030a2bd406a8506810301e45b0896b11361c8466c89651256257c5528055193e040430b407b8c1601e43e1864716c225a448f89651256240416282f514ca085439085490b3e04144828e8705fa14b43bf86290daa12046db8ac701c20ac409e847480c301e4204802f16c225ac43b895f15ce22e4014815b05ea182c10a82c502c6054415e80090cea1e8c0308a5900f60f6c50884071a1a155c068905d038e0404052881f0cc2036417340618f4601e4204802f16c225a448f8965120225ac43b895f15ce259c305802902b608543e1872102c605442cf8105120a0e9409481f51aa63e745fc8bb10c021dfc04280810a36340c47888ef103a20d41678282805f102403c8721058a00a40ad816302a20af40048291010e00bc52c82071aa228040538061151a0ab2030ca59040e01e4390895f12ca2424495806106ce02e46db86890cbe1dfc22180c7019a299417d82730e1609d42b787dd024903363d18812818f29642c785991f5d02e61db842d007a008c53285990c5e091c5cc406192be0edc4b585fd111e2b9c45c8aa50f461f0c508835d080e1cfc2568ab90aae036c01e806100ed029e1db80790f861c847f08aa917e2249c498892b0e9e1d3419585fd12ca209c3f1886d0c0e23aa017c08700120af414884090f8601e439082c50052056c3fe87d112be25944b48a4712122404495891f1fc2365436a8a650902029c5008b03005d029e1628079010e10243e88a470e421f0c3fe896512563f84480802902b6257c4848969123e36545328a410daa167c00482bd01f23e744b5888f15ce2a944b08457054a0a440b18151076e1e8c05280b9014e359c05d83a2814f01e439087c30ffa257c014815b0b3e25a448f896b076e06a441b896108ae11444b287d102c6054401e867d014d02e61b387a3071212043d8859f0f86372405c86290d521e3c3ca837b07d1029e3d183b7154a167c1cb839b157e10342a78cdd0a062dfc1678846814b1e8c0b1815114220d74170408780120af414882c5161e018e1268f57160e270a02dc80519d100a602d82bd001201e416280290c8233a439087c30c161f9c4af896512d22424495891f00c619d450082a500163704323836514461a243b9877f0456021c52c812d02e2061c171862f0915021e03c87d10e920732031c0290c8233a403c860b0f861f9c4b2892b12d6226c4af88b90e420b1415e800902c60544031800b19b21a246108d8b010e29640968141019a01e2043c0790c161f0c3f3896512561c84162800b0d12110c6e0865f0c8e1f443a48a47156a299436a8a8709021d9c25d406380521904674860b0f861f9c4af8ae7058a0af40048b0f010e09347e2806314b201ec1e18c6519a20f6c19a8fcd1e2a2842031c2c500120af4587864119d200a403c860b0f861f9c4af8ae7010e1d2403185db030d021e1a480790e420b140438a5900f60f6c50889fd10a6299431485ab0446270a043c2c500f21d2447f8a65156a291c377807116ee270c7e28fac80530b1400482bd0522118c01440238a761ec424085a7051e0f1c5de4009857a230c0118cf30012060c013815b07723d244064009857a29fc461802319e6002440780a514fe01e439082bd186e182c4b58965115624ac053898b13562804063808706a61e046108a230d0e1afc216806d0a4a110c58a84c4810f0af40528079186e25ac455898b1402031c52c80a713562594495889b12be182c15287c30e4206040b1815106f20dfc079810d01f6021c5328b5505c5021e57380790c5e36fc7ca8087055e359c6c582cc810f2b9c17782f30e06021c0e18fc10a6a177a063cc3712d622ac05389ab0c161f0c03c87210222377c06b8749039a0d4c37e40a594fe1f0c03c82bd0512191a004ccf300f2230c33a804106aa00242668e1880130024461802319e619d41aa82bd14fe2c3c40782bd00f21f0c06b8a590e4206040b18151186e182c4af896b12ca259c4b48ae7115624ac48f837f01e6043407d8317030e0b940518e6b01c61a1c24a84991c722fe42ec86550c5e083410b8a650a7220c42d5830518a9028e57380790cc6199421c8507103a031c3e6400980f2008c679867500822c3c53f87e1057a0024102880e8013203c03c866111861f0c1aa80d714b20d2439087e1030230dc3058e6b12be25ac4b2896905ee1afc5528933115624ac48f8b1500e22bfc151837f0d0e0c2413b80a501e6110c5728009032e028c23b820d027a144c35587f1073d035e390811102ee2c8a011c8c301ae33cc1e680231da6009c0ad83b9004e01e439087e1068229b435f842d0f563942011c3cd118633cc06b82bd14fe203c03c8721054a058c0a88b6112d622ac44d832302b61af472e88d91c32253c6bf8bcd11260d6401186c7102a132427382f305e20ca416b432380f22d844b588ab131628044b2892b1fc23c7c4af8ae71212296453f87c30e42) (ReplayFast.packedGroup 6 0x2433880fd0e96020453185a90a7608ec6684081877203e43e185991732051c6df8979115620dc45b81ff1cba3e4c3f74031801203540ed80130b7e06bc04a8031127e03042b7407580c20ee41bb80f902120024502824103aa0a341d080b514210186043806102b5000e00180df05a901860308009101603e4112800706620424013883f02810186053815b0102042441f8027044a0024405802501f20e4403a80890216230c3e18355027201844ea8a47072a18f420081491422052c2fa81db062206742d58fcd077e32b478a414b80f21b041aa80f90f861e7c3308b5d12a2257c4b28aa511722b9c49583bf1a6e3c542ab8f53021e037c142839e829320fc0138225101604d453483a1012206b419e81d6827303e44618009044a202c41f836f004e0a941d9824114fe07541d086391422036e65d82dd01b60fbc04a827081030204043c3990272021a040c0810212056c004880b01f20894003883f0f7a009c0a0c6ff0c7a18e42188aaf0836024400981d707420d3c0de4081814e020209cc2990012202c112883f00260cbc09c8031177615bc3c882aa827320fc14c85c10eee0a7c19b40a78732009c67040878fc2009437340818012009404383c9043a02240ad8009004a0f24461807501f20124013883f00c2275431e8081001220fc405822506de0964239839508020ba40138a4706aa03e43e180790c5e165c348897912e225dc45f8aad11ba052409c8277014e04f40a58d9d14d228445468e6d1f02330209cc6d70b5a271c29f8015074215ba085c991004e25ea043c0090722230c0448075010e056a084c0251a91021e00480f907660754508880b004a08946a48027107e05f453f836f0742021a05accbb0d4e18f2044ca05004e2662043c6a7197500f61158a7c804b0094785803c80eb0ce44d6403d9c62009607c800900f21f0c3018141004a0b1401084fb1e02060401e8d570b3e042c1dc86af016a2b2c5088b3502a2058c0cb8719092222bc48d8971010e3e54317862d14c623a46818655041a01d4500836d08260e9a03accb704fa254a01ec009004a13ec78082c500ea056c004802509f63c040108141044a00f41d98a01004a008400484fb1e020b1407c8603066228445ae874912d622ac62480f3139e298a01ec0250042089400484fb1e0203e430188ad14220cc43a388a4804b0af409c814101f2180c3e18079001226ac2cf8025020a065c6dd87e7141a25ac4b2891b10ee24040fa81290ab202bc28d88f31082115c0444025804a03e430187c30fce25ac455895f154a28e40a08991027226ac50283b7149a230c084803d02e1042607c86030f8601e43f3896b12be167c4b4891f02820edc0d4896512023e745738aad0212156422b802c821303e430187c30fce25ac4af859f12d2247c0a083b7035225944808f9d15ce2ab4084802c804b0094461800903160e347ab419781f21f0c03c871f08a236820c5c00910163542012c0f9027226ac012814082e30024256817103c228420b8c4ad055900b644488af076e1e8c07c8009017608f40164139828204e451541418a92012407c41398012007c46180f90c061f0c03c87491b761f9c5328ab512d622ac4c58a0519d605745088c4901e604441128194826b004c0ed8097012a06bc0d98cbb01b623ea092cf1f053a1d541c740f99b460af206bc7db01ad03b60e48135066d015638f805481831e4429e80c081c710fc39d40e189f61bfc1c6903c81b71f6c06040d98236055407640d59756039c06a40d78f221f7473340d5802615c40ed8095035e10ea066c4fb0725031e08f83c4806b37c401a8e228173067c7a084011b0d02ce2f1805b8412160a024cb0f0306002405c8739009226ac33a8a59132228e402d80790cba05cc063844b0165031e02d8a59009226ac2cf865d06ee01040638f988167167c3d186030f8601e45658b350e3222bc4b880b3081a0be2063c90711560f0205cc257118502ce03c87a308a2021e2cf86030f8602d459a885f123625c409c850280932c3c0c1805b0f86002400f88c303020af403c899114b219d430183550166021c2ce844b0e72096436b87491926317c6a38d8d14ca257c4b288d7123625c429685330f6222e44808bf917ca2f7c405822501e60e542008c470fea18a43a5817511f6055c0c98d9d0b1a012453484771422127c28c80768167180c03c808719262594495818a810f291c0388009003e230c33a83550c060af439c8aff047e1d24649825911f62ad44b584af1156021c11240a794960e7a02dc2bd00b61ce2043c11106fd02062a48a6505f60cd2027c04f14cd018e4ea829100c501ee1fd8a1080c327544d58225077900be3ff806707a10026017800901650156308844720f21fa2017c00905fd00a6429835d11060fec31689c11979008e2408ae7154a101c4298ab906a20b02004c00900f20af40a881630052056c0118a7f0e7200bc10a80610fc21c843e1860b00aa004461b8647142225ac4b2896904ba0f6c7d188771256247c0c3838501e601642d18d8b1ace1a240e284750bf6036c67b406180461c22017c009004629fc15e87390052056c0b1815100f20a4438487e10e4200441038d51055a0e1c50089fd151a1e4c3cc83b7014e298c4af830d0b520d0a011c02902b6058c0a882bd001201e416284090f86)) (q (ReplayFast.packedGroup 6 0x3962002c025000a000c0048a5909f63c044fc80f900920ecc0ee8efa800b280400c88c3057a00140c1880300060ecc07c81dd19d1001600c88c3057a000c07c80050766077472c4005857a33844ea89910032230c1aa8079000a198410e8003004a03e454187c30c1630dc4a8895f12d625944b4852d11722b9c455892b123e084c4d58023148e1b047a9805d1422101c1fd8853077e1d340d080550a0d0176523800301f22a0c30587c3057a0024174849100c216ac0048cd104962dc2011c0191186000c541807901f230dc4b588ab042626ac4af8ae7117225a41aa860b043a1f0c002866112a227544c88025001212240118a11080e270468a83fb077e155c3a681a11096213c624883b113a3354410810d0382070c02e832d0a2e02f2011c071057a002417480f9092218f43778aff04b20eec5bb848711f60f3c0748b16800b280400c821d11860af40028f0d0032230c15e821d1cb200161aa8003004a03e400487c30c1630dc4af896b12d22a9445c8ae71156247c4c582130216060c4d589d50046284420388831e2a0fec42983bf05f6299431481a1189216ac0658ad7021a04f40028239073d008e15e800905d2009407c849104962dc41e18a4700460186532802d8b2e0e72011c00904b210fc01282bd16e20f0c19a4019857a002427d8a0500323964004839109f60af41c983b7000603e40118a1106162ecc61c4023801213ec15e83930722008c523802d110e3a12016c00909f6008c52382bd00f20e4c14086c30722264402c83b7005a223415c4023857a002427d800301f201e41c9839113220c04532802505f61b0c33085a70046249c1c6903d1a1615b2011c2bd001213ec00180f907260e444c8830114ca009417d87e1071a24cc55285a706ce01e400484fb057a0e4c3618391076e019400180f901da40f42b684f5037e178464584010161006600484fb140a006454182bd001213ec67040198f4600241c884fb057a0e4c1db80f9000608544c8860b0602299400c8a111872257c4b58aa511722b9c011883710ee12b444183fb148e219468682790202001200cc00909f60e444c882bd072603e4001830114ca182c1db821504c60064523842d0b460164030885d110e24646ea8185057202ec658406195ce002427d800301f2182c03c8391132201642d187c30f460edc10a8025005a25a4446892f03e21f8c15c82bb0e3e09f413c838d11f6034c03e868500c21e0442f8dd5014501f607c8079089e33dc40c89450f9901865738aa5000603e430587c300f21e8c1db8215004a00243428781014604046ea882310c201f448e8bf9047900b6573805901f2168c001860b0f8601e43d183b7042a00945e7891f10ca37546b889ff0bf6391407a802d12522ab467d81f119ee0d7c28340538a6e0532018c0070b562d540ae816916962ce200cc0f9061a1f741474003857a054461f8ce900320184004808700620424070800311860ee44568a1102120a940b580091016022c38b808d058a014a045c41306da202c04480470f5e0e9c37b400380f2021c004801901c2230c03083b900621b0c001811480a7002407080f914fe07440d680468007058c004801901c2230c07c86070bf217d403c808700621b0c3cf86610f86018440587170e32000c50881fb08260224218400391ca0254453882f1152247c4508ae71172133c44a88210772009407c80091a6e0d5c4e086671602000c42780530c5e0aec2cc80b6808f202c209831b008d00c60128d490116021c00c80610012038446183b9115a284400480e1101603e40188717011a0b140e881ac8063002440584130636022402382c50c4600c414d812a808f02244058a7f008e18e406382db079e073c161408b8032021c07c80610212022c2d185990c86002407088c301f2058c0c380a704ba07441478a64811701e404380090032038446180610772025c08a816301f2181c2fc80790e32029c47280950c5e191404588d11152061c21a88db1ad5025e07c86070bf217d400c8f1f010e1f0c030802500121afc2168d4902c6038446181810772022c7288a7f014e025c37c86a71f8228444678978814f060407c86070bf21f0c03c871911ca3f044b68094812f00946a4842d01f2002453f81d1035a32ec20280971bc102561dc88d8811700946a480f90c5218bc5cb8c74810f006403ac183008100666748a0101f2002403081090032033446183b503061ce458780751016092c0638081043e089c04480a914d206b416c81b3079d020631c880b026a011c13382dd058602440e981e280eb07545084047826a0dbc1d08cba803333a40848009101601d40438a0100f201841dc837701f200241aa816303aa284404582c5010203cc098811f008e00640c388a501ce16fc2fa80d68103002407c807900c20ee40ea880b058a0234044828106aa1b0c0b580310102298c2d487ad04de0aca040c00905ba1f6c1dc80f917320204200874b1f1e06d2045c2a50012202c07c824114fe0a341d0863901b501d60848009101601d4043c08b118501d607c80610212002440583b900ea0b14500874702c60754508808d0112021c098811f0032229410082db0bea1f743ed81fb06e63562043c08700610226405821f044e0d8453480a905b2072c1614031858a0024018836f06d1021e16282a502d6) (q (ReplayFast.packedGroup 6 0xd343264019829605a411280190742068c0d480e50145006600c8a650c5e08940cd853f02360d240e1812502d2052c0668a05024e15bc0588123035232ec15f875303261dbc5fb850b01860762091c2250236027c0d88a1103b2101c429809912f2367455b88b7024504e600483550f8606040ee883f044a04e460a88a511422a3c78d86070bf22b9c4b28a651d2a18bc7e0413983ba07540408a1081cb0afc2b3406180c22a0a04fc53d052606cc1e585f280c3018400486a5140a29fc04f81dd101d027e5028c15151e25940a58169174a3a5438b87250146203c0538355114a17d4547896511422b9c3e1818102d239b44fb8fc1142218bc09c8a650e1603944a1406194fe002454180db029605a404380a31942203c3528a0503aa0774508811f01120202004c16900120b1478081490f5601841b2819503f2076c3cd4061829207e401181ca801328ac541800911860e0c1b280610196300c51183db013e030421f81cf03c61f7c0dd81e109b1078e06585f109ae07860aa887a80c3018453f41db9e3e05a435c86b3053a074e387875a800715ec001417982f2000a0e8c31f0005073e1758002801b00340014127824e000a0e5c20b000507261be8002836f06dc00140438086000a0e3c5850005070e1a3800282cf059c00141c18852000a0dec4370005068e0d18002836b264c00141ad9366000a0d4c9d90005024e049800283373ea40014197981a000a0cac40b000506462ba8002831b2ebc001418b9122000a0c2c5c5000505f6368800282e32b8400141698cd6000a002c00508b90536367800282971b2c00141498d9a000a0a0c6ed000504fe5b78002827b08d4001413995fa000a09acf77000504ae8398002824b096c0014115a06e000a085ce090005042682580028203406400140fd970e000a07dc68b000503e6132800281eb302400140ed97fe000a074cfdf0005039e7ea800281c3157c00140df800a2e8a06dc2530005035e689800281ab315c00140d1849e000a066c2610005032e13480028183095400140bd8dc2000a05dc469000502de002845a816b11ac00140b18d2a000a053c46f0005028e34b8002812f1a3c00140958cde000a045c66d0005021e18e800280fb1b8c001407988ca000a03ac6e900050196372800280c30e0c4d5806105ea203a030c0031e3e19ac532825500060e0c1b2903d1aa20f6c1348c091dfa058443d841b06750176101850e802b000c78f866b0d96049c34e831d0d2e39241328b6f18362e5408d8155162217bc00a40558a7a0ea2014c0031e3e0cfc43c400995060af46d18003118600241c889ab004604b421487c3132228140db8a4714220d7420380250522182c01f87eb0e4a1c741348c09005224640248a650b2e18bc5bd85f712f222fc12840498b560fda014c7a311722b9c014403f8c162844203835d0f4626443e1895f12ce22e457380d111060efc1fd89c110a6155c16881a111c633e40528725089213b2012c9870005008e12f80028033000c3d885ab107e08940ca8c5502ae0a544ee4009950628ac00c88c30012008c03283db1422368c0018a051322002c152830114ca09cc0128a4704aa0c82012c0030c16085420387a30f860edc4c8816b0cd61a04584862d004a324432c402580b2182c10a83b710ba21cc443891912be0092011c0091b46000c828800313222814180827314ca182c10a87a30f860edc00582a502d619ac0b38a4700b21a0400d8a7f0d96008c50884070cb22c2442e8873110e24644af862d004b37546868c8513fe1fac38e8a908013000c1488207140a0edc00484f1045215540ed8a65033a051c1938a11035e302200dc8f5000500260018255140a0edc00582a502d619ac53f86cb004628446de8a6504e6002432c8a4710ba221c48c80590d0235c4642801b117a22ec4588971095a0c3c1fd401b8006101c1ae8a7f11ea1f0c4c88883077e0b44165801b116225cc1fd883d10a5006e001819d0d9626442568ab904ee04f409f89d910f6175c26b801b1035008e00186cb0cd6049c47a8c09078e27640218cbb03461d4c18940198006230c12f89d48013000c14783a10abd001633c800382a200946a482bd0006200c0118003857a396400c807900120af400280e1118601d40c0800301f21f0c3058c371222257c4b28969121224cc495891f1a561c7c02489ab00aa291c23f844f1d522994317803f09150156002801900120af407088c300ea01244d580f9000630dc4b4891f12d622ac03c860b0f862444221895f0cc2015453284850c5e158c200805d06622844624866701e614b46f7405d804a2c5407c820d0ca2144c25e8067032206346dc8e6f0755015600482bd01c2230c29d8ceb1bde28440798c488093000c07c83b91e91006615e801910060064011c02702b6002415e800501c2230c03a800301f20ee47a48ce880330af472c8009057a001407088c3000601e403a801913561ef4508835701f230dc4b588ab06fe03ec08680f312ca24ac4af8ae70f9e26441528181004a29fc0118a47085a015405186830cce1c642838fc10a6a0b8a011c009057a038446180030f7a28441ab80f9186e25ac455837f01e6257c57387cf1e3e06040128b15005e1b54755819b04da23ec5f384671b8e049200cc00500120af407088c300ea000c07c83b91e92) (ReplayFast.packedGroup 6 0x26ac4618a0513aa002c1408021046e036c4c5888b1142229c194832b154a20bc0c482b9009a2dfa010c009018e059c5328147031222bc545898a802b1e3c3cb808b20c1003603a8079001a063453f400d81a2031c09980790ade14fc0cd4009801a00840068803001a00840068015058a00240084015801a1eac0a4800902d21efc01d807b001a05243d587bf0b1e071c7808029001231e400a8ce90c0a005a01dc00d02921eac3df858f038e3c0401480090ffe035c63c803b0c0a005c4d68a67042a08ca01dc029001a002452d89a10de63d22014c03b0052012c010800c809700340a48b6d02d20a446a880c1008a032c097804a805300343d58149001205a401087bf00ee00a403dcc290d6608b426a8707021500a60068021007620340148f01002a33a40ad8d63161d01de00680210076203401480091e021ffc06b801519d21d247e180559ac6268a01dc00d0076008400680cb0f5605240b4829101821efc02284d9009710f4116404586d604741c3403b801a0084406801519d2003478086030f861f9c4b588ab0139005600682c50012295a006cce51456368c54180451456291c00a800d06ca006c017800914b21674301804114720e240b48c370e92257c4b5896514ca22e4573883712021cdc06080cb01ea3bf42a181610802104c20d8a110ed2417401d89ab1f8a091201dc59d020a085402c81e5007605fa022ca8314560054006802f019612240048a59186e1d244af896514ca037c57389010762120414d89ab11f634643ba80b8805f0a446a8811d01e900566728a2b1ad228ac00688c3150600bc523800914b2180c2ce81811322012c4d587c31926005400b895f12d210042098aaf022203fc45c8ae7123e155c50880ab17f20d5c03b4015801a3c7c00a800914b21674301801701e60444112800d001229643a48a6502ba3162017ca2b00aa2a0c022800d005e171c117819902b212bc0a6807d0f26288c050807b017610ec50c880f03a501f62e3800d005e08bc25785d1001201f4019813a80fb003401785d1045e171c0a68f1f00120a9c08b8db9075e2864581841d0142203c26d875a808b28ac0048a5909121d240068a65008a073203dc5c71c4a03740544055950632fc46189ab0097003402080091ac62962022c15d134d010e28d8497016d00fe1b6841305260112018c29100490036515800d1b4500ae20a8220801b338c5158043006227540048a591506180c5028a390036063c532802b192625ac41b800d148e00fc0db89ab076e1442006c00914b2180c5028c9312be2b9c0b4814d001a2a1c1ed874b00f500ae50289d500360a4453f802b076e00944d5402b8296002452c81690f6200ac508808d133900ae1b381690296030407a80fd1eae0f1c0d787db034632ec05184f503bd00360658d99005600344d5402b940a002452c8a39132205b40158a648087230c5028a83006227541d9800913d100de52c8e93135500c60118a0511860d540048a59150600c433b84cd006e30dc0888176806f2a0c3e183550302002452c8603147226440928749192629944af896512d2074445c8ae71202247c523859d19ae086c5fc803705262844203807720ba0efc40d8243089a01fc02540379506002452c86031926257c5738181132225a448f874914ca0744523859d043622e455287c30c7a29943d8822506aa06040be89b1019a10043fa874b02e205d413b811711f60e7c0ab810f1b3a0efc5348a1080632a0c3e188c302fa002452c8603140a28e44c881690b16049412487491d26324c4578a651356257c3d882250cb22844149817d0c7a26c42008a6912a609dc55b402b8f6205a40a68118801300dc0138008803303bc07581d9032602fc04c400999ca002200acdb918d10026515801914722a0c0048377002a35a453f87c3006e00c453280071e3e05a40a5802b1c921acc02a874b0e2e38f46df402b829600dc03c85c1008607dc29e8e15075d005601b8019002a16f406c822f0056036c47d4015803200dc01880150c79015636d813e803328e400c403780aa008403e87ab02920b140b481f90f7e1acc11681db09b61c1c0bc812b006e306c09a409d8306262c500407d80aa1eac0a48169109a01f2046c65912bd01f60fc86a880ab28e4671807d00122a0c4d5809d197e0e2433a83b914563c7c0b48f4901861c5c5d2896b11562f3450880550526068c04640c3871219d41dc8197148e168c02c8a7f032e291c1c4867500160a941bb8f1f02d2052c05186db088600dc47d813f053611dc72481a9094214ec568889f11bd027603e8009135628ac5418d69013a021c53f409d813a29fa052c5f50bca0a344568cbb0fb6284204ec3890cea065c52380590b46002c1dc8a2b132206040b4814b0146110c7a4804714220d5c5e688a11152229c45c8ae711b620bc69b89c11e6a027415d405d86e214ec05281611e82017407840a7814e04c432b40a589ae0e8408f81e70cad01f651c8ce30031018603e800e80330af45418a7f0f860184004818102d2052c0938a0506aa203c09c8c5113aa04940e1834903360344069811b0a7e006461b895f12d625a457388ab123e0dfc08680a506ea030c0df85e50bce136c0f4870b04e639242b18dbf08021d2c1ec834b0d6d030e30587c3030224b4080856f14ca163c058862f1d72)))) (q (q (ReplayFast.packedGroup 6 0x195c00c852d088608dc24e85151521003e29d87b5001e17d414683a1014a229400a83530f35003e29d8991147226ac1c486750f86291c2d18059005203cc007801b039100a60048381180a229c5478219042220bc4b282b90da609fc413401b8012291c4d580590b4628e44c8879f0cae04f42218a1106ae2f3445688a111522a3c2fc860711722b9c46d896513822d1c79a8e951601003e063800e802729fc006800311861af41c48001150626ac5238675002609ec42f8b64802700045418087008e284400985d301b600642fa88ac8033029c41640138012000423f87b501b6031c007828d074232ec00a80f900ba1362007c0090f6a14ec23f80a70cae24fc05a8c1b00ba05847a080150bda03c2006c2ed00073394006800300022a0c4618a47140a275400483b306aa28e44c88051114a3c6c532400d8006002400089ab1186291c50289d500b2370a005c0870112036c06380808007296400580031186003400782970249003e5028001148e2a0c0ee800f14ca0bec2d5819b02a60dd40ab8a3315862b5c2f3850e801f002461b895f1212165c23c856307162cf2006c0090006003c1a4800b1186000423f8a83148e28143e18c370c160d544af896911722b9c48f802d14ca0bec2d5800d1422101c42983bf0c5206743fd8a330335003600485ab001e01841a48125019a000423f800d01661e243c681270136192c0df81b914d2322a006c0d10cf5002e00480031186000400780610e8e0d245418a050f86002c149880b142200342fa828d07422d7432581a312be1dbc5738c70801b00240cd853f140a0d240668225107e1e7c00082b70ade29943db80b50162025c317864b00321dbc3cd81230e1e32ea005c00906920334112883f136210041dd806b14d22844092819b0a7e002c2fa828d16ba02644af883903ad002e009856f016a0262001c4cd1186000c54189ab02060032001c4cd11860a943a381251506281400d8e0500062844149800a800726ac51c8991080e00cc4fb8029000500ce004879f0aae2de4736402981ee041c20387c313ee245450b895f12d621ac45c826b1ac9006e06880c6801700040538657128602d40058cbb1f22066c1b18306801704f40d98319013d000667280011b45000e4d5804100e5000600080270016000c4d6801b14b6041430282150002035c027401b80360002001c0090002019416280291e0213a400180108053002c000801b0052035c01982f50e922682019c05514a500a600580010036035c0148fc30036258c61e82f5134100a652989a3139a258c749401b80ca07e4001c1090b7e01e403282c500de394c6378c2a80032a0c0048001090a000c0058a6500360704505401b9186006c52c8c7b120225943058b8f06b5006e2e081bd14fe062c3b580e880032a0c001800100362814014822b05a5006e0018001001605ac2b989911472006c52c801f00462c3c0db8a11003b00241ae82810f4e1f243058c93080e257c4b58aa511722b9c3e9889b1d821da41df89c10342053c42c885b03fa0f52000c00b000616d4461801d13aa000450280290f6a05741158a7d1b72019c79440018012006c52c81111472182c2b9816b0912369c14588a1154a062419981f3022213fc3f385ff10661f1427288e51196215c00080b6803b002c001801b14b2230c08882a50cea0d541bf8a8f0591006e00485b50322070429d89d51186023c00d80290f6a05746dc803c803728141458c3680072a0c001800b13560bd453240039506002c244801d0066000c4d5801b14b204142cf860b186e28344b58965123621dc48085cd025215646a78085015e010a001c53b01c2059c2d385870242000c18185e5030a06fa019c033006e26ac50289d514b22644004800b020a167c1db82150c161f0c50687e71d920c9457a88af10be25ac3c185330c660c2c66e8877178e033c73e403780460072019c01d02ce048407a401d8066007446186bd006d0076176801c8067002c00e85a702ce01e401f8033026d00fe0cf8f470836309c287401d8012002c3058489099a00fc4618c79132228e44d58a0514b208546f3807306aa167c37d8b3518661dec299853111522a3c53888af003a21d44b28143025205bc0e280b7015a23244658867050e069a01fc00b02ce03cc26688c3001b30dc4b588ab152a2812005c00b004e002c40680090016035c242800d00ca0b1403c85bf021203b403780d100d2134c26a828d01c5003616280c91da5002e6b4800b0062002c1128a831186003401f80291fb500fe0068a050076003411289d500e21d240cd8b0b095d003652c800d14fd00ee30184ee80531ed40ae87590b6a01b42368c7e801b02f40064021844a33ac209803f0c2a10c40d588e0801b01e42e0883f01ce06344ad8e6f0359002e0058291008a03d2005c00b018a2a0a005ca59001201e40058383040e059c63581950ade17d414683a115f232ec4d58063140a29941db8281028e003450887c906ba05941cd400d801206541c183670f6e0452005c00d00162a0c4d588c31d8e008404a803b0052284201dcbcd151e25943e487e514fe1c5c0c540298042025401f80291976035453f4021804217d414683a1197625bc014c08b06da104c1498ca5031629fa010c0c700f215bc3ca853d087e29fc0a0818a8017002400684cd1472) (ReplayFast.packedGroup 5 0x2222002c00900060a4400580130d8a1f84000847f14020a040ad83b71d16005c1628011000a298a00bc0c11206002450884070461005600f800280272c3c0118002801700040c340038016009c001400b8006203400580031e020b14769818313520ee401c8e9319d1002e00188030012000423f80030016003478082c5030626a45228a630842002423c862f0b46060c02c83b9058a28d44c68389030233a449a87c30e9e1d34007885d11aa257c02b82b500be0514569897316f635bc4248d730bf22d72007c00908f218bc484893315ce360c2be8d0f16f500363d78de30a7616a40bd805b016617ac01a80fa801700240008003058a11fc0f680058f5a14ec2d480b31c5615aa001cda319c200240018001148e167454186030f86230c51c89910f3e29fc0028c930e92257c4b5896512ce25a453288b915ce22ac480891f17f2335c005816b001a33ac0208a1106ae417c4e08c490222044c397821b03de1c044128845152233e467f8445010613b2006c603192625ac4558001148e167453f800b12d2247c4af8ae711721f0c51c8991140a262c4ea80610692004c004835502d61e7c5fc821b001a2844203905d077e090c1bf400d80120894149802b08620c54151400594fe000c0008a470b3a2a0c30188c3010e00343a48a65001e0014009c111002d003e0928a0500762752006ca7f00060004523859d1506180c461800b935605cc61d4005801233ac31c8007044a202c2188aaf0832024416f82a101f2036c5fa84d88007338452c8009001a000c1c4879f000211fc007816b1d52230c005899114722a0c523867514fe29943e18ff51b9a11e431789351c4e1d3c3a6801911d223040028a110026158c75c820f0821001600487c30c5e006449a874d0e9e1e7c23c8e27000a005200cc7250c0e145471c400580120d5c49a874d0e9e18bc23c879f11d2205c42a88c90032228446a800500ae128458082a9136a34da00cc0090c5e11e43cf88b912122b9c5a389ef00a62cf200ac00906ae1e7c5e688ad114222a430388b915ce236c4748b470fa9004e149802080170024000847f1d52230c3cf899114722a0c5238a7f14ca1f0c7fa8dcd08f218bc49a874f0e9a002c3058eb90fae389c10b820f1085002e00480870c721f0c000847f1d522994112880b001610c45088401155e0d5c348809112f20b0c45f82c6801f000c1c480011186004c00789ab148e1a8c33a400f8012003435e800307121e7c000899114722a0c4d58a470cea1f0c2d180591fea00a407980f7020e003c2e98a6508f218bc49a8e270e9e1d3400a85f50fae2bd428a85190b5d005600484790ad6)) (q (ReplayFast.packedGroup 3 0x267c17a8a3e802f00443f08569000500563f08003000a0e0c2b440119cb200240018005005e26ac10a8001148e168c1c486750f3e1f0c305801114ca004e3f6800f123100460048003000a00bc30587c30002291c4d585a3071219d402c847f0f6a004452c85d5020a32741a28474802300140018011084a067c07a401180062bb407a400b800606d45414005834a368c0058013002200140a881631402009c00a816b054a000c0db8a11002e006400e8a588033299400180010a9204b417d85ab011e012407a401780120a0431789b51e2900460018005052200c41628092800b00240028013001628040ad8e850a02) (q (ReplayFast.packedGroup 2 0x4154532862f08f224d43a4800f0fae07ac3a68d491232145428c812d157a083c07a8b010ee205540af8b110bae06ea008c00500060a441d6400d801a3c2c008400d80120044002800108fe005c006801902b6002400a860b000a1f0c3cf85a3042a060c0098eee80330024000847f000a004400b800d002a) (ReplayFast.packedGroup 1 0xaf46d1800d004e0004005800c800300340138009000600140068007161e000443f80110c160d943e1879f08fe291c4c88a39004a06dc6e684251422)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h32 h56 h58 h60 h63 h82 h92 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3302 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4045,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,Z2340⟩,⟨⟨Z261,Z3483,Z261,Z261⟩,⟨Z926,(R Z4163 u56 56),Z926,Z926⟩,Z1799,(R Z2562 u58 58)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,(R u82 Z1121 82),Z1957,(R u37 Z2712 37)⟩,⟨⟨Z569,(R Z3909 u32 32),Z569,Z569⟩,(R (R (R Z1314 u18 18) u30 30) u58 58),Z2205,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z790,(R Z4071 u32 32),Z790,Z790⟩,(R Z1603 u127 127),Z2374⟩,⟨⟨(R u71 Z321 71),Z3563,(R u71 Z321 71),(R u71 Z321 71)⟩,Z966,Z1842,Z2613⟩,⟨⟨Z476,Z3763,Z476,Z476⟩,(R u71 Z1174 71),Z2054,Z2771⟩,⟨⟨Z605,Z3951,Z605,Z605⟩,Z1378,Z2238,(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4107,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u101 (R u65 Z1704 65) 101),Z2435⟩,⟨⟨(R u71 Z362 71),Z3608,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u82 Z1000 82),Z1868,Z2650⟩,⟨⟨Z497,Z3816,Z497,Z497⟩,Z1222,(R u121 Z2102 121),Z2800⟩,⟨⟨Z653,Z3978,Z653,Z653⟩,(R Z1472 u30 30),Z2264,Z3105⟩⟩,⟨⟨⟨Z179,Z3434,Z179,Z179⟩,⟨(R u82 Z906 82),Z4142,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1750,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z415 65),Z3661,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1064,(R u37 Z1906 37),Z2685⟩,⟨⟨Z535,Z3874,Z535,Z535⟩,(R u57 Z1251 57),Z2154,(R u128 Z2887 128)⟩,⟨⟨Z704,(R Z4013 u56 56),Z704,Z704⟩,Z1530,(R u101 Z2304 101),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3307 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R Z4050 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u63 Z1568 63),Z2344⟩,⟨⟨(R Z270 u5 5),Z3509,(R Z270 u5 5),(R Z270 u5 5)⟩,Z938,Z1818,(R (R Z2567 u18 18) u58 58)⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u101 Z2732 101)⟩,⟨⟨Z573,Z3922,Z573,Z573⟩,Z1341,Z2220,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3330,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z800,(R (R Z4075 u32 32) u56 56),Z800,Z800⟩,(R u128 Z1642 128),Z2382⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3569,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z978,Z1848,Z2619⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,Z1183,Z2059,Z2780⟩,⟨⟨Z626,(R Z3956 u56 56),Z626,Z626⟩,(R Z1389 u92 92),Z2252,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z141,Z3386,Z141,Z141⟩,⟨(R u65 Z853 65),(R Z4124 u56 56),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1725,Z2444⟩,⟨⟨(R u71 Z367 71),Z3632,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1024,(R u37 Z1876 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z509,Z3823,Z509,Z509⟩,Z1226,Z2117,Z2805⟩,⟨⟨Z679,Z3986,Z679,Z679⟩,Z1489,Z2268,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z183,Z3443,Z183,Z183⟩,⟨(R u82 Z910 82),Z4147,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1754,Z2511⟩,⟨⟨(R u65 Z424 65),Z3668,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),(R u37 Z1913 37),Z2689⟩,⟨⟨Z545,Z3878,Z545,Z545⟩,(R u121 Z1270 121),(R Z2164 u122 122),(R u128 Z2894 128)⟩,⟨⟨(R u7 Z713 7),Z4026,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1534,(R u101 Z2313 101),(R (R Z3183 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R Z3311 u127 127) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z765,(R Z4062 u60 60),Z765,Z765⟩,(R Z1574 u32 32),Z2349⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,Z947,Z1824,(R u82 Z2580 82)⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R u101 Z2742 101)⟩,⟨⟨Z583,(R Z3933 u60 60),Z583,Z583⟩,Z1355,Z2224,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,Z4086,Z806,Z806⟩,(R Z1653 u92 92),Z2389⟩,⟨⟨(R u7 Z339 7),Z3575,(R u7 Z339 7),(R u7 Z339 7)⟩,Z990,Z1854,Z2636⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,Z1210,(R u57 Z2070 57),Z2788⟩,⟨⟨Z632,Z3964,Z632,Z632⟩,Z1393,Z2256,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z157,Z3412,Z157,Z157⟩,⟨(R u82 Z895 82),Z4129,(R u82 Z895 82),(R u82 Z895 82)⟩,Z1729,(R Z2459 u64 64)⟩,⟨⟨Z386,Z3645,Z386,Z386⟩,Z1032,(R u101 Z1890 101),Z2677⟩,⟨⟨Z519,Z3833,Z519,Z519⟩,Z1233,(R Z2138 u58 58),(R Z2829 u56 56)⟩,⟨⟨Z685,Z3993,Z685,Z685⟩,Z1495,Z2272,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z187,Z3449,Z187,Z187⟩,⟨(R u82 Z914 82),Z4153,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨Z436,Z3691,Z436,Z436⟩,(R (R Z1101 u18 18) u30 30),(R u101 Z1933 101),Z2693⟩,⟨⟨Z552,Z3882,Z552,Z552⟩,(R u121 Z1277 121),(R Z2169 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z720 7),(R Z4030 u56 56),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1540,(R u101 Z2322 101),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z776,(R Z4067 u32 32),Z776,Z776⟩,Z1584,Z2362⟩,⟨⟨(R Z296 u69 69),Z3531,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,Z1832,Z2594⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,(R u71 Z1167 71),Z2029,Z2758⟩,⟨⟨(R Z597 u92 92),Z3943,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1364,Z2230,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R Z4097 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2429 u127 127)⟩,⟨⟨(R u7 Z343 7),Z3589,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z994 u18 18),Z1860,Z2644⟩,⟨⟨Z490,Z3791,Z490,Z490⟩,Z1217,Z2086,Z2795⟩,⟨⟨(R Z647 u69 69),Z3973,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1408,Z2260,(R u128 Z3083 128)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨(R u82 Z902 82),(R Z4137 u60 60),(R u82 Z902 82),(R u82 Z902 82)⟩,Z1734,(R u128 Z2480 128)⟩,⟨⟨(R u1 Z396 1),Z3654,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1051,(R u101 Z1899 101),Z2681⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,(R u57 Z1244 57),(R Z2143 u58 58),(R Z2853 u127 127)⟩,⟨⟨Z700,(R Z4002 u32 32),Z700,Z700⟩,Z1499,(R u37 Z2281 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z191,Z3467,Z191,Z191⟩,⟨Z919,(R Z4158 u56 56),Z919,Z919⟩,Z1773,Z2541⟩,⟨⟨Z444,Z3703,Z444,Z444⟩,Z1106,(R u101 Z1938 101),Z2700⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,(R (R (R Z1310 u18 18) u30 30) u58 58),Z2193,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z733 71),Z4041,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1548,Z2332,(R (R u63 Z3235 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3303 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4046 u56 56),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,Z2341⟩,⟨⟨Z263,Z3500,Z263,Z263⟩,⟨Z928,(R Z4165 u60 60),Z928,Z928⟩,Z1813,(R (R Z2563 u18 18) u58 58)⟩,⟨⟨Z452,Z3712,Z452,Z452⟩,Z1126,(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37)⟩,⟨⟨Z570,(R Z3910 u32 32),Z570,Z570⟩,(R u82 Z1322 82),Z2217,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,(R Z4072 u32 32),Z795,Z795⟩,(R Z1604 u127 127),Z2375⟩,⟨⟨(R u71 Z327 71),Z3564,(R u71 Z327 71),(R u71 Z327 71)⟩,Z969,Z1843,Z2615⟩,⟨⟨Z477,Z3764,Z477,Z477⟩,(R u71 Z1175 71),Z2055,Z2772⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,Z1384,Z2241,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4109,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1712,Z2436⟩,⟨⟨(R u71 Z364 71),Z3610,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u82 Z1012 82),Z1869,Z2651⟩,⟨⟨Z499,Z3818,Z499,Z499⟩,Z1223,(R u121 Z2106 121),Z2801⟩,⟨⟨Z657,Z3980,Z657,Z657⟩,Z1473,Z2265,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z180,Z3437,Z180,Z180⟩,⟨(R u82 Z907 82),(R Z4143 u56 56),(R u82 Z907 82),(R u82 Z907 82)⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z418 65),Z3663,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1067,(R u37 Z1907 37),Z2686⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,(R u57 Z1253 57),Z2156,Z2888⟩,⟨⟨Z705,(R Z4014 u60 60),Z705,Z705⟩,Z1531,(R u101 Z2307 101),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3308 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z754,Z4056,Z754,Z754⟩,(R u63 Z1569 63),Z2345⟩,⟨⟨(R Z271 u5 5),Z3512,(R Z271 u5 5),(R Z271 u5 5)⟩,Z940,Z1819,Z2570⟩,⟨⟨Z456,Z3718,Z456,Z456⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u101 Z2734 101)⟩,⟨⟨Z574,Z3924,Z574,Z574⟩,Z1347,Z2221,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z801,(R (R Z4076 u32 32) u60 60),Z801,Z801⟩,(R u128 Z1647 128),Z2383⟩,⟨⟨Z334,Z3570,Z334,Z334⟩,Z979,Z1849,Z2620⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,Z1194,Z2061,Z2783⟩,⟨⟨Z628,(R Z3957 u60 60),Z628,Z628⟩,(R Z1390 u92 92),Z2253,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z154,Z3388,Z154,Z154⟩,⟨(R u82 Z891 82),(R Z4125 u56 56),(R u82 Z891 82),(R u82 Z891 82)⟩,Z1726,Z2450⟩,⟨⟨(R u71 Z368 71),Z3635,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1025,(R u37 Z1883 37),Z2674⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,Z1227,Z2119,Z2806⟩,⟨⟨Z680,Z3990,Z680,Z680⟩,Z1490,Z2269,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨Z184,Z3445,Z184,Z184⟩,⟨(R u82 Z911 82),Z4148,(R u82 Z911 82),(R u82 Z911 82)⟩,Z1755,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z427 65),Z3670,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1076,(R u37 Z1915 37),Z2690⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,(R u121 Z1271 121),(R Z2166 u122 122),(R u128 Z2899 128)⟩,⟨⟨(R u7 Z714 7),Z4027,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1537,(R u101 Z2316 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3314 u127 127) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z769,Z4063,Z769,Z769⟩,Z1580,Z2356⟩,⟨⟨Z289,Z3521,Z289,Z289⟩,Z948,Z1825,(R u82 Z2583 82)⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,(R u71 Z1161 71),Z2011,(R u101 Z2746 101)⟩,⟨⟨(R Z593 u92 92),(R Z3934 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1358,Z2225,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3337,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z808,Z4088,Z808,Z808⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2392 63)⟩,⟨⟨(R u7 Z340 7),Z3577,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z991 u18 18),Z1857,Z2641⟩,⟨⟨Z485,Z3784,Z485,Z485⟩,Z1212,(R u57 Z2074 57),Z2790⟩,⟨⟨Z635,(R Z3965 u32 32),Z635,Z635⟩,Z1396,Z2257,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z158,Z3415,Z158,Z158⟩,⟨(R u82 Z897 82),Z4132,(R u82 Z897 82),(R u82 Z897 82)⟩,Z1730,(R Z2460 u64 64)⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,Z1041,(R u101 Z1891 101),Z2678⟩,⟨⟨Z520,Z3835,Z520,Z520⟩,Z1235,(R Z2140 u58 58),Z2833⟩,⟨⟨Z687,(R Z3995 u56 56),Z687,Z687⟩,Z1496,Z2274,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z188,Z3451,Z188,Z188⟩,⟨(R u82 Z915 82),(R Z4154 u56 56),(R u82 Z915 82),(R u82 Z915 82)⟩,Z1761,(R u121 Z2529 121)⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,(R (R Z1102 u18 18) u30 30),(R u101 Z1934 101),Z2694⟩,⟨⟨Z554,Z3883,Z554,Z554⟩,(R u121 Z1279 121),Z2170,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z722 7),(R Z4031 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1542,Z2325,(R (R u63 Z3232 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨(R Z779 u32 32),(R Z4068 u32 32),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1585,Z2368⟩,⟨⟨(R Z298 u69 69),Z3534,(R Z298 u69 69),(R Z298 u69 69)⟩,Z958,Z1836,Z2600⟩,⟨⟨Z470,Z3759,Z470,Z470⟩,(R u71 Z1169 71),(R Z2034 u56 56),Z2760⟩,⟨⟨(R Z598 u92 92),(R Z3945 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1365,Z2232,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R Z4098 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2432 u127 127)⟩,⟨⟨(R u7 Z344 7),Z3591,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z996 u18 18),Z1865,Z2645⟩,⟨⟨Z491,Z3793,Z491,Z491⟩,Z1219,(R u121 Z2093 121),Z2796⟩,⟨⟨(R Z649 u69 69),Z3975,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1447,Z2261,(R u128 Z3084 128)⟩⟩,⟨⟨⟨Z163,Z3430,Z163,Z163⟩,⟨(R u82 Z903 82),Z4138,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1735,(R u128 Z2481 128)⟩,⟨⟨(R u1 Z398 1),Z3656,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1054,(R u101 Z1901 101),Z2682⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,(R u57 Z1245 57),Z2145,(R Z2856 u127 127)⟩,⟨⟨Z701,Z4004,Z701,Z701⟩,Z1527,(R u37 Z2287 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z247,Z3469,Z247,Z247⟩,⟨Z921,(R Z4159 u60 60),Z921,Z921⟩,Z1787,Z2542⟩,⟨⟨Z446,Z3706,Z446,Z446⟩,(R u82 Z1107 82),(R u101 Z1939 101),(R u37 Z2703 37)⟩,⟨⟨Z563,Z3895,Z563,Z563⟩,(R (R Z1311 u30 30) u58 58),Z2194,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z736 71),Z4042,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1550,Z2333,(R (R u63 Z3236 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3305 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z748 71),(R Z4047 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,Z2342⟩,⟨⟨Z264,Z3506,Z264,Z264⟩,Z932,Z1814,(R (R Z2565 u18 18) u58 58)⟩,⟨⟨Z453,Z3713,Z453,Z453⟩,Z1129,(R u37 (R u7 Z1971 7) 37),Z2722⟩,⟨⟨Z571,Z3914,Z571,Z571⟩,(R u82 Z1331 82),Z2218,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3327,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨Z796,(R Z4073 u32 32),Z796,Z796⟩,(R u128 Z1636 128),Z2376⟩,⟨⟨(R u71 Z330 71),Z3566,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,Z1844,Z2616⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,Z1177,Z2056,Z2773⟩,⟨⟨(R Z621 u5 5),Z3954,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1385,Z2250,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4110 u56 56),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1723,Z2437⟩,⟨⟨(R u71 Z365 71),Z3613,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1021 u92 92),Z1870,Z2657⟩,⟨⟨Z500,Z3820,Z500,Z500⟩,Z1224,(R u121 Z2109 121),Z2803⟩,⟨⟨(R Z675 u30 30),Z3981,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1477,Z2266,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z181,Z3439,Z181,Z181⟩,⟨(R u82 Z908 82),(R Z4144 u60 60),(R u82 Z908 82),(R u82 Z908 82)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z421 65),Z3665,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2687⟩,⟨⟨Z540,Z3876,Z540,Z540⟩,(R u121 Z1265 121),Z2158,(R u128 Z2890 128)⟩,⟨⟨(R u7 Z707 7),Z4017,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1532,(R u101 Z2310 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3309 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z4059,Z758,Z758⟩,(R u63 Z1571 63),Z2346⟩,⟨⟨Z284,Z3514,Z284,Z284⟩,Z944,Z1821,(R u82 Z2574 82)⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,(R u7 Z1145 7),(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z577,(R Z3931 u56 56),Z577,Z577⟩,Z1352,Z2222,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3334,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z802,(R Z4077 u32 32),Z802,Z802⟩,(R u128 Z1648 128),(R u63 Z2385 63)⟩,⟨⟨(R u7 Z335 7),Z3572,(R u7 Z335 7),(R u7 Z335 7)⟩,Z980,Z1850,Z2630⟩,⟨⟨Z482,Z3780,Z482,Z482⟩,(R (R Z1204 u32 32) u56 56),Z2064,Z2784⟩,⟨⟨Z629,Z3958,Z629,Z629⟩,(R Z1391 u92 92),Z2254,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z155,Z3390,Z155,Z155⟩,⟨(R u82 Z892 82),(R Z4126 u60 60),(R u82 Z892 82),(R u82 Z892 82)⟩,Z1727,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z369 71),Z3642,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1028,(R u37 Z1885 37),Z2675⟩,⟨⟨Z514,Z3825,Z514,Z514⟩,Z1228,Z2124,(R u63 Z2817 63)⟩,⟨⟨Z682,Z3991,Z682,Z682⟩,Z1493,Z2270,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z185,Z3446,Z185,Z185⟩,⟨(R u82 Z912 82),(R Z4149 u56 56),(R u82 Z912 82),(R u82 Z912 82)⟩,Z1756,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z428 65),Z3675,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1080,Z1931,Z2691⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u128 Z2905 128)⟩,⟨⟨(R u7 Z716 7),Z4028,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1538,(R u101 Z2317 101),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R Z4065 u32 32),Z771,Z771⟩,Z1581,Z2359⟩,⟨⟨Z290,Z3524,Z290,Z290⟩,Z950,Z1830,(R u82 Z2586 82)⟩,⟨⟨Z462,Z3733,Z462,Z462⟩,(R u71 Z1163 71),Z2022,Z2748⟩,⟨⟨(R Z595 u92 92),Z3936,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1362,Z2227,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3338,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,(R Z4095 u56 56),Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),Z2409⟩,⟨⟨(R u7 Z341 7),Z3578,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z992 u18 18),Z1858,Z2642⟩,⟨⟨Z486,Z3787,Z486,Z486⟩,Z1213,(R u57 Z2076 57),Z2791⟩,⟨⟨Z637,Z3971,Z637,Z637⟩,Z1397,Z2258,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z159,Z3424,Z159,Z159⟩,⟨(R u82 Z899 82),Z4135,(R u82 Z899 82),(R u82 Z899 82)⟩,Z1731,(R Z2461 u64 64)⟩,⟨⟨(R u1 Z389 1),Z3652,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u101 Z1892 101),Z2679⟩,⟨⟨Z522,Z3837,Z522,Z522⟩,(R u57 Z1239 57),(R Z2141 u58 58),Z2839⟩,⟨⟨Z694,(R Z3996 u60 60),Z694,Z694⟩,Z1497,Z2275,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z189,Z3456,Z189,Z189⟩,⟨(R u82 Z916 82),(R Z4155 u60 60),(R u82 Z916 82),(R u82 Z916 82)⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨Z441,Z3699,Z441,Z441⟩,(R u82 Z1103 82),(R u101 Z1936 101),Z2696⟩,⟨⟨Z558,Z3884,Z558,Z558⟩,(R u121 Z1280 121),Z2174,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z723 7),Z4032,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1543,Z2329,(R (R u63 Z3233 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z785,(R Z4069 u32 32),Z785,Z785⟩,Z1590,Z2372⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3546,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z961,Z1839,Z2601⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,(R u71 Z1171 71),Z2048,Z2762⟩,⟨⟨Z599,Z3946,Z599,Z599⟩,Z1366,Z2234,Z2999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z833 u18 18),Z4100,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2433 u127 127)⟩,⟨⟨Z360,Z3593,Z360,Z360⟩,(R u82 Z997 82),Z1866,Z2646⟩,⟨⟨Z493,Z3795,Z493,Z493⟩,Z1220,(R u121 Z2096 121),Z2798⟩,⟨⟨(R Z651 u69 69),(R Z3976 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1469 u30 30),Z2262,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z165,Z3432,Z165,Z165⟩,⟨(R u82 Z904 82),Z4140,(R u82 Z904 82),(R u82 Z904 82)⟩,Z1737,Z2483⟩,⟨⟨(R u1 Z402 1),Z3658,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2683⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,(R u57 Z1248 57),Z2148,(R Z2857 u127 127)⟩,⟨⟨Z702,Z4010,Z702,Z702⟩,Z1528,(R u37 Z2291 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z258,Z3477,Z258,Z258⟩,⟨Z922,Z4160,Z922,Z922⟩,Z1788,Z2544⟩,⟨⟨Z447,Z3707,Z447,Z447⟩,(R u82 Z1109 82),(R u101 Z1940 101),(R u37 Z2706 37)⟩,⟨⟨Z567,Z3900,Z567,Z567⟩,(R (R Z1312 u18 18) u58 58),Z2195,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z739 71),Z4043,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1551,Z2335,(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3306 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4048,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u63 Z1566 63),Z2343⟩,⟨⟨Z267,Z3508,Z267,Z267⟩,Z935,Z1817,(R (R Z2566 u18 18) u58 58)⟩,⟨⟨Z454,Z3715,Z454,Z454⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101)⟩,⟨⟨Z572,Z3920,Z572,Z572⟩,(R (R Z1337 u92 92) u122 122),Z2219,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,(R Z4074 u32 32),Z798,Z798⟩,(R u128 Z1641 128),Z2379⟩,⟨⟨(R u71 Z331 71),Z3568,(R u71 Z331 71),(R u71 Z331 71)⟩,Z977,Z1845,Z2618⟩,⟨⟨Z479,Z3775,Z479,Z479⟩,Z1182,Z2058,(R Z2776 u56 56)⟩,⟨⟨(R Z625 u5 5),Z3955,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1388 u92 92),Z2251,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z4111 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1724,Z2439⟩,⟨⟨(R u71 Z366 71),Z3620,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u37 Z1875 37),Z2663⟩,⟨⟨Z503,Z3821,Z503,Z503⟩,Z1225,Z2112,Z2804⟩,⟨⟨(R Z678 u30 30),(R Z3984 u32 32),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1487,Z2267,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z182,Z3441,Z182,Z182⟩,⟨(R u82 Z909 82),Z4145,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1753,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z422 65),Z3666,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1074 u69 69),(R u37 Z1912 37),Z2688⟩,⟨⟨Z541,Z3877,Z541,Z541⟩,(R u121 Z1268 121),Z2161,(R u128 Z2893 128)⟩,⟨⟨(R u7 Z710 7),(R Z4019 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1533,(R u101 Z2311 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3310 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,(R Z4061 u56 56),Z762,Z762⟩,(R u63 Z1572 63),Z2348⟩,⟨⟨Z285,Z3515,Z285,Z285⟩,Z945,Z1822,(R u82 Z2577 82)⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u101 Z2740 101)⟩,⟨⟨Z581,(R Z3932 u56 56),Z581,Z581⟩,Z1353,Z2223,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3335,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z803,Z4085,Z803,Z803⟩,(R u128 Z1652 128),(R u63 Z2388 63)⟩,⟨⟨(R u7 Z338 7),Z3574,(R u7 Z338 7),(R u7 Z338 7)⟩,Z988,Z1853,Z2632⟩,⟨⟨Z483,Z3782,Z483,Z483⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2067 57),Z2786⟩,⟨⟨Z631,Z3962,Z631,Z631⟩,(R Z1392 u92 92),Z2255,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z156,Z3397,Z156,Z156⟩,⟨(R u82 Z894 82),(R Z4127 u60 60),(R u82 Z894 82),(R u82 Z894 82)⟩,Z1728,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z370 71),Z3644,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1030,(R u37 (R Z1888 u5 5) 37),Z2676⟩,⟨⟨Z515,Z3830,Z515,Z515⟩,Z1232,Z2126,(R u63 Z2824 63)⟩,⟨⟨Z683,Z3992,Z683,Z683⟩,Z1494,Z2271,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z186,Z3447,Z186,Z186⟩,⟨(R u82 Z913 82),(R Z4150 u60 60),(R u82 Z913 82),(R u82 Z913 82)⟩,Z1758,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z430 65),Z3689,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1098 u18 18) u30 30),(R u101 Z1932 101),Z2692⟩,⟨⟨Z549,Z3881,Z549,Z549⟩,(R u121 Z1276 121),(R Z2168 u122 122),Z2908⟩,⟨⟨(R u7 Z719 7),Z4029,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1539,(R u101 Z2320 101),(R u63 Z3226 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z773,(R Z4066 u32 32),Z773,Z773⟩,Z1582,Z2361⟩,⟨⟨Z293,Z3525,Z293,Z293⟩,Z952,Z1831,(R Z2588 u122 122)⟩,⟨⟨Z467,Z3756,Z467,Z467⟩,(R u71 Z1165 71),Z2026,Z2753⟩,⟨⟨(R Z596 u92 92),Z3939,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1363,Z2228,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3339,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z811,(R Z4096 u56 56),Z811,Z811⟩,(R u37 (R u1 Z1677 1) 37),Z2421⟩,⟨⟨(R u7 Z342 7),Z3579,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z993 u18 18),Z1859,Z2643⟩,⟨⟨Z487,Z3789,Z487,Z487⟩,Z1215,(R u57 Z2080 57),Z2792⟩,⟨⟨Z644,Z3972,Z644,Z644⟩,Z1402,Z2259,(R Z3050 u127 127)⟩⟩,⟨⟨⟨Z160,Z3425,Z160,Z160⟩,⟨(R u82 Z901 82),(R Z4136 u56 56),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1732,(R u128 Z2477 128)⟩,⟨⟨(R u1 Z392 1),Z3653,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1049 u5 5),(R u101 Z1898 101),Z2680⟩,⟨⟨Z523,Z3854,Z523,Z523⟩,(R u57 Z1242 57),(R Z2142 u58 58),Z2845⟩,⟨⟨Z699,Z3997,Z699,Z699⟩,Z1498,Z2276,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z917,Z4156,Z917,Z917⟩,Z1765,Z2537⟩,⟨⟨Z443,Z3701,Z443,Z443⟩,Z1105,(R u101 Z1937 101),Z2699⟩,⟨⟨Z560,Z3885,Z560,Z560⟩,Z1288,Z2191,(R u57 Z2922 57)⟩,⟨⟨Z728,(R Z4035 u32 32),Z728,Z728⟩,Z1546,Z2330,(R (R u63 Z3234 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3323,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z787,(R Z4070 u32 32),Z787,Z787⟩,Z1591,Z2373⟩,⟨⟨(R u71 Z320 71),Z3550,(R u71 Z320 71),(R u71 Z320 71)⟩,Z964,Z1840,Z2606⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R u71 Z1172 71),Z2049,Z2770⟩,⟨⟨Z602,Z3948,Z602,Z602⟩,Z1367,Z2236,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4106,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2434 u127 127)⟩,⟨⟨(R u71 Z361 71),Z3596,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u82 Z999 82),Z1867,Z2647⟩,⟨⟨Z496,Z3801,Z496,Z496⟩,Z1221,(R u121 Z2100 121),Z2799⟩,⟨⟨Z652,(R Z3977 u60 60),Z652,Z652⟩,(R Z1470 u30 30),Z2263,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨Z178,Z3433,Z178,Z178⟩,⟨(R u82 Z905 82),Z4141,(R u82 Z905 82),(R u82 Z905 82)⟩,Z1749,Z2488⟩,⟨⟨(R u1 Z405 1),Z3660,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1060,Z1905,Z2684⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,(R u57 Z1250 57),Z2152,(R Z2858 u127 127)⟩,⟨⟨Z703,Z4011,Z703,Z703⟩,Z1529,Z2299,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z259,Z3481,Z259,Z259⟩,⟨Z924,(R (R Z4162 u56 56) u60 60),Z924,Z924⟩,Z1791,Z2553⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,Z1112,(R u101 Z1941 101),(R u37 Z2710 37)⟩,⟨⟨Z568,Z3902,Z568,Z568⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2196,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z742 71),Z4044,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1552,Z2339,(R u128 Z3301 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
