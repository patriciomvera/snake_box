import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2474453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 116560715481146) (lf 123708011454621) (lf 123708011454621)) (lf 103916399599773) (lf 123710025162911)) (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (lf 1728707) (lf 9076870068535266164902)) (node (node (lf 117108257235077) (lf 11274616839) (lf 117108257235077) (lf 117108257235077)) (lf 3154468903) (lf 1008921229322190992) (lf 1958125)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (lf 11437512784544503578646) (lf 5973286937) (lf 2056315))) (node (node (node (lf 872488965) (lf 3195163) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 15101321437)) (node (node (lf 927837191354318982) (lf 3277145) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 44535120453701) (lf 7315742819)) (node (node (lf 118209782145171) (lf 1695879) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 51133264076869) (lf 1007667)) (node (node (lf 8117288054694580748428) (lf 139649252048936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076653869361651826838) (lf 14832853147) (lf 9372081034554964132026))) (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 16913031292) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117023) (lf 15772475619)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 1925339) (lf 68726792233005)) (node (node (lf 101715631349911) (lf 10200973336) (lf 101715631349911) (lf 101715631349911)) (lf 106114751733905) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 10805829783) (lf 12482723892) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707747) (lf 15033172047) (lf 100616656707747) (lf 100616656707747)) (lf 1441187619047702560) (lf 8707908163813707907236)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 663631) (lf 139104127393965)) (node (node (lf 32437539397651) (lf 92369446043676) (lf 32437539397651) (lf 32437539397651)) (lf 12550824099) (lf 1777753) (lf 7986798679)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 33539064504349) (lf 121510330736797) (lf 1843393)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 126456320278586) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472861) (lf 8265145767599913156766)) (node (node (lf 385041) (lf 3260747) (lf 385041) (lf 385041)) (node (lf 10920940892388331913224) (lf 139652339056726) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 55531042054213) (lf 57731273498665)) (node (node (lf 954848892909928580) (lf 1105972) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879702699) (lf 5704933395) (lf 1941737)) (node (node (lf 85837127663781805736280076) (lf 105564391079976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015777091751) (lf 123709622509721) (lf 8389615675))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1597512) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 15101305041)) (node (node (lf 3288473609) (lf 3277151) (lf 3288473609) (lf 3288473609)) (lf 32438613270563) (lf 745549) (lf 16846266603)) (node (node (lf 7896026205551422750854) (lf 15033171975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11215841098488869093392) (lf 12544200349672429731860) (lf 2023669)) (node (node (lf 8117414157133615890572) (lf 105564659515436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107875993) (lf 14698569883) (lf 1711436586065559612))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (node (lf 774711505958748292) (lf 1695816) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866543) (lf 1876069)) (node (node (lf 1812127763) (lf 3260783) (lf 1812127763) (lf 1812127763)) (lf 1053944579064430763) (lf 6241755205) (lf 15906726061)) (node (node (lf 101715631349909) (lf 10201096216) (lf 101715631349909) (lf 101715631349909)) (lf 1466419) (lf 52232775720983) (lf 16980549861)) (node (node (lf 14966579355) (lf 589876) (lf 14966579355) (lf 14966579355)) (lf 7010609527555859234970) (lf 123709890978005) (lf 17114587327))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 15435874383) (lf 127005875314855) (lf 127005875314855)) (lf 12953575601) (lf 1892455)) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (lf 130303739076749) (lf 1712335) (lf 13503516619794991923246)) (node (node (lf 10404369013426501148690) (lf 102265050841116) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674136125476) (lf 6510288983) (lf 17114783959)) (node (node (lf 53330676293649) (lf 13893025846) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977645) (lf 9298167940976811344028) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 13087801408) (lf 2885984291) (lf 2885984291)) (lf 1135012671898615964) (lf 53332690051161)) (node (node (lf 1187975) (lf 3211601) (lf 1187975) (lf 1187975)) (node (lf 101716705222823) (lf 139653010145376) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289221) (lf 7047258153)) (node (node (lf 84023517546408279781031942) (lf 12885426183) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11745452199) (lf 14295916691) (lf 1712305)) (node (node (lf 88521223397517) (lf 11274936360) (lf 88521223397517) (lf 88521223397517)) (lf 105015642841239) (lf 1794139) (lf 16980599019))) (node (node (node (lf 9463472261) (lf 3293473) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 14362894422) (lf 55528894308389) (lf 55528894308389)) (lf 96114251522628260181950494) (lf 6913040483)) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318601250) (lf 1695949) (lf 15772442795)) (node (node (lf 48930482233365) (lf 15435874311) (lf 48930482233365) (lf 48930482233365)) (lf 106114751783081) (lf 121510330785989) (lf 2007219)) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 68725987057755) (lf 16980599005))) (node (node (node (lf 1122439) (lf 3260721) (lf 1122439) (lf 1122439)) (node (lf 1026915284316102788) (lf 15301640264) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9371810785588751483038) (lf 59930430971941)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (lf 59926403964965) (lf 15906513101) (lf 16980484325)) (node (node (lf 6789122479188201341064) (lf 13892780056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 122610110881943) (lf 2023543)) (node (node (lf 8191210140627843104918) (lf 14362001460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224218816401005428890) (lf 139103053766813) (lf 17114833121))) (node (node (node (lf 86321394720901) (lf 3277119) (lf 86321394720901) (lf 86321394720901)) (node (lf 6715398561535624495238) (lf 17046683727) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 108203214755541699262988326)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486540) (lf 1712209) (lf 17114718439)) (node (node (lf 120407060603027) (lf 13892812828) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136010772) (lf 6510288981) (lf 16577650871)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 1826911) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 116561118134336) (lf 12013838499) (lf 12013838499)) (lf 35738356244511) (lf 12986944728738600517664)) (node (node (lf 1302663) (lf 3424597) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 138553901154406) (lf 128104447385737) (lf 128104447385737)) (lf 1026932878448541828) (lf 15638257833)) (node (node (lf 100615985504407) (lf 1597575) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 1744981) (lf 974931)) (node (node (lf 121506572230797) (lf 123156577386536) (lf 121506572230797) (lf 121506572230797)) (lf 7010591510958326464662) (lf 6107586587) (lf 17114816731))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 15302418532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691372719) (lf 106993846205060452603936802)) (node (node (lf 10805715081) (lf 3228003) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 1794255) (lf 68726792478821)) (node (node (lf 10330573015638421438472) (lf 17046757502) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11879686313) (lf 119311307415701) (lf 2023603)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 53332555767837) (lf 2089087))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 14227767375) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356260913) (lf 13134568224772871192612)) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390292645) (lf 15906611405) (lf 15906480301)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 9076798002144061571222) (lf 974903)) (node (node (lf 35736342749209) (lf 16912449588) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 139103322218701) (lf 17114603713))) (node (node (node (lf 95118293049477) (lf 3440961) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (lf 680003) (lf 9076870068535266394310)) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 15101206733) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 5973385241) (lf 966744)) (node (node (lf 106113677893785) (lf 105565599039546) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 105785658223678075989245982) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 117660227125306) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021037) (lf 140202699612375)) (node (node (lf 918828892453732493) (lf 3227975) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920688686960707141640) (lf 125358687682646) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1859779) (lf 9076870067985174806694)) (node (node (lf 117108525670533) (lf 11275395112) (lf 117108525670533) (lf 117108525670533)) (lf 7449468971) (lf 1728595) (lf 16040960177)) (node (node (lf 51129505521691) (lf 11274715176) (lf 51129505521691) (lf 51129505521691)) (lf 11437512780695877238806) (lf 103971162662587912732344344) (lf 8523849851))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 123710025212065)) (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 57729796874309) (lf 7315742763)) (node (node (lf 118209782210711) (lf 14227767303) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 51133264076821) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 11543150636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653868811560468630) (lf 14967070931) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 17046683715) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 15504007331)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 119307817394327) (lf 100065759117336) (lf 119307817394327) (lf 119307817394327)) (lf 12953460905) (lf 9003002017000365523092) (lf 1859763)) (node (node (lf 12819112095) (lf 12885426228) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 68725718491165) (lf 14093884494345342271550))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 15034081376) (lf 127004935774371) (lf 127004935774371)) (lf 1441187619047604256) (lf 9003056068993060733092)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 647239) (lf 9298226494919463764140)) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 53332287348821) (lf 7986798647)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 139103053717661) (lf 139654889996480)))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 138550948364346) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905906333) (lf 9371954918371161129118)) (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715013) (lf 7047274569)) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 102157552558725185994768402) (lf 1941713)) (node (node (lf 85837127663780156267462668) (lf 11274838056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015777091735) (lf 123709622493337) (lf 8523833435))) (node (node (node (lf 2483200005) (lf 3522845) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 1597519) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 15101272273)) (node (node (lf 5435957257) (lf 3293535) (lf 5435957257) (lf 5435957257)) (lf 58827831877675) (lf 745539) (lf 15906726059)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 12544182333624451366932) (lf 2056437)) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 16846119067) (lf 14020088513050138345532))) (node (node (node (lf 188423) (lf 3440941) (lf 188423) (lf 188423)) (node (lf 1026915284316102818) (lf 14227767368) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 59930430972003)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 1053944579064422562) (lf 7315497029) (lf 139104127639781)) (node (node (lf 101715094446217) (lf 13087473688) (lf 101715094446217) (lf 101715094446217)) (lf 3691421747) (lf 103367511432038939215151174) (lf 16980549845)) (node (node (lf 12819095703) (lf 647220) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029098) (lf 123709890977949) (lf 140203773386943))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338427555) (lf 15436734566) (lf 127005338427555) (lf 127005338427555)) (lf 12953575585) (lf 61029942616163)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 6936768500368374268044) (lf 1695943) (lf 16040943847)) (node (node (lf 87421711769747) (lf 105563585773596) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136125460) (lf 5973401673) (lf 17114783927)) (node (node (lf 87046200935750735069642768) (lf 116560447045686) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 12885491776) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 53332690018337)) (node (node (lf 1302673) (lf 3195219) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 126459138850916) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311429) (lf 7047028777)) (node (node (lf 87421443301523) (lf 12886007872) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 14698602707) (lf 1071986469257216176)) (node (node (lf 121506840682651) (lf 13892911144) (lf 121506840682651) (lf 121506840682651)) (lf 100617327796375) (lf 6376104027) (lf 16980599003))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 15033172035) (lf 29140078338053) (lf 29140078338053)) (lf 106115691405495) (lf 7181475939)) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96218878664867) (lf 1679555) (lf 16846250155)) (node (node (lf 10330573015638421454868) (lf 15436144742) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11879702697) (lf 121510330785941) (lf 2056439)) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (lf 34638576050203) (lf 68725718605909) (lf 16980484317))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 15435874376) (lf 1368103) (lf 1368103)) (lf 9371810785588483047582) (lf 57731139018789)) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (lf 59926672416805) (lf 14832738501) (lf 15906676941)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 119311441649815) (lf 1040503)) (node (node (lf 1318945) (lf 15033172020) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 123709890928845) (lf 17114833089))) (node (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486285992611741450374) (lf 17047347326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 131407277777095)) (node (node (lf 46732801122309) (lf 3383707) (lf 46732801122309) (lf 46732801122309)) (lf 8707709974640019669132) (lf 53331750395977) (lf 16040911023)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 53332287332377) (lf 7986815065)) (node (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 69825498701915) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 117660629778496) (lf 15235063971) (lf 15235063971)) (lf 69823350956091) (lf 12986944728738600452128)) (node (node (lf 1433735) (lf 3473749) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 15638241449)) (node (node (lf 118208171548823) (lf 589831) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 51133264076883) (lf 974899)) (node (node (lf 121506840682645) (lf 125355600674856) (lf 121506840682645) (lf 121506840682645)) (lf 9076653869361651925158) (lf 14967087323) (lf 17114816699))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552483) (lf 15435874371) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 15504023779)) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1925327) (lf 68726792478765)) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766673) (lf 9003002018649834406084) (lf 2056419)) (node (node (lf 6375596055) (lf 138550008840236) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 68725987057741) (lf 14093884496544902529118))) (node (node (node (lf 13745036271621) (lf 3473717) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 14228774996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 130307497435301)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 97318390292621) (lf 14832738445) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550856883) (lf 9076770979996205891734) (lf 8523800679)) (node (node (lf 53330676293663) (lf 17046683700) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 123709890863261) (lf 2072801))) (node (node (node (lf 112710479093893) (lf 3506497) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241189) (lf 126458065109076) (lf 57727112241189) (lf 57727112241189)) (lf 811075) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 10200743943) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 123709085556881) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 126454307012636) (lf 981871590655615122) (lf 981871590655615122)) (lf 65424633159703) (lf 6510288969) (lf 7919698008)) (node (node (lf 123705863938201) (lf 13087752250) (lf 123705863938201) (lf 123705863938201)) (lf 68723570745373) (lf 123710025195735) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 123157785346106) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021021) (lf 140202699579551)) (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920940892388331929636) (lf 126458199326806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1613893) (lf 1908841)) (node (node (lf 702645114753925252) (lf 11543830572) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449468967) (lf 5839167571) (lf 1958121)) (node (node (lf 51129237069837) (lf 100066832859176) (lf 51129237069837) (lf 51129237069837)) (lf 11437512784544503480342) (lf 123709622509781) (lf 8389615723))) (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902627) (lf 139650862661696) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 15101321433)) (node (node (lf 3288473613) (lf 3277149) (lf 3288473613) (lf 3288473613)) (lf 8560118009301034107016) (lf 48933166948361) (lf 7449960547)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416605713) (lf 48933972254741) (lf 679987)) (node (node (lf 8117414157133615939724) (lf 100067101294636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719529) (lf 16846151899) (lf 1711436586065690716))) (node (node (node (lf 7231862348606289805445) (lf 3522857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 17047249022) (lf 125905424130181) (lf 125905424130181)) (lf 105015911309471) (lf 15772442787)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 1679437) (lf 15906726117)) (node (node (lf 119307280507017) (lf 102264782405656) (lf 119307280507017) (lf 119307280507017)) (lf 11879653521) (lf 9003002018649834291348) (lf 1728691)) (node (node (lf 10671579287) (lf 548916) (lf 10671579287) (lf 10671579287)) (lf 138001528610971) (lf 105180088500219139439820828) (lf 17114816735))) (node (node (node (lf 84122371432581) (lf 3424567) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 15301640271) (lf 100617059377319) (lf 100617059377319)) (lf 1441187618913386528) (lf 9003074083391570215076)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 103915728511141) (lf 778319) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 10469408796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 837769598262853778) (lf 5973401685) (lf 7986667575)) (node (node (lf 35736342700049) (lf 12214403126) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860077) (lf 139103053652125) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 139650460008506) (lf 1335331) (lf 1335331)) (lf 864795044787617948) (lf 9371954918370892693662)) (node (node (lf 385055) (lf 3342667) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 7047274537)) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819243183) (lf 14430150867) (lf 1941681)) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 135802505339063) (lf 123159866687700) (lf 8523833403))) (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 14227767363) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672799) (lf 8302034753247350751392)) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (lf 58827831894059) (lf 876635) (lf 16846282987)) (node (node (lf 48929945346069) (lf 15301640199) (lf 48929945346069) (lf 48929945346069)) (lf 106114751783085) (lf 12544200348022960848916) (lf 2007267)) (node (node (lf 2214846491) (lf 11543314476) (lf 2214846491) (lf 2214846491)) (lf 105565532897448) (lf 9224371956933029675162) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 14362001480) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551833775) (lf 57731139264549)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 7315628109) (lf 130307900350637)) (node (node (lf 119307280490633) (lf 10201137176) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 103367511432038939215151126) (lf 16443547861)) (node (node (lf 14966579351) (lf 1695796) (lf 14966579351) (lf 14966579351)) (lf 9224227824150620029082) (lf 139103053766869) (lf 9408965512754617893054))) (node (node (node (lf 684626317392527492) (lf 3440955) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 16912449615) (lf 127005875298467) (lf 127005875298467)) (lf 12953559217) (lf 61029942616103)) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488486564) (lf 1827023) (lf 17114718443)) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (lf 1387137825643986964) (lf 5973401625) (lf 16577781975)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 9298154428528259072156) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 12885549120) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 53332555800609)) (node (node (lf 1433745) (lf 3227987) (lf 1433745) (lf 1433745)) (node (lf 101716168335497) (lf 138553766936676) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182341) (lf 15638257893)) (node (node (lf 100615582834835) (lf 1597447) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 14430134419) (lf 1007735)) (node (node (lf 86322065875085) (lf 116559507521576) (lf 86322065875085) (lf 86322065875085)) (lf 105015642742935) (lf 6241869851) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 15033983072) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 7181492323)) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (lf 102816082665643) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 10330573011789929414664) (lf 16912539772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751766697) (lf 117112149942421) (lf 2023651)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 68725718605853) (lf 16980484285))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 16912449608) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 15906480325) (lf 15906676909)) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 9076798002144061571270) (lf 974951)) (node (node (lf 35736342749213) (lf 15301640244) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 139103322218709) (lf 2089185))) (node (node (node (lf 95118293082253) (lf 3375425) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 117661971955796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 565315) (lf 131407277777063)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488437388) (lf 12396644407632502292552) (lf 17114718383)) (node (node (lf 102815008776339) (lf 117658213859356) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680295) (lf 5973385289) (lf 7919698008)) (node (node (lf 123705863954585) (lf 138550679928886) (lf 123705863954585) (lf 123705863954585)) (lf 33538661785629) (lf 69825498701911) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 35738356211759) (lf 12986944728738332016672)) (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 139654889193596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 963883583311200390) (lf 1925227)) (node (node (lf 118209782161559) (lf 1105992) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 48933972369429) (lf 1007715)) (node (node (lf 121508719763613) (lf 126455112319016) (lf 121508719763613) (lf 121508719763613)) (lf 9076653869361651925142) (lf 14832853203) (lf 16846250171))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 15436636262) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 15772459235)) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 1794243) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 92369177608216) (lf 101715094462613) (lf 101715094462613)) (lf 12953460909) (lf 8117540287063797563540) (lf 2056403)) (node (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 68725987057693) (lf 14093884496544902529086))) (node (node (node (lf 22541129293829) (lf 3506485) (lf 22541129293829) (lf 22541129293829)) (node (lf 88859811120685952352403462) (lf 14362001487) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238779502624) (lf 9003074085041039229124)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 103915460059301) (lf 15906480269) (lf 139104127590573)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 12282388643) (lf 9076798002144061472918) (lf 8523800663)) (node (node (lf 35736342732825) (lf 102266795671606) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 139103322218653) (lf 2072769))) (node (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128487) (lf 138552693194836) (lf 57727649128487) (lf 57727649128487)) (lf 1614019) (lf 8781695141208057757862)) (node (node (lf 86321931657349) (lf 10201653272) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 14027432081) (lf 140203773452463)) (node (node (lf 981886983952629915) (lf 138548935098396) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579116744491030) (lf 53332287234073) (lf 7919698008)) (node (node (lf 106113677893777) (lf 12482838586) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187757) (lf 140202833862875) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 125356808634426) (lf 123708011454617) (lf 123708011454617)) (lf 106115557073053) (lf 9371954918371161194702)) (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55530505183301) (lf 7047274597)) (node (node (lf 954846693886673028) (lf 425991) (lf 954846693886673028) (lf 954846693886673028)) (lf 7449600047) (lf 6107603027) (lf 1958097)) (node (node (lf 85835946946058649289785356) (lf 102265856147496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101717107957927) (lf 119311441764505) (lf 8389615707))) (node (node (node (lf 4630585349) (lf 3326235) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 589891) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705591) (lf 15101305049)) (node (node (lf 2214731785) (lf 3211615) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 57729259970569) (lf 7449960491)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416572945) (lf 12544200349672429731908) (lf 13651140118577370775602)) (node (node (lf 8117414155484147122316) (lf 102266124582956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719513) (lf 14967070875) (lf 1711436586065690684))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 647240) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866551) (lf 8634112179769926238370)) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 5436448837) (lf 16980484331)) (node (node (lf 88520954912905) (lf 105563317338136) (lf 88520954912905) (lf 88520954912905)) (lf 7084346957107568115856) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 12819095707) (lf 1597492) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 17114718399))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 15302516836) (lf 127005338443943) (lf 127005338443943)) (lf 12953575613) (lf 9003074085041038983332)) (node (node (lf 29138736029701) (lf 3416479) (lf 29138736029701) (lf 29138736029701)) (lf 97318390243469) (lf 909391) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 100066027552796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 53332287348809) (lf 17114783975)) (node (node (lf 53330676293657) (lf 12214460470) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 12885450816) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 1843297)) (node (node (lf 9961593105864873607174) (lf 3178833) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 138553498501216) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 7047258185)) (node (node (lf 84023517438318590189256710) (lf 12483354682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 14698586323) (lf 1908945)) (node (node (lf 88521223397525) (lf 11274879016) (lf 88521223397525) (lf 88521223397525)) (lf 105015642841255) (lf 123159866687640) (lf 17114833147))) (node (node (node (lf 4630814725) (lf 3277089) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902597) (lf 14228676692) (lf 29139809902597) (lf 29139809902597)) (lf 96111964126363120197550110) (lf 1859683)) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 48930482233367) (lf 15301927012) (lf 48930482233367) (lf 48930482233367)) (lf 11879702701) (lf 12544200349672429617172) (lf 2007251)) (node (node (lf 2214846487) (lf 13892943916) (lf 2214846487) (lf 2214846487)) (lf 105565532782744) (lf 1810525) (lf 16980599021))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 15033172040) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551833759) (lf 59930430971973)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 26941055131661) (lf 14832771277) (lf 139104127639725)) (node (node (lf 119309428072601) (lf 10201194520) (lf 119309428072601) (lf 119309428072601)) (lf 3557187619) (lf 122610110881991) (lf 138554908639444)) (node (node (lf 14966841503) (lf 14227767348) (lf 14966841503) (lf 14966841503)) (lf 9224227824150619963546) (lf 121510733455517) (lf 2089213))) (node (node (node (lf 756683911430455428) (lf 3522875) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 16913129596) (lf 127005875364007) (lf 127005875364007)) (lf 12953526449) (lf 61029808365607)) (node (node (lf 46731190509573) (lf 3539325) (lf 46731190509573) (lf 46731190509573)) (lf 8707655931444491223180) (lf 1958095) (lf 16040943791)) (node (node (lf 102814874558611) (lf 10469572636) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 53332287332425) (lf 16577781943)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 35738221912093) (lf 9298167940976408625308) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 13893107776) (lf 11476967587) (lf 11476967587)) (lf 35738356244527) (lf 12986944728738600517712)) (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 139653278580836) (lf 128104447402121) (lf 128104447402121)) (lf 954875284410613892) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 1105987) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 14698569875) (lf 974947)) (node (node (lf 121506572230805) (lf 117659019165736) (lf 121506572230805) (lf 121506572230805)) (lf 135802505322663) (lf 6376087579) (lf 17114816747))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 15301640259) (lf 55528894275589) (lf 55528894275589)) (lf 106115691405471) (lf 6913024035)) (node (node (lf 10805715085) (lf 3539297) (lf 10805715085) (lf 10805715085)) (lf 102815948431523) (lf 1925325) (lf 1941613)) (node (node (lf 10330573015638421454856) (lf 17046683655) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97318390276241) (lf 121510599237829) (lf 2023635)) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 9335178535360133824700))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 17046683720) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 13134550210374361710628)) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (lf 90673421238059478307602444) (lf 13758931085) (lf 16980484269)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 8191327264458147414166) (lf 974935)) (node (node (lf 53328528793629) (lf 15435874356) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 123709890928797) (lf 2089153))) (node (node (node (lf 112710479126669) (lf 3408193) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 581699) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 12396576851988690042896) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 123155772080156) (lf 120407194820755) (lf 120407194820755)) (lf 30239992635415) (lf 48933972287513) (lf 966760)) (node (node (lf 88521223381137) (lf 139650191573046) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 125357211287616) (lf 12013854883) (lf 12013854883)) (lf 35738356211743) (lf 12986944727638820388896)) (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 1035941177349128326) (lf 7449976939)) (node (node (lf 100615985488019) (lf 1105999) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622125) (lf 51132995624981) (lf 1007699)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076626847213796245654) (lf 16846135515) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 16912449603) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 15369789603)) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (lf 129204361715875) (lf 1925315) (lf 68726792429613)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (lf 11879686289) (lf 9003002018649834406036) (lf 2056371)) (node (node (lf 10805829787) (lf 12214255668) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 68725718556749) (lf 14093884496544902398014))) (node (node (node (lf 40133315338245) (lf 3522869) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218610196643) (lf 14362992726) (lf 96218610196643) (lf 96218610196643)) (lf 1441187619047702576) (lf 9003074085041039229092)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 95119232770189) (lf 8707854109071898083468) (lf 130307497500845)) (node (node (lf 32437673631771) (lf 139648178307096) (lf 32437673631771) (lf 32437673631771)) (lf 12282388627) (lf 9076798001593970114710) (lf 8523800631)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504365) (lf 139103053717709) (lf 16980385985))) (node (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (lf 1630403) (lf 9076843046387410583718)) (node (node (lf 117108525703317) (lf 10470088732) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 15101206673) (lf 9372022478413690945710)) (node (node (lf 981886983952621714) (lf 139648446742556) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578662) (lf 6510288921) (lf 852056)) (node (node (lf 123705863938193) (lf 13893058618) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187741) (lf 140202833862871) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2474453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd61b1836100392dce18980a0800b0174002837696e318ec32e4b6f96a60dc25b6c6d10cbd2dae15386b496d31dac227839c800b001459e83eb0152029c012802316cf0dc45afcb5f10ad2d96590810c88bb105422e4b5f8fea21dc2324b558f061afc3d34b498eb22ad2468c7890f51226e33b87cc800b017c02d8005129918ce46888ea800b017c0028a1283a309841ae839e8157097c14d4005800a057408580ab014e017c05180250046009c02c801f07560cd45148a49123a27240e88a4b0c661a1441c89e50eca02840f9815101f2007411d8261053520e63ac87768c6724745248a29066a0eac15282a3048608ec528801d16be03e431941d1923a29241d5889b0d0a2d244f287651072028452781f30876056431281d096931d645648a4f040e2d5244dc91d14920cd41d582a50546090c5288b5f014207cc41c8159149e15842c48a4d0a0a14ac44d889d0ff21fec45f885d1692294c13489e516c70d2c1b64b5f8766099c4f28b5f14a52d86343877496bf0d2c318868716bb0db4566865696b71d645acc34b06fd137617582ed09ba01fa5abc57116a31d543bd4437886e02825a7c8bf11a2226a3b2c2650eca10e45a6c739074122ee130835d0731212e186882b838602823b2c43907310ece198826505450b5e3fc885a85ab1ff4415400580be26b400289c885630cc4050408b91ce22ea003c7570ef1001600280a9014e016c0458087004a008c0108007000600041fa837110aa21643ff87f710c220a4425818d05ae0b542ca84cd0d4612bc15888890fd21fbc40a8825021a043c0b487650765093e15282a3042a093a1d9c35307660dfa002c00506f12d06287853e90732d342dc857110710de602e837780be263a044c74d0e8218fc5a08540800b022400242598ed21562044c023004a029c05480870112016c02e825906f20ddc5a78b3c908f1d3432f400580b6017c002894c86f715a43bc400580b20084011802500b6017c02e8253010e022412c837b01520ddc0028847142626b41d58335168a0a8a590c815112f2384410484793920fd41b382d510b2237442548398c3e2c8444b4633814207cc0a840058112017441c8b51010e016c12c837701120174319805f004a008c0138005000227241b6885b0ff222fc4234b4b86720d0c4d448478cae196435182af108e1fa441a868704b518ce00280010c6218cc12d82af169620d25aacad902b12d4602e805f131e016c02f8b5112992d3e1f58b4f06ce2d4e558887696a32cf441c80870112016c02e825906ee0de412980a9014e017c012802300b20db442b87f510ee2d3c5098a51135a0eac19a824305352d3e1f5845c969b16e42b8852e969723844234b358e82198a41cc05f10720fd44e442b18112001442382b1166920e6043808900b6017412c837906ee02a4053805f004a008c41c845d10ee1fd442b8367139128be517801c966f15943bc4839810e022402d805d04b20ddc00080a9014e017c04580250046009c0108059000e001459e83671072216c44287f90fd222fc41a825b166e2d2631886870cad2cde1298b3712992d1e4928a5b01412cde4c78a1316722cda5a2c6850eed2d0e2b08778968303e400e4b3b8a0a2cea59fc51101b12cf602f89c89677159429548bd91ba22f24fdc9fb121e007259cc98f0d36294259bc3ab06860a8a158c4ad02c60ac259ac8851042022c0438007000605a415584ae90730fd41b388590fee20a4425818d05ae13342ca86a3095d096600280030002043412c8819119620e2409c8df10252cce0e4817a9663109c3df4b2f811e12bc40288e111092cb656983809657175c29f4b2995c21192459c8b51165239630c88e51643239c4584b178a1a156a478cb1711e121f643e8b210f7d219e3fe8866964f23cc4784b258c761a5c33d4b23838a03540924b218ffa23e258fc35f00391ebe39d87910f261eba58ec50d0ab12c6e2f187b6963323dc432c8dd10c91ebe3d784c3091e197258bc8f310e92c562ed85cb09852c4e2b68a4c96231ff442f4b0f8a1a1552586c85711ce206a585c6b70f4d2c2639387a911a623cc4714653961223a43fb885911320da4329852696131ea43d687210ca2193c1b48527160f2bac42e4b0581f2144429f4b038b821ea2580c20501412bfe3468a529003234c3934063811e018c40188df1001203603a82f48fe7023c3f9880c95fb08ac1b44afb87ee2be611a836895ef01ac4a64275843a09d257ac1bf01412bce1a183ab05392bc636a865e95df08c41b44aed957223a2575c7fb11392ba61a6836a95cf0bd4178821705952b8e0f38ae295cb2b842304ae388c21ea4570c87715bf239c4724add8eaa1dda56dc75515692b662b0877a95af1d5455f4ad58a2e1d1a460c8f311812b4e43a8ad191e62182567c009011e1f9c47088048fd700243f687ea959b216c565c8d1117d2b262b8877a958f0d2c1b54ac58ffa21f2561c5cd0bbe130a560c8e7112d1df6550877c957f15943bd4abd801212bc3f588db110d2aee550877895731fdc42c4ab78f121e9a55ac6870eed2ace1f689c89563239c42b4aaf811e0ca440188df10992ab6342877a955710041e182f0955307fc0f880a0954f1a1c3488a5304d2263a552c69904d20a8a551c217058e12fe25f801c95432a7c540856b149d2a7e2b4857b1499) (q (ReplayFast.packedGroup 6 0x15d438c875913ee1f74512810d0ff71a143bf410d8aea1e3c5f58a89148a29cc0868795141a24e439f873b0e661cac5fa868f0d262a5c4d086db0cbe1974134823d048a088c242801d15ea048442e839f0ff60ea444e895f17ef03ac2954bf58aea1dfa5f9c7550aea2fc6345877a97df1fdc52b4bed827e0a6a5f5c757166d2fa6130839a97cf123c33248a587b2117a444c8a50fdf12bc3f7888897cb01f417a4be3862208741654be1838a05fa40ec8b51039100e20182bb05e52f7e31d869717512f765db82450542197c33184d5006e125a580c1f516012f6e2bd877e97b304741cf4bd78b021dfa5eac76304ae0dfa5e9c57b0ef52f463ac8774979f1a5c14e4bcd809601341c14bcb8ede1dc453d8565150914d629a8496979319545e3c71d0f4d0a1634482570509227e569845e84a323cc44f424b8496003c1284bc587ee0da25e1c4d90d56130a5e0c08f08622efe40488cb10e1204605f80a081eb002407a87e511be20425dec247047e00725ccc73d17312eee247853a973314ec3c88793091e130a58fc96d11fe2c7c3428b9912ee25bc349868f0d1625844bc897b0c761f544bf8bb30ac215d42b5858112e625d449d874d0eda2edc5dc801d047a098c32f87010cf52ee628680f9022e14fc3108558976f1d3412284950cc52ed63aa877897671d4c3bc4bb18dd6190433c4baf8bf6144c2aa4bad823202825d5c42108bd2ea611e865e974f2b444714ba5866602825d1c6c50c7a19725d0c2690cfd2e665cc896e973b04042a04b99963e1a14349868f0d1615ec4b0897912f61de431d87510ea61d644bf896716cf1bc4134867a963f2d9c58f897696cf1ddc59d897f0ea21d5c3ac897512ce17fc3bf856116ce24ec08e85590a1a25cc2ba896e96cf16044b74b3b8ea61dda58fc77f0af625ba57ac34d07ae0da2566c7830f4d269e1a683e306de2bb43d3486191ba23a242bc1c90b4e182a2a6c5050a991f0e0f680a08f831f0c38a87c090531e341da47ff8e361c843df47f78efe1de43478753152d1fd632b845d959a0da21bcc6930efd0dde0fc81fb14390d9e474819591ba226202ec75f084e0e02000c05d00020dda0c8c7210f51061e01180a100b705b422283cc80470ad40114007856a2e62000c05b0002001a055c63f0cbd017e44284ae8047110c1e5402185c60692001c76b07390006000810b0152029c02f80a3004a008c013802100b2007c5148a49123a27240c88a13075602ac4b7800303f205440ac80f7003a06544fe818707be26b419a823b17060a6c3428261107227920cac1f907562e720c3c56107560d341b7885510ba1ffc3fd8869113a2cec297852b149a1c7c2c483b7149e104c2db88bb14aa27943e9842714ad02ae50983ab123a292451489a713fa2dd421b80ab0ac2061c1ea83f907ea29544d68795066a0f2c1e68471056a2bd20c3c91d1492269c4fe8437075628a40c388290fee216444c8b6306de27943928765117614ac050801d149607cc07c81508157269c4fe8a13075624745248a2902b207cc050876513ca0d2c1b383d507f20fd405589ac83230de44b78195075227943ac8b4316c6215c3fa887708ba27f442a87ff10c20d2c3ac891d149228a45b383d507da0fa452a89ad0f2a2c7c0c8815288bb0f5c22e4195974227f45b38a29123a2dd452483d507da0fa452a89ad0f2a06440a880f7003a0adc11d819507a106465ba81ed1046028419582b503212e861eb8b66973f112422580a0973b0ffc21b8b9b868611c25b9cb6514392c7e2008b7501ee007411d82b7032a0f241e884130e760dfc12982208b330d7458f419182de06442cc419582da06545b980a0973305b40504b9784760a6a5cacb65139d2e4e342883897230adc1e845998b3200725c7c0ff171b178c3a5850d0a7d2e2e0b984c297131e543cd8a9c970f1c6c3bc4b858e321de25b9c32b05d52d962b88778934f0d341f08366886f10d421b40ab82ae2dd44d380ab0f2a288c0f980a1056a10d41e44b3d8bea1efa4d3cb7502b2055c41180ab837e033c050801d065608ec0554823879a0f440e18b7290430cac050437987d6061c1bc83708fdb111c1ce459984760baa231c26508860e621b3c18706ce0de655c8828800300041bc41658e8214fa086c7910f26130a000c00100b6001e02f894c800b1d641bd400180be001c4e480050216017c02c800110ba1fec44e85990007284c4b78a4b075607e407f81508003001402d8087004a008c001800116c60db4086834d102e05943f68822800f001c1d48b3d00be118c2b089e50fd31d643bc446396ca21743fd889d0b32215c3fa8877000a057408580a9014e017c0518025004601645258a49123a25bc07f815303da02845b3846307aa0fa41f683d7082626b452a89fd0f2a0ad41e74599800a016c0438023004e000c0008b3b021e20543f4882102ce16642ca852c800f017c4e48b850ac2269c5258587000e29325c2c00500be25bc085805902ae03fc52589a7800a02a4053805b010e0094011800300022d9c1eb816510421fa440a810d021e1d6459b444187d20f5c4d3443f887e11040504b83854608541524b8188660e725bfc26501412df6583852a96f70fb44ae4b65800a016c04380250046000c000837106da0f5c1a58b6502c92de61f483ed13752dde19c82430549) (ReplayFast.packedGroup 6 0x8044d2c9ad0aea2692469c68f0ef51c7e5d989bc8c9b087c3a3452f87f20f8c4b4451d8aea0d2c3ac897f07f203c438f836b152e217436a88b5113a1dec5f9852f0d0a1a4c54d84850b322682100ccc30b5e146428e8c7311a6279448689e9128615d40758c5907aa0fe41f1896713ba080432648d38a3a234a58ac0eb07c63162469c759192632e44a6451d998631cc28e89e50aea2ecc3ec89f68cc303c462c464d93d2278c58a890d193514763d1851918e6323c66185af0eb20d2c3f485610aea29245148b9913fa1e241f18c21196e238c47785db0b96101c58a88f310fe234c42f877710860da434280db0a3a088c393862f0c9a29443668661092e01e401b819f17c2054a5ccc57506961e8c28c8c8f0b5e2e644b78c610f061f6452b4b9987fa15d4514891d14923314196833b086e2e62662c575149228a458a891d19371b2458a82bb0f3a0bc42008c9a833707f40cd8caa998732fc60487d718e532fe66087788a9732fc04744a18c2e12842a54cc18aea15c45274cbf9006237c4164cbd833e0bd40b78bbc99771b54121866684030cec19684070402028421b816d079e0aec16d8b15033e00640088106997315e43bc4c6187f203c46304cb7984223bc43f885f163e03c4421455d976629ca2abc5570e6e157265ac7830f51016602c8152973302840b683cf056e0b6c5cc819e977f2efc047480991962022659ccaf0ef126963f489a499631adc17a4cab8bd2101c6538cab032607bc05082b5079f0f3c39f83c898131d4c6044caf8ae215e44ab4cab98da17a46558caf09b2179a657cca718da17a465585e709b6067c656c00705e132ae2d08ca9033e01e45ba4ca98b3e16841e64ca7896212e42f34ca58eae1d644f64ca380ea067a2f6c0c109b601d42f6471f87f203c41a5875906d6216442e88dd116a23a444e877b0a5214bc38f864f0f5532862b887e8993f0a1416b836c993b1e742614c9b80f206645ba83d0970b045c2ac4599848618ec330433386662e142cc8c99944a32566468a128b3332542cc4c97806e198a64acbb3191315d42b887e1149d16664af8a570aea324c4fb8379074e26842ba8343191216645528c948b330d0c6448939148a29cc03580690b32320c5bf876f192b2fc454d4b7f873a0e6c08c8b7e991324e452287510eae2ff45448269154a04740348c88992715d43f44c9184ca0e6a430c78310c1323e0fc82070bd1042601f8108991b1d4c645c5750ef132262cc839e990f104c37287bc8b3b16742cd855497fb1d4c5fe4c858ea62cda641c43b08720282640c69318ff15d43bd4c7d846a08ac4cd4c7b86962bf257fcaff0d261a2c4ce4c79927a1a4c4a64aff95fe263a63bc9030d262472199c7d506650ac61a082b098eb113422780a098e7277c3ac8c67989a1de2632c06b018131362ba8a128f871a3c5094333970a16bc28c87a30bd2319c2b88c6b18da31cc3eb894713120ccc3f489de8667244c50b8571189a0d1419987c318e931363b583a90d36244c50b8c65089a113c62680a101fa03dc0358b83003931961d48913142e31945da8a2098eb1dac1d4834506660284227811907420e74149859901fa0542639c5af18ce15c43eb83f7143e08d45c34c718ae21dfa637c7a90e3e149a333c6670e5a1982636c4b3097a179a634c2670dfa19ea5c3cb8718d20da2635c3f7170e2bf4634c85911ba23a43bc87150f51319e3eb8a1c8bdf18ec33c45e98bde12d42f44c658d2e09a431d83a10cfe047424e4c638e361c6461e4c6190c20daa62fc63b1885317648780a0970b0fdc2bc80eb170a316e5c3836a970b16bc2bc80eb10ba22d444e8b850a5131665c3877906d61c54430c85910c21ea262bc10b0be21562163c6af058d31563a482450cbd314e11d82b705d5314615b8220989f1ca439682670de619ea626c44f089a02841a281f700d60544625c39505452e86394872d174131263c187be988f01d40fb81a88fcb237c3f280089103236c4404c458eae0dea621c7670de219e23b2c3a50ec931062ad855d0a26182a61fc0b90066051c0364c3d86d630ee58385289873136c03f458f8a8614f4286858e986f1e2461ac5bd0f5130ce4bf83eb144930c61f68a24911b22342574c2f95a61182616c57301d62c32615c2530745022e3188689050a022c32a4b0d82722c341b54c29869a0f5c1b54c2786960e0a612c3e106d5308e1ce8295074520ae1cf839d062e20aa610c3e311a130661ee8ab68a8b104c1d1453d8a7a1cbc2a24b9981fa03dc00e46338c66195231bc6350c6e2af2574c5b70a512b0e38f8528917f0d2c5e2484387c62ba240fc5b715210b5e16b884286cf0d9c29447af86760cb405046338c6622fa086c78f14e61e44522810d14fe2b0c39587af17321a1460c47fd8ffa207a60fc58114ad307643b8460900b20140474c1b8d1e295a60cc5610efd305e52b8c158af61fda3fcc7f91085304e08b80d898231b845f24c0f84d20e6a5a7c6950cbd195e3bd87170e32195c5a7852a981b04841cf4c0b87b6301a604c75913ed221e44384ae980f0774230408b81162102602c11d0ab5300e2b981e702652f8606a8be0980315bc244852e97ff04741ce4bfd8eaa2a6a086c78f14ae04345f98a9a97f704741d4839c821b1e3c52b857513b604343bc4bf98d2e197a086c78f14ae))) (q (q (ReplayFast.packedGroup 6 0x30245b242918522104c2038095012601d46238455034a036c0ae83190fb20dde4f78a0506961e241f18843076e0d9e42a832f91e621a218cc5b70ae231641f187e913b90a46203843700ea311c2f481a501b603dc1118aab05220b8c3f082e593de28d44cc8839177a1a4454542e38b6e15c461d42918e1631920a0c2e318e60b940a0896b19a6251c07883f90b820d9c50b891305ce316465b85710aca27e450e8a1b06b62c0408e830b0745050617282e318e6244c50b8141052227e43298a1d065e2aa2148c2e7017e0d6c20081870e221ccc0e0882b07460a441d742e7817e212a0a0c2e305ca02fc6398913142e0ddc0f689f901420d6c200818708860c2c399839b02820e8a172cb8b16ea27e41f18789069a0c641718c73122628440cd8653143a32544a3857901d61dfc1b587790d0a216442e871911ba22d4474889d0f4e14ac35b84850c9e287c33382e705ca2ef40d280cf03512dd65088319142e066c200891305c632740d28b7382da32b2388c40106b602840c3832b06161ccc1d7839a89b718fc110431989b6287418c82e318e6244c50b8b73061a066c51284511766073c2b087110c592dce2278cac89b70c6432989f886330b8c6398913142e111465642e396e60c644a3857918e6244c50b8cd312d6323c17189f90ca61de43bf8a1d0ea21d4c3ab87550d0a2aa45128a1b144217fc13786fd0f9a1cec33d42e38632251c669896b16e615e46398913142e0d6c20082e30b6e28740ff8cd085c731cc18c894719a625ac6478c6d08020d6c5b985791226285c50884db04462dd417182eb056e2ecc512879b079a05cc0b7818f0986007426a80450172061a647c319128e334c4b58b730af231cc4898a17191e27e43298779143a1d4c0ff8c751449323e18c89470af231cc2238caa96e70c644a380eb0af231cc4898a171422066c28c8cd312d62dcc16f89f90f120f8c421877f0ef2216442e86850ea21c643ab875511ba22d450d8a2111d222743d38bf70d6e12143278a1f0cce166431d865d177a0ebc39883c982420e7216fc35b080231b40038c8f00fa0b7c26181730791001e5ba82e3000d334e075857907f2170462c4b738632251c2bc8c731226285c0cd851919a627e43298779143a1d4c5b98a2499a7110c22284010142330e03a85e9191f06a40d2803f02de041a5b9cb7318e90dde329837712d6170465b4319863227e43298a1d18e6323c64acc670ea21d4c3ab8755144a286c510811d0b1217fc12c85570e8a1cf444dc89b0745323e18c89f90ca628746398913142e323c5b9c09501261f5422846538b6e194a18ccb7318e60d6c4898a1719a625ac1fc85c101e20d9c62c85710aca287450d8b01023a110c1d18319192a28943cd8cc299a70d6c4898a1708020ddc0fb857119a3061c3cd8cab976628925b9cc731226285c508819b16e62e2e4b583f90b8232aa5b9c4010042110c22280a100ea2dcc0d286d90d922e2a667c6930ef50b8e200807d05c5001e200800703520694175817302de1aac08384c3006613440604b7588020bb45f282f5056e0aec03c801d09862dd40b7879f079933362bc87e8900323cc4004c9d880201f416d8079193932b619f832f014100860108cac997b0adc1e54cad880232f45b98cad00fa01e416f8c9c995b100465681a496e7100403a8c4705e203dc07e8b7285c701e41718c9d96ea0f3c1e581731939001e20081a5000e0baa010c4010db21b24261817300420f3a65ec40105ea01d465e4ccb8f3a0f2a65ec40105ea0bb45f28079056a0adc15d8b7501420074261816d01ee044c28b80d8910b0ae41104851895e1ba444288e1118920be2ac87410cf517a620081a507860baa199c851119620ba0cdc333033617a44d4471f8af22eca2f4c7e1136a15c43eb871e8337066c2f48cbc99931dc4091839c89b715e426d4cc780a6015449c876b074533163428ad88bd31e8c28c87e10bd1330e2ff87cc997b16bc0cd896b07f232ae0788c4d18b10d9e3b58771144a286c3c185050aca08061b387a88337066c3f08200994f04742ab4c9993fe02841ad805300aa0e6262ec561176527fe4ff8c5c991f31d464c4c6d86b62f0e20085ec91330d6c2f6c79d05760f2a100c19b192a1f54512419b9132080419e819a8403015402b892b0ae21de45d987510eaa24e43bf89330d0a1bc4340419b84022264660819b080e17b45d987a30a3216bc6368c8f178531b623883a717871f5c58aca0d162a257a5c3c0eb18b117b620387a30a32329c63685af087a320c0fe877900ea1d4c50683e318b22e1c06d8223033e0bd417585a11785066e20385af0a321e8c1ad84331952179c26c819b00a6015449583990ae20cf41d38be511fa088c26dc0eb1875066e19e87a30a32101c219835b1952179c26c85af17ca088c0cd8471074a0e9c65784db01b630ea26dc19b080e179c26d84d905e22f9410b84cf18da32ac65e85ed049930ee3bc871b0e3230ec1b64b998ae22eca5b9c2b7003917b62f682f491332264512875316e5226650e89130f46146410085af173227e4329cc2111d2237444c83e3069a15c43bc8b870efe1c6411186850ca6149c50f848519371b543334b99994e31b41ad84010f36111c0c383cb079a32a419f8075056e2f0c0c9816f0bce0bd400e84cf0bdb00d42f642018666) (ReplayFast.packedGroup 6 0x203251cc6f70c821ad20b2c72d02c928d61ad82b7047609841108735073e0e6c08c8443014201ac19b829a945f03e408a88d702a2118c03580a0865b10cc1fe83a7146211c419687af023228ba518c335075611c2517c35b07320e74399876f07960adc1394a2b856e332c00d45ed86c617b400c4a2994c615fc4a8495592aa298a508ca490af6298a4f1c8ab0ada220a4e3c9ef0afe250a4d5c95f0afe2a424d3c01d0afe22aa4c6c34b0d020dac558886292db1e7c2d649558ad2297a4a5c9e50b02250a497cc1f12bd24964928b13129924962b5858112a9248648f89570b02293a48fc57f0af6253248cc5570ab21db424f49178e9a245631e874692270d8c1b084bc920b03e460948ff869e0d443f548f389b213542a148e78ea62ff4136886a91c305b422283ce91bf0d6c223879b0795237603380c091b70ff4196833b11a923663a6866491af0d8c288811302ea036246ac437014205b41e748cb86c20f42464c72b0e7a1502419c7310e8a150a340c34b070119f633e87350d011f9600c888a80ff00f403f42398fca1fac41988870d7a08e245cc2f105d61b2436a801b002209320c3c401030d22d63c489a6803b24ac00e48ad926a22d2455c8fd1159227648688aa912b244c44e489392122252445c925145d220e493889290ff24cc445487391fe220a437c92f10fd21ae49c887290d3240c437485f920a21aa42bc91d10d114d602085348987248426144e3923e217a023c04710ad11fe02b847e88e7245c239427580aa09d224ec4eb0939127e275849e809f138c23b804e89872464261401b8036130a008c0110985006600c84c2803b28d400e48b594820072456c94b003922ae4f1801c913b284400e4895938e0072449ca310039222e51e801c910725b400e487f94720072439ca45003921be4c6801c90d726ac00e48699452007242fca2b0039215e48a801c897b12f400e447f88fe0072239c47300391206240801c896712cc00e447d88fa0072241c483003920f6439883c904f21cc41344af915a12ba047c8ad011d00264568008906322b44184851915a22aa422c8cb119118e646d86388a17236c285483791b620da40bc8db102d207e46d888290072384401405f91c2017a153c8e1054d1fc646f87f0901f21fc422480991ba2022403c8e7100d202e473886a816722d4059472791b21c9a404c8d70e4d201e46a87268c7322e431c450b912a142a401c8930a1512be44584ae8167203c059408f9016023a3f8c803011d159e403808e80131fc400444a18ace12823f3c3a916fd1c460088bdc830f0d6c0c346ff89ce214231bc47b0c6d1ba62c58bb88113120c04440638092018a330c76718d1166634b85988a6b11f429a44038d9e100a011c35b0045118e1ad846280bb0d4c02e46538d362dda1d9c3a50765191e3478aa684bb013412e425b809a096a285c4790a1518e623d863889ef138427b45f989ce1ba22fbc4e50bf1126e27285f6891b11d4246404f809e126a27ac4e109e904460258110821f012c087460d8d32313a18cc4470631125e23e849680df0144037406d80a201b2280c4e90a01049e02981268253014c094412580a6049213ac31104e909ce02a827284e30154138460b89da182a24cc47d0931182624186468c0f13b430445e989da1832297c4ed0c0d127623f849c8a3b13bc37f449f88fe127a163c315058d11560288c3e828313b442b402180a62c8a003c007004205021bbcac30f5105060a08575163e170465b89fc828314bc22a8b1e8043050401083770fc232ba1bbc37707f211562e0866086ef001c58f402182820ff401083a7086611c2010c00700420ddc2ba89e50f060d2c0838b1e86ef0ddc3bc442f9012023a1bbc71b0e2a1d644b381078b823182010c141000e1f5c4bf89f70b82147452b400780420504003810709de13b427589510af22ecc3bc877f14e61d443aa8685087a1f34535873b0cf10c663b5879b0f99041e0a087e1020d0b7e5df842e820f041c010814119821de43a987d7103e2c52083c00700420504203819b0a3210cc16f835b003200444a581070af206a403a81870f362ecc52240078042001c4f48ccd12a10a9e3f38008800f001c3f08140800f00840a0819b195e001c3f48caf128627bc4ee80eb0b6e0f8c63187788523019c14d40078a320a44153851913c6250c4f7800701d61c42153ccaf0fd10a462038cc3086d00860a084070336008427684e9052227a41d38471087a29cc5d985610ae218b453142918eb213a42768291168618b2148c75916ca298a010c1410fc205040108407074e11c46418075087210cc0cd81a50876311c07b817f09822b9c35b80db087a104c660870b18ca17a41f1865318b21d4c40f402182821f840a087d703360504203829108e20eac0108455063227bc5488a0506961fa43c1842706ee0a9a42cc691107111563eb8c0916ca11544cc402182821f5c010484b8be21f32010c2910336008451a8b9914891c4611182e28ca70d343c483e30f4e23bc43f885f0ef20ddc42145e9930e27f4295c57506f10a460cd829102810dde1f180db0a46068c610815d11de0edc172c87f10dd0a9e50283e313de0d2c1bb884302ba21540d188f301ee21a417283b5054e0bb222ac6d5151610fe348877685230a4421f83190fc22a446608bb28633)) (q (ReplayFast.packedGroup 6 0xa461208290809f17d42f9804e86631a5c5b6406d87660994198806d006a0a7224ec057093901b604a806d076533266418cc9014136d605d806d054136ce1ad826508860e6a6d8c64304c619ea6d7c4850cc536b628a81210abd36ae200816f034d36a66bd8d369b4f0e7c0e5839a9b4b25744a083ed128d368e038819e98df2b0456f8c6e9b2b2edc24a8d950c7a36862f085cf0021367e2a0853f09a612626cec05300aa0e7a6cdc265089a0e6a6ccc29d006a0a8a6cbc24105492fa61ae8be89b2b2edc08187410a85364e35b865c824f03540934d91848a0a92567c3f116a908460f4845b076a084417c8ace824f071409342ad910e0ab42b34d8f86ba09b41cf4d8d80de05626c5c15500660562139c00f04e536262db87a886ef217455c8aeb11d20dda6c3c35d08fd09360068017049902ee14e80bb054136162de88e49b070fe41f58a22981b1e0c61a4b4d86be3032589c63b048a08f423f867e8f572ac456f83690e421eaa4b8c97116250e665a68398902306fc4084d818f2a1e7c66d4d7d86260c5c1104ce18f321da46704517803635f2067c517019e16b26bfc019002204126bec0190022130c1b2861c9af71e1435c87a687430eac1a083311906028408c83a09af304743b88587162d35de2de83f901ca15fc62c4d758afe1de26b9c63316a934e62da8d389a5b0fe41b8836901c203b4390834f03221fac3d385b50b8634b26b8c5870a8135be3ab8776975b1dbc5d64c5b90ee2ac462d4d6d875204640ac4d6b87522a926b1c68f0efd243e4fe868f0efe27f43478bdb140a243c2b0856b0aea16045018a01128a14346b187590ea62774506811d0bfe24626b4c8370acd359e230810b0a893596134876f07520e6a6b1c9fd1ac31a3c3bb4d5f8e2e10fa6aec0e106d5356e34a863b1ab31d2432e4d5785ea0bac36482ca83df07f40f74d558dd6190433d4d538d0a19ec4fe82690d26261a0f7c1ef0141354631d86d50486166432f82f5007a1d3426b849698bf1a5462f4d4f8eaa353634687769a930d2c1b4484d883a107c3f987f1109a35242d885bb111a0ca46a5c7850d761e9a6a4c7f1109a1ea43d687850f0e2cbc36083289a8f079c2324d3386d634cc3d44d458446198a6a1c5730b6e18626a0c31704e134fe3de8b19070909e61a58ac51622219c13c845e9a7b07e407f81549a7716c469cc7870f5134de3d487a7099a16c4443427986fe09e41b44d3588be11941b6841d03d22cba094c1cd025134ce06d85af0a7d34c61b883691a5f039c47f4d2d8d72221a472c8e50f5134ae019803f054134a62d787a89a4f2b342108ae49a4b0fc422f4d2386ba1dbc13683a29a43155c2ad8c410e8a073c6644d1f8a1a14ea68ec1010a8200dc0ab4d1b8b9a14fa68cc1e30c352bbe1a58aee9a2f200442a4d1589a6199a616c23f048e12fa5b6c63b0cfd23ae08585f11231207e3a2853e90371a6c5b64809901223a21b6c41f03b6118209cc3dd11d5009e0f38c2c804b039c012813910362ac4560836d005e2fda012c025004e207a689cba5115a32f61b08cbc974b0d8c0b783cc868b0d145d24b81869610841c04b7d86b62e0240fcb7d06d9013e027881f110d34462c587450e62343e2eb80ff0a7d343629d8d0b8a7e010424c48c99192134c5204c2581ca30925d6c3a719060e6c1ce826f1759342616182209a0f0d741af847c9a0b0d541ab82a69a071da42c58d018bfe2c3a67fc72d0e821502594cb290f5923ae1f689c0845b08b435f8acb11d61e9a67ec75d0bea1eea67dcaed06d108b635f822c99f30ed41db86a302ce209c4464ae98ae62ba2571c5b715c533de3a98a5699eb1d644f24cf38be231220d6c41908c206b41db4cf185fe1bfa677c33d000d33b6190842308bd33ae3b7864304da19ea674c5751299339e11282a691870f741f189c28d87109c3de44af8d8612bc4614ce595161f5454b48898b02292a2e2c8890b89000e21e800299c711e423a852699c3144c3a341e583ca159a66fc63f0cc933760ec846099b729bc00d8011003222b266cc69314951f9652d87e499af1a443bf4cd58d221a4c5284cd38f221e4c5ba4cd18eb226fa665c8ff110d30ae2098c2a99870f6c65bc1e308c1229620d88a49957012c0248136993b1f3c3ed8a908c3b1204241874689c31384272861c992b0c8420b845e96bf0a045af4c8f8fba1f3c51246dd8dba1d243db4c73914e126a0d8c1b103661efa634c4e709ca1eea630c47908f6200261dc9931875313e372867a97730f5c5dc4c3f88361efa61dc0110036006443448f191e21182609c87708bd302e209847084bb20dc12e4bdd8f221b2c3db47e580221f925dfc41b18152c8e50b8b22977330a420d8bb8977b2d4c22f4b1380222c4a5afcc2907ae2d7a5dccb5308c12e2e21184250acd2dd64e68b74845b08b432a4b7f93d2006c008801911392dde3c68b3d8eba2cf258ec011163914a6284852896eb006c00c801111252c8e00d801900222252424c87715622bf2157c0eb06d50026353800910920aba58ec0190036217a452c32311492c5659387bc9627006c00c88728fcb006c3f24ae78cc6197c26a849695871d7c1bf4aa795161a444cc4a638ea22c746524a45880201d41754a418e561cf429f414b853e052c14e4a3d84a60e0c085829582a60a540aa480d8802) (ReplayFast.packedGroup 6 0x29163eb8a730ea61f84338ca110ce21fa4470ca6b04d227a23d5c9e904d21eac535483f869610845614821907e2084535445d88ba1952465cd4f14d5230656d8a6b107f1a6412848218eaa1ddc3d5c68b14911a265d58ae1159919c65248a1117e1195e3448adc8a53296c2ba8a48878b1d042af431b8ad61de2174c5e50ba2006a142cda71b660282045c3f11a4a2b845aa404f809e2ef46f48401002a003c29482b705d21eac04589d50d22260a045c04f177a37ec6fb404f8802005415b82e90cae013c4708284809f195c2008015056e0ba402788db0115013e32b8401002a0adc174831b078a0b9c027823b10420bcc0b68dec809f005418d840105d2216432b804f078a0b9c18e841313122614656816d033e036c4c183ed08be13165a98ac6878b0adc045431b8cae100400a82b705d20f3c0b68285995a022a027c2b708020054142804f16e50a1632b8401056e0ba4045c6d905e1013e32b8401056e0ba402786d905e5013e00a82e7063a104c13b8657098a21646298401001e14a415b82e90f56088c52287810f360f140d2819f0b5e176c06d831b009e270c50f8a2113be0d2c64f404f84ee1e8c045828513ae26fc4e789d513b61ae4027428587da378c609404f8eb618c43448257050a20fc42088c1164e2b0433887bf1802013a32bc401002a003c29482b705d2006c465816d0cae32b41784657802a003c29486c900350e16244865686fb0e1438d837c9793216c55c8acb11d22f225decdfd1bd2216462982e9056e005400785290802291445c879d063a32b400d816d0db20f3c179841305ce088c0cf81a501b62ef4701c19b14312ef61f68bbd06e137ee20082b711c2005465682b7080237a400a800f0a5237ea09ec76f04da348c09e839a9c0326543488a789bff23d43de4dfd880200540078529056e236c6f48dfb85d222e26fcc75d13a137b626c81a498af315c3df4859802a003c29488591bda33f242cc401002a003c29482b705d21eac17982f1047637e44cf8cad11c221626fcc795148937de41c89be9beb17840d44859952a21644fa4df38d222cea5b9cb73079d28ae1f689de85d300540078529080201f41748a2a9bd3098c6284c53856e00542008de9079e05b46568401002a003c2948de9145601f415b83cf02da22e4410c01518a60cdc4104def887e2a4a6f4c2e91bde100400a800f0a520adc45c801505d20b9c6f483c5148937be1748401002a314c19b82e7061a37bc6f44df18bc2137a6f5c5d70c591eae11f8d7d05e5022e6f587ab13aa26fc4c1808b13ad1eae1f6845f0f5621da6f5c99f13ea2a540458a98948b0d8415b840107960f440e382e9002a003c2948cad148a22e25f3c23f0dbe2f9a59ec783167937a615b8015001e14a420081a51196178400d4d7d8d9a37aa18dca8b1332274c4f78a1d07da37a2174c2b7002a003c294840106c201f403a801b086e2e7c32288cb0f3a071c0c384531afa0c6c17486b4948b0adc00a800f0a5210041b0823b18a6291403e801b0c8a232c6be8def838e02826f6c6e10d9e006a45cc2f10db222e26f5c6df0035065e29d81970a8137a622f8b5315dd379e38a87a68103068c0d380b7010137962138ac29bc72ac456f819106d5378628880fb1b92150a5c8c0ed11fd14a620081730f3e244c5c840df81be14a221ac435079d377e24a88329a6f352c11387eb1a6d163e3a6858e9bbb2ae44748b549bb730243bb4dd993ca375e2bd87789bab01e417a43078f7e0c1c3dd4dd397b627926e8c7d713ee1f844f78dcf976637362bd89e491971e744654dcb8d8a197a6e4c5e10b9e2dfa6d4c2b505d534c63cf8173079907f60fe807103512e1628a8b849a5f15fc5d94819885e206408847a187da34c230ec6d917c912fe1f68ab115be0dc41b48d2f1b5108be30e84bf097a1e82112c22f044a1faa6d0c6d30d8a336a6a8c3a70739152e2a581ea98a30d84321823b18a1342629f8da11b3d2e063af8b80989f094c6274cfd8db21b2466d4a3582e6069a517c2bb0d921bac35a496d82e625b2426c74d19fe19722b1c3ab00d6054223bc013145d013e23b804e8a9b0ce46a844c7802a28d2250c6451a11094627584ef0cf902be2db87830f52238c5938cfd0ac60944282875d0bea23a40ca852711da22cc2508b3d060e15340dc84e70096186430b80af098e1fc444784f688b311644264a2f875228ba027c4e5009d354634a8d509aa71dbc6a94d138802344a51ac3a9146923561ff88d494570d84515482b9b3a20aa589c697162536563a68d9480db0e940364c3787ce30da612c34d18490a4619b82909b371dac6cd4c058ee230125a7c63b169d206e3a4881a9a130d8468449058a2a2412473c8e718110b762c582dc969b1dc45a64dad8ee236b26adc6d11ab52f763a48bdc94731e5c51c4b1d935e2c7246bc0f911ad36063ce8d8080ff135c03f449f80ae127a6e3c7330e6a0c4c18d86b485c329cc00882e09b8b0ad41e54c33840e07ec61942d785ae0da26e1c7290e6a2b9a6e0c0b900dd36fe15d83d0985f30bc5ac4dbd95da1eb2687c5c90ba6006a170ca730036006443542dd8e6e1ca468742d98ae616dc1f68b8680e701cc0068043006a0b7416c82e1079a030426f819302f536ee0e785a30c1536e639a87290cbd36de134876f06612db6219835b0735)))) (q (q (q (ReplayFast.packedGroup 6 0x277c0758741144636d417183d5156a0f8c1fb8223046227e44d48a1f0f36013c1ad8447174a0f343bf8c6d112a05cc3428ac316451d063a98c8e84ff087c704827f132a0b643e7899e84ff38442bf821f0e36383413f8379149509fe0f3857f01d6009c3bf8c5b0502119210fce1104fe267c4cc857f043e266c6b1898e843f15fc3bf8755133a26241f6863b0e9a1d5c4cb850d0eb226140f3857f1c1204ac1d7871b0ea21a1463b8c5f0de233ac33d8cd715720da41b5822301b62d3c10f88f30d8a1d0266bc759130a1d5c4cb8755133a0fb43a8887911d211846f384130d6e2d3c5b8804310d2341c1e4427f84fe335c5538bd7149d335e2bf83790afe335a706c3ed1af909fe708812b04fe24845afc379149d09fe704857f1c1a15fc3aa8e130ea615fc3a687590eae1d4431d8e0b0a1a35045af85af1afa15fc38a871b0f5223bc5628b111a8e0da413f877e96bf14340f3857f0e9a1d643a8837914aa35dc70b874719c21e6c3cb89fd16be036c2a18495091e006470cc01b10ad2d7e38d877f16be2c3270bc74d13ca25bc1ae835f10ae125408185429afb0de452a4d4187da0f5c5158a0b17120d6c3a34c5981b6316210fc50d0e9a0fb40f387150ea21d1c10f85af0f52239447785f1158a35f43e6421f843e015c286874d0a8614fc24a854f1a0e35043e64e159ac6266a709c37914a538463e78e089c1f0de466bccd714a138361bc8a129c170de45264e0982561d4c4d0892f1c0f0de452b4e0594ae04ac49783789bfb06ac3054dfb8ea637de5488ded94ae37963498bda9bab014c02b855a9b6b288c6da8a189b2b014c6ca4db581d616dc6314d9580aa0e6250bc7190e3629dc50b8a770aee2a2a6bfca910bba25fa690cd21153535f620984609adf0cdc0c34d458c76090c3314d218ec22a22687c1710b59342610a827099931bc433d48c183720bf403145778aee23023a0c799187514c63a085310cc932de3a086b70cbd32b639d87530e36090c32f86b70dbe1aa46f382e111de167c58882af06d629fc06d8a40986b090c31d8af085d31c5461a4097812e0ba2142c0970509013e04b804e993f025c6fd4c99812e3422158c0970561320e04b8d7c9173025c45c4c75812e343a42cc09710b1314e04b8c529023025c40843a1812e0e82620c0971afd145e04b85169863025c6644c13812e3652601c0971a4107be04b81ee975b025c5d64345812e0d12008c0970021006604b80188bdb025c2f64477812e11da3d7c0970f5d131e04b84c691b7025c46d48d5812e235200dc09700350cb604b832c9803025c64142e7812e0b9a5ffc09718e92e7e04b8b9e8fcf025c3f34bfb812e32625dec097195920ae04b882a974f025c6204b01812e2c02411c0971045061e04b8186886f025c21b40a1812e0282554c09715512e4654c83ed14412b0e36f8ac2945728ac4fa4b73828215620cbc50d032d2d765bc8a2307ee26a2590c103160f124429e4ac38926199a55acd8312fa0fb44b54a7398622a72537c5e313260aec4b14a6b96262f3a533c0eb1805297e120829f006e00cc29e4a458d2e2912524c53b008214fa522c63b16261c446da45a58b4a1d1a514c7170e3614ec514853e90c321841b44a2f8c821e745174a2981b612145ae4a17960e0aba088c0c902ce2c840884a118e9a14fa16bc71b05ae0a224ddc79d153226ec3208a2e902f205c08849e994fa25f42f085cf19b5264e2f185cd0bbe25c2371c41b0dc525461ad839e919712146a248c189122fda371c3d708c1157620a845e8a531dc41ad8bfa89df0fd456344e98d0a2cea258c079034d0f162e187ac868f2e441b8425180f203f40d4421d8b5e32d204fc21d04e1025e1e284ef09d212c446587130a5228a41288097142e0d0c04f425194520ce404fca111325025e04f809708ae09441a34529878a25442948581149114a64608778878b0f143ea855d0a522304524856b14be1b8c53584ed8d161dda1e2c8cb078a13b44f446578d262cea276c759158513ae3468838897704541cf43c5878a195c3bc43c589d613b427787510eaa1d5c5358a5f0cf204741e242518ef21d5425d825114d528463bc877f177a1a4453349cd84560dc24d7c77117fd255639a822091c30fac65b48cb8d0a232c5a2875514d61a644c98a4914220de2465c77711831d4c3ea8a72904309046ea47ab86a63792371c4eb09da1db4344c587161d195e27584ed0ac21b8a258c709096117be2b5877a896312c42f78a670d2209dc275809f09da13bc3448a730cae29ac62182510ece1cec3a086430f9a09c41ca855f1ade297a344c4b10bde37cc53345ef89621adc27584ef0daa1b444d78a6f0f56285c19183f1104229cc3448d4f13d229ac3b785ee904313ac62f88ca8f572ef43f088cb09d613bc31d86790eda25543bc46e3994e2552338c32307e21a2225cc3ed159912c64c984b109721b544608a66897327344c984bb09621b5453384b90dae33f435b867113d209a455a46718976094c33887e10faa285c53983ed107e2e9c56644bb8eaa1d644704383818a0e0a258c9930d6e12ec25889af1042291450b89cd07d22dcc53786e30f562ef627587530eaa29cc62f8a6a8f57094c3bb86710faa29cc56688e315a220fc3d54b738f9e1f6c5398753158728443bc4ab5956a29aa52dc325165d) (ReplayFast.packedGroup 6 0x39c1c5844706b6331c16c438b8716230c1f689f8871732c451142d9956a2d7416c8b0d0bfe1f3437b86fd15520e2c46183ed000e35bc4fc438b96ba2ad41ea8a2307ae282c1ad8d13030e0f3403c8067066e05cc06084fb19b50b662c2850d1baa17fc2c28b0f0a1a09a448c812102460b643e6844d17fe0e2c5548337052237ac23f80bd172d0b662eb86fd0ce6028455483371bd6297c05e847f04760a7a073c75714360fb40734061804a087c3a987d100c103764b580a987d60f5c4b440618f460f543078939144a0fac1f483d712fe35fc4de8a0d171237a40c381ff066e01d40d2817302de21ac12088dd080613ec17040258d661d643aa806101ba087c3a98751004a2a344f78269004e1a64378867b149e18ec50b402793de28741ea8ae907d60fb41f483d712ee2a3c4da8a05088e0d6c5d28de9079a2264663801d02e6061c12089c7002100963aa806105b2009c53d80251441009e01382d90afe018406e821f0ea209a45038db5004a292c6b182d114f1009e16c875900c2277c4f580258e3215fc38d82af10ba2bac5fb8ab910f222cc40e821f04ee079c0138a670efe119401284e108c2129c05488c085c706f45e042d98eb21d5403080dd043e1d4c3a883d515d20b8c53d8a2113e62e4416c83eb07d20f5c4bd89b914122164223835b11322e9466383cd10fe061c0b98241066e30440084ae98e761cac39e878f0f36350469b42e38eb2018406e821f140e28ac1348b0d15d20b8c2238d0f1a6f288c46189f89a1f0b64658c3d714152ba6009800b002a24d416c889485c7018458680eb0eb228ac55a83d5043e1c6438a8d0f14460b8c2db8ae911860fdc111819513f226a447481870f4a0cdc03a8cb09a1f15fc16c83d716f2282c0c38d13066e090403387fb053d2c3650c83ed14f928e61eb89fa940f1f3c06e496b93f20f844b540e78eae039c50d49c7866e1b8440649798eaa1d5c542472d8e8609a433f8d991b0d018603086b38fae0372030c0dd043e1d443aa875900c2287451089df0afe284c3598d63143d1ace13482d18d2e18ec66440619a6e1e8c3ac87570eaa037410f875107da0b444f98931151a28ec5348e17150a15fc0f3850d093e294c03080db1ac62a4c3a6869b18261cb443f826106ba18fc11e82210cc61d1c67086b309851cb63a6850d0e2a1d441af8dad0be2180c47285af0a86130c2a9c797122d0b4669b87590eae037410f812b0ea22c3416889c713de242c4f089e71aee259c4f2806101b6358c4f8874d0de21a64286863b18be30d460986610cf6098c44e84bf1b92378429f84c30a9e1e6468744bf8f2e245c3628a3906c60b12168c0dd0de2087c34c8b0d1a6e04ac3a882690cf6355433e89210e5a1d0c31d82d1149e358c54542d187da079c6bb838501b60b443bf8d7703ce14341f687150ea21a3c48d8a27148e25bc64c85530746104c230887715be12fc32887a685a314341f687150e361d445328a3712f232642a981330746281c209846110ea21dc1978ab115be0edc1da83690f4e1ea42ca82d10d4613342574b0d81ba2c3410f457d8d321bc42be4d678d2e18ec5db81270e8d34de3aa80dd1a6e1f3c54c4d3781ba1d6469b87cf13e934de10f80dd0d321bc43a882690cf618ec3e78a9514aa2f5e3478bd6961b1a643788ca504d215f624e867c81cf1d5c3aa8751194a2a14543826901cd04ce223835b0745049e1348d870661044628c899313d1039e3c783eb07ae25d4501844706b6039c09340618afa0fb40f387530e2a1c6c1b58b0d10aa217455c8061065e207443c88e90266351c23087a70f520ba40dc82fd099a16c45e08b2f02221a8c1dc4bef84ca02824d5c4c30cc50e1638d875106d6217455c881d10f2359c0994127880a0f32073c1270745037610f875302561d446048bfd13561d5c1348a8901ba0e945a68a5701ce29fc075869906860a745358223152e1a3c1c240e78ea6302406e821f17fa09a43a883a50eae2a2452b8b4d025626ac3fb874d148903763a9812b13562a445f78753144a1d5c544821f17fa302413489390ea21a5c31d80dd14fe0b6454e810d0e921b446ad881b18aa341c58985150e8d03763a98bfd0c761d4410f8c0904d21a5c1988a2503ce1d5c5448a71148624dc38a871b0a1a1d345db8d870e8e043454e8a73195a0e8c209846110ee316c61a8ab115be039c06e89bd1a6e0da2656c7530eae2a24286875117fa18ec3a68c09043e09a41988697176e361c3a3810d153a19ec3568553024232b423f8b130442198c18a84c30f3e0b226c3c35f1b0d087e702821f0ea61f5c4d04e059c1a087c3ec8e049883174c2eb8585098631042a04e1d8b0a130c68f4e058ea6381262cc7530eae2a245fe863b181204ac3a8874d0a1a16143a3835b06be0d74506886b07c6125452485410b5e24bc62c4a298baa1d2c2868585145130f600c8011003600722dcc5b907c230f270bce171531386e00882489c2f2a346bb897a9c1b38343eb821e8987125424784c30032006c23e4e118032006c008887e9c1b1d4c09589ab1c0d382e31f87469c13123c36f86669643178459047ed86b61fb210fc21f0faa382266bc7571c15323e5e483689587127462f8a8484ff0334082421f843e09fc53b89990af22d7a3a0c693149d09fe3ac821f1c1215fc13f8a191312)) (q (ReplayFast.packedGroup 6 0x4740b08ae907da2aa2106c0e709c216e41908759041a27c44f7869118e1083613b820d02c305845538a8b0462193c2448a4e841b047409a878f0f461d4c1ea83e907ae08340b089b5140a111c1ad8859198e232c539801c841b0fac58f41618ae2383a073c4e10b720c8409a8759142e039c0b089f113de1a446e9416184ee04d438a871b0ea204744bf8aa714c228cc4948a8f151629dc1188d7906d2193c527885510b62ae4242848b090e0cbc3fc88e90f521dfc2d784a50a7a347c1448287020203fc07c8731064e094c23f8b1f02660e8c106890f082605824bfc11d0e2a1d44561850d12fe156458f85f103c62bac2bd8d851af92bae38d8a5114aa08c467d82e8958733545ed8a4a92ff335407f8bdb19aa1c5438d8a5114aa08c41b4864f157212144748d290a79039e1ea83ed07d62c345158ab507162d7449a80ff088e22644f480e689c316e43ab84e1150518162f2801089c31a4427045b992fe16e450e8a130ae20de22dcc97f0eb216e44f7857106f233d22dcc97f0b720c84561860519822d7a302c135142e04743a885710b321cbc6ea85590be218143bf85710c7604d438a87510d0a1a4c52a86f10b6e19ec6318c6b11ca09bc06d89ad03a602845de86d502a602f438945998ae2146431d877f0d0a1a4c2cc4ac3864216e408e81350eb21d4c3a88ae907da285c554c38b156a2d7449a84471a2629ce0c38a2981fa01940fb8152942f1f3c09a497f8b7225fc505ca77140f3794525497f86421d643a881350ce6239e4f787c59bca2792339c50d0c461d3431d811d1af215646c387c50e8d188e3a68a168b7304d43ab875515851386550877e864304d43ea825c85af1c5438d83d7035a3254339880484bb0094490814986f2253209ac7570ea600943a88c0912be2a2409a825d134104d63a982d7026a1d4c012895f1bf630cc0a48a970d2208c43278485064229fc2448a5686431d4c3ab8a89181204743a8850d0ab2188c190853c82931d4c012895f026a37ec52b869314161d4c3ab8a89181204743a8850d0e9a1564311853f149205242dc4321829204042dc41358ea600944af87571512302408e89390ea204d41d38321134209a44e38a67169a0e7c600835d00d6158c270886a86431d4c16b83208dd315841bc432198121d4c012895f0eae2a2409a811d074e362c0aa87e1064116e63a987571512302408e87511af203e46c388e7073d0c8606d8753004a257c3ab8a89181204743a883a716fa283438c871b1522300c6c38a57073e15ec47380f901ee29fc2dc897e826b1d4c3ab8a89004a257c604875104ba268409a82d78ac2381a12ec11d12720ea413486990aee2aa209ac753026a2a5c5128a71148600944af87590eaa1c5438d869104621ba45398a9d0c9e0da4242885b15722f243fc88e90d7a1ae43d4877f0b5e148453f853d01f2040407f8a5710d625fc252820d0b6a0b5c143888706420972374c753026a2a5c11886910dd21d5c5448a2914fe2fd467b46e98ea62a443a98c16826b1d4c012895f0eae2a24604811d12721d4434a83311342281c5488cf70d262fd453f850d0e9a1ba42ac826d0bf6355409a46e9823a14346bc874d0ab2143431086e9149211fa198c3a904d215dc1984aa9969a0e7c1ae886a86630cc46c3839e94cf0ea41348398942f12545ce4a0b97ea29fa503c7531bd9271e13483a08c6718cc3d3496b898615024b4c7990c061f32465c79b1749230e38d83e319f63082460c495048e2362444c20303e60282437c11d16f920762c38b8e902f006445547f782aa056c08d806b01411fd60fb80a08ebb004400c801b10dd1c5e2e784c2855b1c546c441618e2a1c6c1db83b502c2058c0af87eb05591c461a28aa481cf1e6c20080e68dfb09b433f46b39b3a2ffc3f346ad848a01c40224677922e130a339c71b06d60da401580e319cd193e38b871b0fe908460ed82108b331c6438a871b149e292c52a85b70f5223bc4748b11032a0da446585268aef01a41d4826907320e7c3968d2b05ce05422a2c6970e2113ee0348d8b02ae0b9c270c03f05350e1637286770a8a1f02141c45f18560a0a157c69f19e1087e5bd894681cf311c0c340619a421d6c3ae8a84804b01843f0802480c31c6438d806101ce1d5410f8a93070a29ec157885d15d615dc529438581ce00945fe89790bfe1d44270421f81ce1d543ac89f3004a2ff44bc85ff00c2087c38c871b0ea20e1454c84e114f615e4157877f10ba2ae43428aeb11d22fdc6f384850d6e199c122823d10fe127c6d644e18b0a127c587438581ce00943e88bfc81cf039c1c28c08894f14343a68bb7113a035c066874719c223243cb8b7e880715e444440e781ce0e163ea802485b31a64378867c826b31d470e40e781ce087c134837300c21d4c38c871b0ea2290c5388a25153a1d5c16c8a7f01d615e41578b870efe217455c85bf0b661a1440e8aeb11d22fdc6f384850d6e193c54b863b0cba199c2cc8a570e622c4c4de84a7070a030c6a5813503b2205c44342d98ea61d5c5448939043e09a4012812b0ea216142868a57125e1fdc34b863b18b21d34656867b0d5a24642fd8c411c39039e3a980250c1e3272030c06117fa00943aa87d11721018603080e70eb228aa073c06118121f440124061804a087c3a9812b0ea20dcc0308a7315d2) (ReplayFast.packedGroup 6 0x5b4365406f880a0d6c3ca805b0f461dc408e80f300de2e3c5d3820d00ae02840fb8153016a01940cf847f0282348c42c85590e5e01da2dcc9791a9e26622ccc3eb0b32089611283511ab91666676859908c216e4232472594062ee44e843db87b61c92515cc45132d086e622821a942f1dc408e815702aa02e44154a0b95be30324bfc7950e961d1a4bccb651a9e26543348b43188a265c4bac11d0ee2127c58b4059864608ac227828303a60162371c61308c1193e3a28d871809155e6c08822889f0fa43274273889e1b8a037c11d0ee2127c6028ba70aae1d1404e809303da36ec0a983a304e601ba4b5c23b05360cac4b3c3370141239e1ed83d712c9232e4e883eb12e9230e005806910960cac12088a584ca0a6a44dc46108be02b418f854a909701a407e87f902a207b405048178d162b723fcc06b03ee05423fac1ed0fe91b9e6ca8bef073118d631a86e7100e37fa143c5c1050d1f4e36a8bbd05e90c9e22f8461064e152a365c1ed033d18163a484a18da21eda1c4c5d10c09092e346877e814f029c2a5421b96ca29d209ac01302de328c0504077880a1e5402d80150ee20e2422180a10436128409a809702e601dc0d4421b880a1e54125821b042e1d1c28986cb03522f7403bc07700351b2e3ca800f0bca025c24b86ca8f1f078c66184610e4b03744e0470587d6258a37ec5d103451ba61f4832308bd1b2e365865d0e0a1ad2356c1df0fe519ce0f183f31b09193e1918464850b0ea4134876f07de0f6c4d189c118a20d6c4a88d9d050a045414888928c2f03f444945b9864e2e2a2ccc1d503be159a112c225068f0d1c1b4457d9bca27222a2c98306f22722270c6d70f6d0c6607f8318897f182c2af44a78ede363a252cb7913b20fc44d1444193060fb44cf43d9888227041ec89a2891728e444944898bca01ec0d4413982720e2c4ec4487860e1bfc3dd444f96a62bd2190c0f701fa22b218cc0f701fa222a16bc7831b090b46287896c850f03c43c181070e4a0802108c22b042109be249804484232bd45a988a4841b1dbc1378443074504d604b81a281e70d7c28a812116e60362073c6430df9009e0128df913b5009601287550eb2009c4bc8bfd12b627cc08e80e7151a17fc2c4849f0aad039e01389790eaa1d644f9802512b604745fe87190e2a1d44073843d074e21bc6a88d9514121cc43a2835f06ba21fc12e8a7b0ae204d43b2806911121f4c0a88a9901b616dc1f1820081cf009c3aa80f3152625e4012895b0eb227cc0738a7b0ae21dfc0b0c68f14a503ce3aa80270ea225e4012895b0eb227cc09a80e714f615c45108bfd023a0ea43f68a0907ae29a451d89310e321a6c3e78a990b6e03cc15688c3082623a4111839d032a1d0c3988daf0a4d04d60138755133a04d453d85711c2504d63aa8759004e27cc012895b12f2039e24f8d78804f058409a87d70eb2009c4f78751026a3294012894301ce26144f2857b142e27d448689e713c2242c38c87150e36277c515828713e218ec34b821108261bc45928263041a27ac15685b7020e03cc47788e90402259c4ee8b11032a036c5cf83690a4e01ac11184850d5a198c44e87310e5e045c144c16f01b108363a886f1164a098c34b863b194a1d642c384a7041a180c53142878eb2009c4f7828713c908463ac8027142e28ac4f78751026a3294012894301ce26144f2857b13ea1c6438d863b0d2e2f6c3788969041a27ac15685b711de23a44768b11032a22cc1b485270446121425186630c2e1cac425420d8de22c94131863b0d2e19842c3850d0c461d3444e8c3501f212fc4b54027826a1f5c1068269051204d43a88211023a0ea40138a6684230834134802512ae08444ac82871299084609a875105a108361448a1701ce04d44cf8999041a1f5c4c4420d81ce24044c58991004a24f409a875105ae104c223898701e62654106899b050e263a079c3ed0e2a1c6c15685710b6e238c4778c6311860cbc56280f301c6117c108846085af039c4c7857b1c2a039c09a8025127a0fb44c7857b023a1c6438d87510c76083434a8c5f132a0ab42db88ef11d223b4588819511660da42938bdb0446121425186630c2e1cc439585f111350a263ab80e7132e09a42be8134850f1a3c5ed4027969a0e7c3a187310e8a0d74093825d050e0ea409a844f004e31c41d4888b001601a4388402784d204d43ac87530ea2009c53b8a4f003a2a2c005848917fe193c148823513690a1e3428cc884bb04742c38d791a3a11fa093c7310e8609a42a2812684631a3c4a6420d8b0e19ca0a4c0110036205a073c1350fae00940738561041a08c42c48148846308c407386e9142508c607385611c1e1d6447380e70ac22d7c07385610462285c12e820d0b0e282c31d85990e561dfc10680e704ee04d43a886850d2631dc621891b144e291c52a86f10a9e0ab418c87cd11c623bc6a98bff065e2b1458880a305ad08c609a87590ea61d441ea8ae907da08c450b838b16ba2ad45158935088e0d6c46f8899079a344c0c3816d02e6019403c80fd0022311c26784d300e60112118c135004a1f3c10f420d81ce158466b40e781ce05863ea813481cf16e40738a1d143e1a445ed8a1281cf16e43ac871b01ce08340b089f113de28ac4fa823119f60ab20b0c20d01ce13842dc832104ee04d43ac87530ea2))) (q (q (ReplayFast.packedGroup 6 0xa7a0a0c0e100b227bc50e834b09c21d2c210806f149e050450283d71686173441c86850d161a3c5468a8b0c762edc368881b186a356c5ef8223081a123c00e8d4901f221541448605065e00643d888290dd62daa2e6c4e1171e2aea0a0c0e1149e01644f784e10e9624ac03788390d0a1a2c3478a8d151618ec3688bb717be00740a08aba89c30384229ccbf14ed0bc66ee8afa85131d2c2878d1a835718fc5d440e181c208720a0c50d0b0e0d8c08b81411209038655d80e11bae2722070cac300b2038462e8dd90512143421081ab0f8a0a9e3bc857b14a906ae2108b1f01fe1de42bd8a550dc606ac65a8a510b5e2842144c50d07da2ad45ae838b01fe013c14488ad0c46305452a41ab8dc61ddc5668cb50ca21854308872481c303843c740ed9a16347a070cabb15862d0c5c7850d0ef20bc45c584210e9615ec58f81e311c230bc43b804d15623524563820f01b60384076853f0b9a289c21088e110ea2b445c0810b158614342a3806f025606ac1538051102a24646fe810e85e32d0c561806f00b20fac1f483d705e22e3c3bc856911950bc61ea874b12c603743ca84e10b9a177c53789930d9e0ce417682f10476090461c8873012a024c22985ec91970f543a588cb1366280c2f18a28971701646ec4b8987da273a371c8e311de2c9c56286e31891082e1a5810683571084095818103c60fac4708c2f10ea21dc1298ad115622e046a48ac71072042c06282230056083c06d868502a60a9c14f8815017e043c0d5820a8283050448c47c18162187a273c4e709ca1f0237ec4050df92dee1228b7a970f090c6dc4b7d865636a25bdc23d11391d0633e876d093901be037899900b227bc3a08838954f2a9c3bb4b7995a22c9c62b868080df01bc10e4b7398a610043a2873d0a1e144424083cb16420aec0084b5f947e1e0c6304aeb87962dcc1e84a2b83c60fcc23046198bea15a430c48eb95a22c9c1c088eb18911f160f185bd14c51e3e4e480f38af62eca037c06f130615f4037c0f3145601bc079c05915862d0c3e280f30a1a373c3c78aeb08420fb45af827911de32d4308877895d710fc54a478f88422de43c781e31b06036c5754b798f1e2d6607f8b1e8f1f1d34210853f0b5e1e3c6f28a548f8b03cc02c87c508422d640f183eb185e118443b8ab11a9209ec3bb4b5995862d0c5c78b1e905f218c47a868116b21ef408582530dca20ba5b9c1c702f52b561b18ad496bf108413c88f918912c361b1816f1b7e0062575c4c508c12ba6182837e8f1f09e41f6878e95871de42b8857b149512c607e84b0955303dc1444a7386460fbc22f4a6387e62b9465a4a39809601341be46058e9618145ee873d0f26130c2a14a298f2a1382424c03d093109e61f6827885130d8c08b82888dd30fa442486e8940f070c22949798646349237ec1730df90a2628a82888d97367c021854080b301645a18979152224e4365805915222a6c52b897f8af62fc2365c6cb188a2a224bcc059134201646fb434f869e0d4407a48f1846a0dc2434c09308a116e66608a7680b321a45a1805907521dbc40785b90d9709a43b783a9023a1b2c5a68a6703a213ec23f486991e221a24bac05102ad23c63b885b890fb2d9453c486980b20ea45a1849f0d962aea42cc68b17b5203e02980550132026c6ca895108a11ffe00884968f1f23bc65a445d8e421c7422e472588c221d443b8b2715621ffc1b446cb823a300a2dccaa11765016602c8999070b1d043bb405980b208763bc857b142508365b28a18827b2b14588859880b316e4106899d00b2036c4c1821d133e11045b2899501fe040407c896110d2078c2de835d027a378c2098c1c843b08344c185b9133a1dbc02c80db1732265407f810101f2258443481e307d60d7409e86431772104c4c3846112fe316c2868569132d083602c80db0b722d0c10e86cb02722e646f28c450eee1a1452580ff02022c7c0f187250c9e08341c289d68d970d6c5cc8de5188a1ddc3428a4b01fe2c7c4e4820d83c603fc55a820d149a0e1607c81010ee2047458b850d08fe15642f88ceb027a0e1420988f0841b2a641068858843b0874037cde500dd087602c80db0b722d0c3b8811d043a03fc08080f9162e1434327847f0ab217c4365880f163e0f6c3c7887510ee2c9c55887bf0ffe1e341b589c0901f104c20d813d14111b2e4bf86430c7e37ba10ecb99140d016602c80f38ef215ec4c740599bca0164037cc45149901666f28b9900de16e45a185470d9603cc09c8777149614344e48cd500b2188c32740f3823a1dc46f28b9914962e342868b1f0ab227f40f183db0be21e3420d887d08c101be2dc8b4300de15f41ad8b6507d631143bb87790d96203c10e8aa100b31dbc08e80f300b22c5c2868cd50daa1d343118b4f047e11fa10ec3eb14fa087442cc8ef1819203e550876f0d260d6c525850d12fe18ec66a421d96222b1452c8923145a1662106cb11158a24c451d8a690b3101be622806f0eee1a4c4e4406f968616e43658b1f0eee1de42b8806f15421a4c3b7835b023a03cc1068059193e292c66a88570a1a188a02cc11d0d261dbc525850d14aa26b466a80590e9a23bc10e853e80df2a841ad806f142d1b2e54287790ae225d453d405987d2203c5628058841b0d6c10683d5094a0fb464f8935115a01e451480a100ef) (ReplayFast.packedGroup 6 0x75452a87530f06206401488e305fe2c52255c87715be206452a40298ea62ecc40c856511c62b445938a3909ce31242178029115212ac24d4c2f87d627625e5cbcb185d20663c1881898a716cc615808d0dfd00a63c1875307e6206447187770d0e023c0144c518ea6310666a877697971d4c5e58c330ef12f2e62087530eee1de434386910d1e15945e5898f07521a3c34386850c8e294c526811d169a07442bb8856989f1a3c4e4433386520ccc0f54c4b9ac22952621cb19176531063a98c0e986b004c00588aa985f1d4c6174c0f981e2562619c57514a118de3a987b908ae016431b8952983b30745288c8d14f1029e25282cd027227641f980a6985f35844f24c2b98d2017c6398486814f268c4b281fb009e185c0534c1d8842106c2098c1116761a3c4fe89e506b6305e34386910d1e294c6b2898e98231d4c607cd61129930263a98d61149507663918658811707640454b5396a6113a352c73d0f221e4c3524b6f87d62dba475c36308fd14b61a5874d0ebe1084475852c855f2b3465a84cd0b260aba601cacd196a352c26685c48d771b0435d888c97ef13fc3164bc98f3a245a045c3ed159e08d404588ef063e2f245628cdc8f4308d45cb41d9884610941f68acf046a23bc5e48ac5162211943d081d897eb1b4c32e4bef8f3e1d1a5f3c79f09852ee647a8c4883bb07740728bb890df14345d7891710dd1ede3af87b6973b2e7429f4bd9820606a25e4cacf064a23bc2b38b110f412dbe0ee80e516de11825d3c5e50a792e7629d8a4901f611f23e2c4210f8920be3c1802510aa2ac45938cf3105d2e5e35f8d72971f18f46e54b8d8bca126426a82ee971707d46b64a73892a29ca584c3a9088a110c1a28b01014201ac625815894e7040429e42258f060fb4012813d11de23e425c87a91a721ef4266869f110e089455c887914e612ba531c63b0d2a2d3c32e80e7119b010c23e451f87da009443b886311ea2eac2308b5b015a0bec390450386961e0c012850311d62154471851e907b176c00848258a1e130c29e81010902298c00d46a78e7a1e743cf86a5898614ea183cb27060d14b61a5878307da21544718d491a6612e41118cb68a1303ec08188aa8a0b17842e78326831701a46cf40ef8d161a1c528408f86a62b441978b270f5620a43de83050d4e280c2fc883d119d00a63c186370c1e0fcc28485c1103207540ef88e311de23a45938ac505aa06543de87bf17560bfc217808f100a22a441288cd0bf212b4352849b0a0a2c241ab8d0502d203bc296802903152e06543811d12b92de60b7887e8e431c842a54b6b81ba2592390c1af03621c841c04a0386a61e3450187aa963315d44e4482f8ebe20ba371c31f0dc5141e1fb850680e712d403947618ad61d82581c74d160515de3b7857686631dbc19846b38ed61aca1edc45707b51cbe3b8872e94c71d34531482f8eda20ba371c3f10dc52c360128b7880e7024c03942d787f20b5a13cc02504f118161fb8604850f0fe414347618ec22fc209ac40102690a161f5828489f7002c27d4b038ede359a12ec50d04b915de005857686631a5c198498d804a263255dc0250ef11c9600587249097002c425496b802a25aa359c3a90d65271e3b789c68e5b1ce4396486f8e9a387208fc35f023d19be205866e80b70d6c02d43db83020f6a193c401064d049e39c812685d30fcc174472f874e21ba298c72f0a612a0634a8c3494df1a5c6a245638406158a531c63f17cd296e0128b648d03009434046db8ee21b6a31ac60f0c6928a613b8afe92d31da44b441338ed604ca3f6c76b0fd9039e3b780e68daf1b5c67e48498da236822f2c4d71091027e188809e86a31d242f240e381c60d441b5496399d21de209cc4570271029e2008962809301240534a118ee22f6236fc6df0d9a2dd2393c019002238620f2c34b04f21c9a0ecc1d903c906ce47188ef164e2b140d98c4894070ed44c9c21304b5258e02781a9034601e40b788928a3f2b1c28f87a8864f2c343ce8018836733b423081b3064d05ae3c1813d11de206208fc11f02d60362470c06b02b5185e07b86169197127c6538a4c90371624653481987e62c0a40ac5b30f511f4e3b78c0e8f6f2b4459387ab189e1ef23d8c03d092d18de3dc84570a3218da3c7c04b10311e2e17d82ff1a7d1c9612387d28db7145409085588bcb179436d447588f611d432c8a368db71b6c3db46e39a96296a285c50b1001141e56f8d4b0a0d14262e08a628a0f2ac46f1836b0b66332a0b3c5070a12059a370c63d0cbd19be2f286e10f6d18de02c863712a634bc53b463780b232ca2f9c78b0be61efa31ac57f195e254a302cafb0d7e36f2270c69314ad016602c8a9101c31de42bd8a5680b3038402c89d2828323d456f8cb5176616bc037c5610a7d016627080e102822a3c50e805913de01bc1f68b430c0a2a3431a885510ea238c6a48bab107212e4342865105a62a2c4da874d186918d61a5842112562b445938681189218d454085490ef118d628688ea8c0b20e4206c68b149d08e63c1834b020e0fb421086350c0a215443a88e31a922b1c20684b9196a00ac07185b30b7e08e431b820f0e4e219c41f4605869610845688b27100220fc33787bc8b9b21544718ac70a4632d2206c42108c2226c0d781b116322e020a0c0e10282274a144c23b04c6)) (q (ReplayFast.packedGroup 6 0xbf42de8bb303ce1de4622871505d219cc47788ed09ca06f43fe88b31956187c0588aaf085e1fc41bc88a9111e12a2167c3f30afe147c6a382fd0b7a2ecc0f38527064a1de4622871b0e2a1d64174867311c623bc27281bd065e1ff416a8cab085e2f0445485f70b2e0ee416781888a4f35dc4d1451f90ee2b7c17487788a37014c4ba45038132047c23e44c58f3216b20cbc587032d04c6102888900b1021e043812f02622632043c08708c204b4262431f883a0c7c69244fd8b9e28d227bc5410e2e14fa273c6cd0dc10f261af83c889ab17dc30d44d1882a30dc5708a2a894b130c5fa42d984d20b62251cc2115da210a227c23d0539105e2c28d00810f1184569868080cf1c7c04387cf00cd0ab6156870513450ab61f783e912c901ce37686b480cf018c033879b0271019e031845700ce2ad44ec806307e62592033c063027210c41d8806307aa115c09584a51212013c03383af055a0d6c011844711be016c6368bfb174a34c45de889316ea13f4039861c80cf018c252857907aa105c033841986b60a0220bc579088e0a020c7c1a7016e068a033c04f12122e941e58d31079a224c15a82bb16ea05b403c80a1066e208426884d511ba063c033824100890cfe2d3819e840300946b041879576276a031c063030d02e617380b90545018e3e7806308622762031c7d500c60802140c7790fd200944df42018862274a0cac4470735018e2bc806315c61c543bc406380c6061e38f8086826f0f340b683cb056a028469886d7177a13f40398be480c710c403140e98d1a1dea06fc97d0bb62a3a031c0630f9e2762031c71f00c6021e21889da80c710c43d180870f3604e43c087d5055a0dcc4e589d31382105c20c81e70b6e15cc3d488ed1166187c474819501be23bc3fe8b65089e1dfc622871901620804293878f01d2128c1408063026d021e21887d513a616dc2b981e7055a1dac209808707ba1e245b288e50eaa17c44eb86f10f99021e3ea89d3120e272c48482ad06e61e8c20989c1010e0d6c1ea83f3094a237c1e689651132061c027817302de2dd419f889309fa1b64039880c886315e455d42e39a620042156c579199a2aec4df428191de2b143fe8465026e0a043bf408783ce15e438f844f05fa10c404382e3055a1de2227c5791a8e1de443b8adf055910c62db81e70af21c7c5e0843110e2113c43b88b10f82351a26bc5a71665132e2df84ca85c715cc47788ed0ffa22cc65582e31a85132e36087ac895317dc25484f6889f2b7c2128ac10f521eb46378ce30f0a132c3f744258f0e20521accc690f0629b2154c359055220a212fc25f04410c1618287bc88471e746df437d834e068c03e80750aad0a0e6d5807d064d09461ea8441094a1a6c36a824306720bd464d823989ae1ec20d9ca290eed06c64c7816b8aea2aea047c1b100931d4c3bc80490aea2952024c08f02d601243c18753095600a432486370c1e08e41418bb30aca15d4523891b144e06cc5668cb50b5e16cc2df85230a36094425789fd0d4227241a68d1710850a0e02484ab0c6e104c20d8421176615942ba89ad12de29344fe89e518da10040278aa906b60944654883d10ad09464d6896f149a100402781fb1552094442b4239811e08e2024c08f009205ae5d98575131e291c48d8a2702d62722024c783011e1d4c31b860f047201245d989790aca15d443a8877144e2c9c56f87bd159a32d46a58d4f0d82314a024c6370956023c11c860f009214ac4e4404988461094210841b190a2ecc2ba8a471236289c4fe89e5149a0df41ad811d0ee2012211ccc8d131d0126115832310ee210422780490505023e3a9864b0a3e139c014869b095618dc5d985610aca15d452689ad0daa090c6dc872113fa27243a98575123609dc5238a27123a159452685610f06183c1a68107163e07ec3c589e50a06173411c808e8f170ea408e81d102aa362c07b88568e43272431b84ab00521a6c48e872113ca1d4c48d8277148e289c3c1860f0a06082c11c8b1f14a610042a64721961214a228fc7530a3e192e6458a548a3f139c31b860f0e422ecc2ba864b0a3d1c863a987211916291a390c4ab0ea600a45d985610aca15d4526891b144e247408e83311392232c1be85f11771192e3c1875318d2279c59385cd1395147e4f289c90f061d4c105834b0b9a31845688a390a3e0df6558837c8a0f15942ba8a4c89cf108420d841309562ecc2b2857513fa27942948a4c89571d4c4b142278fd623fc1138bc486fb2b7c5668cb50d82148c1b882330a0d0d562d98c2a86531944566402980520ca2199c68f14950ca66048a7883d71a3c2f74029805227546198aba805300a40d8c7db0c6d02363a98d6080532f2c60e8df318221d4c31b8029011a312a053c2cd094902360468b3b0d0e0fb41f8813912ca268c05389d70b96176c5178b74811b1d4c0468c4a821f1a3c52a408d8ea6183c3bb87790d1e023443b8ab115be32d42918ac7139102363a987790aca1ddc343878308be118405684ab036223e447a886715be32d4566851b0c96201c1aa8357065202343c581eb021e204c4164329815a0ca44278853106e20c412d81eb035e0df20d8c0ad0f7a06c417f83328957117c23080ad0ea62d5418f88e315a22c9c51c84e70e4100a659d868f00520fcc61740298956183c22f846103be) (ReplayFast.packedGroup 6 0xc0454689330e4217b4047878b0b1617f454d8347084227cc1ad802311320f345808e1102f217245fb80a08bfb0c043ea8a8c811f1f0c4eb845717221c5c0958301151a17f453d808f0faa2a6a2fec413059a0c0454687d5068f1f0c54c89d708ae2e440128a69147624c454d87830eee077c43a8877164e2ac456f87bd1a7232d4566869f0b860d1c25741df93ae1f0c54c845717222ecc012877703be1c5a2f6c7c31532275c4bd845717221c5c09580250be217b420987c9153609f46248777176623e456281df88c2077c22f45ed86022a3431086250e42115c4eb87c317221c5c09589330bda17f42d385a315360f3413e87311492244a2f6ce110bda0aec31947c386021f6c546451f86022a3438b849f14a6340c542856b0a3d1e2e4eb8a7b004a1e2a2cfc59f13ad1c5e4eb871712b51f063c6800886ef0ddc563442580d610941af86b28f7f10043df41439112050c3b2408182e60202212c76b075224cc034806b10fe2ffc5f44227844e10923dfc04f03461e045bc47b1869a0f8c1b447958af6333a194c02506521dda3c7c50503451dce01287748e3715ec46945b180d23642227c261089d15be28685870a7d152e11188608a3f2aec4eb44f58ade333a256c74b16350c064eb80250e361de217fc7870b621e92157c78d166109f60478a7a837b15fc0de851f145502ae36a80aa84b70d6c60b8a9283bf1ee43b9845700b2183c22d81d503be1e0c3b9856114d224c412d88e3164e31243de82ff0fe622bc46785f9095a126c2b58a5284b707541f987830d0a29a451d89311a721ea43d385af099a1adc37189b904b623e40558b11152635ec13e40ab8e9a29cc582887f047e02aa13ec3f314d228ec49884af068e275a12dc78318920abc3de42138bae158424f8a530b0215ac347895b150a2a4c07f82dd1a222904437418594d228ec498878f01671e241ee841506a61d643bb877905ca23bc3d487a7099a00044318ad1101621d41db83b508c21654351861503061712000c78907ba1d643bb82e511de1e9c3d484cd0ef210541a9838106fe04bc43a887b065e0edc1da81b50192165418082130d4633e455e805f165e13440c18185106a2244000825b0d2609f427a80b2825f10541a9875906fe0e043c483dd0f4e1ea4266855d08c20bec13e80ad025e06bc30a8aaf0a9634e437142e5882a0d4c3ac8ac510ce0b942ae846106fe0ed40d682fb015a09f46b489928f1f1d643c5c7790f0b15d4529478180f22f62354c795153228843cd8a9b07e61c8c3548a7a83df10040f781a48d5301bc549859f804a3584529406f804a01bc504879f0f3a1c845a2872b0e761292037c06f091e009439e872b0e761de43bb85610d0a14ec26c865c80df0d345298741133a1a6c012872b0e7624cc037865d0cbe088c11e8369119a2ae44748c210ef216bc2b08581160a256a037c0250f021cf439586b70d521e9c70888ef0b3e2c44421877901b601ba3a0c27715fe0ee2391c51900c7018c04747218f3e1e74708471f8d8a1b4c00843078f0632d418388e28e3715ec529471995261a441dc89d68e2f00943bc858114a51c5636a840e8e0b1a4c1dc46e18a1a161459544cb8c762fe2212cd4b099610944434513804a144c2aa8baf0c060162361c6990e5a1f4a350c515022e156a339cd8b1b19192e59e83f9141623d2068c0d112b50026181802b084e01743d588290f7a031410780088c67135c1e745998ada1dfa2a7c3b913b51176647845d0e4618ca299c78d0d8514b61fb82f08a13153c24e44ab95da2bea21ac79d17cd10ae3ce874681a31d4c3bb842b0c6e03442ea852d18f22534284868f086a2562068c52d085618dc3a98457129e252447d895d0f0625046d280d10b5e175c3d4893b11de04f449e877704d212aa068c52d0ac210ac59d8c7901a22904284c94d124a1a3c2868b0312b10346068893b0a5a10ac59d8c7904d21a143b785610a120d743218db1129a2494347850d12b22c0c37586f30e9a08f43538a8105920882068cb3b128203441188958868f194435c86bd068e221a068c56108561d34068853f0a1a2492296c9410ea61ddc296892486532154471832906d114b634289430ac218dc21588fd0a1a253434789590a5a1f6c4ae40d18c6e18ec215874d01b606043a988fd0a66166442a8b2717661ddc2b0868518f22edc08280d10a220334492876d12321d1c2f887810d4e1efc20d89448b3318ec215874d07d6253c4a488fb158e30a41b58943128a0d243b7864b0d4e1d1c28689250b31192e21583eb158e250c4a7894911f615842c2859998b612742cc8db7127914ce06d83eb0856253c4a488fb0b5e17242ea85d30a6605244ae87830f52128c4778945162204f43ce8ac7127a2c0c4a146378ea61732255c42b0b92174c0a486851aaa1bac3a0442b8956254a0cac76b032906de21583b7036e1efa21ac7490ac215d4352895283df10040f782b5086918760f183ef08c9076635f8b5511de23a458888bd03b20da230dc0250b9b24843bc45bf8d0a0ee22abc5810ef110a650f855713850c0e21483b506061ef22d9c025087d15ce50f8557804a1f0c3bb452b8d32149e3b38cc889cb26244e184a9804a284c217c6930eed0ee6012877685d3175429d42cf84c225aa0f3c76b0d322d9a0dec2cf059a0fcc2bf851f1a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c011448b8aee008a198c331004510c65358022884b29140114417945e008a208cde900450ebe589802287471534011438d9aaa008a1bbcb4f00450d1e5d68022860333ac01142dd8c1a008a161c66915fd0a86330802284fb2e84011427597be008a136cbcf004509ae135802284cf099c011426384c6008a134c26d0045096e3798022844f19d401142258dee008a109c6eb0045077e37c802283b3190c01141b384d2008a0c9c767004506163b6802282f31a6401141618d2e008a0a9c76f004504f6334827482671a0c01140e98cfa008a071c67b004502ae33f8022813719e401140998de2008a048c6690c11015e320802280ab18ec01140538cd21472028c669093d01265528022802b1a54011401383260f3a005c153001601243ac87770ac2015c029891d0ad61a2c49380511265002e00a800b0026222c2ba891c80a31db458b4049921a026c02483b100aa1dac04c805108a2365449c80150026002c3b780230ee22ecc6a7816113c50146484890d012201543b8892700a2243402a877102f1024648680550ede008c3b88751002a002c00983a5074e240c4f180e880ab0244484890d00ae005400580530026015407183a70155038e484805701c623f46bc892700a3014455d40e380ae00540058053002604ac055cabb0ac22c5c4f14055812224244868055002a002c0298013111602ac1cf874502a615846ea8565124d02ae00a83a7086230d2048c0490762243400a800b00262254048890909162aec0998561002a004c00587b9101e015c0298b17027a278a048c0150026002c44a890d01360264048805500a602ac1cf8909004a06145a3877900ae014c2b08b1701c6249a0c2c90d12120094005806711fa1de42b085650c9e249a055c0150016004c4358895121a015c0c2892b0366222c03388fd12122aec2b280ab124d06ce0c2892b002a002c009886b00ae105c493891d0ad6054a0c2c0150016004c0c2888b0ae2054a0c2c60f002a004c005890d030a240c1d48909134e2aea0c2c277075e243402b8d79188a249a028c05100a615842b48159040e24aa0bcc025002a004c00589e30ef105861d48902815717fc40d4049921a026c04c809113fe0124055413380c6222a055c0ab00a6015400a801300160d6c1d18433112a026c04c809100ae04cc61a8067168e2c5c2b081528267014c02a8133127204f44a840ab80a60154099893912a202ac09ec3a90ea631dc3bb40ab80a60154099817912710126486805300aa0264048809b13fe04cc49c80150016004c3a88771124e02ac2098433071a22540b0804906f60072024c935124e00540058013030a21cc1f98179025604f4024888a82f30054005801302f10616484809b0132024400a800b00260fb43918b4705ba05e64f18bb282c30054009800b124e1f6c00e856902a72aec484413d80a2014c2c581590a36074c06d890907d6118462d80e38ad62472055c0990122026c4ff890d0ee2249c055805300aa04cc49c856d176502ae6ca876f00461d4447e83a91a9a240a011c301151a008c3f08a2080df038c113402393ae008c3a0899c804702ac0118a0913ae1f0c54c845717221c5c0958301151a00940c289f3027a109454d827d08360d1c037413d93ae00945a1802314121f0c54c859f152606144f980ab1372090c38b8301151a24cc09e83a917160a84152830b12cd04f62df89d6815702ac2fe8a9a8157275c0118a090f86115c5c8871702560c04546802504fa106c0a9806f8eee1de4109897a8047275c3e18a9908ae2e4438b812b06022a3401181fb0bfa2a6c13e858b0bae03fc29e87bf090a26e40378a93011f08d40ec406f80460c04546871708ae275c3e18b91025617f454d827d01fe00943a68a530dc2077a011c02300de115c3e18411011e25ea037c4570f86008c208897b027a27cc4eb8025015606cc03740ab8f862a644eb8457172229ec2e080f10f0a0dda037c99d13ae115c3e18b9115321c5c1808a8d0b16167c54982430d361b54037874d193602ac2988db90cbe17243a18676827b275c38b8025027a26742948a850636294a09ec74113ad008e3c5825b13e6008c54981611071008e4bd8023137204f44eb82250e2e0c04546858b08ae1f0c5c88a99126601bc3a68179160a0d8431f83cb05860f3212dc9d712f6008c4dc813d044a1c5c1808a8d0b16115c3e18b91153224cc1ad825b00de1d340bc83cb079a2c1431f82c3842e0af426b8b010c5a1c3c385865e84b71f0c54c89d708ae2e4438b8a93046a1afc12d845c827b089438b8301151a24cc2d785d30b921c84708851f13e60d6c1e582c105861ac458087c31532275c22b8b910e2e0c04546802514d228ec49887d5153632d4477813d133a1ddc23b868504b62edc43f451f8f862a644eb8301151a174c2e48e110b5e115c5c8834b0c0a2a4c3a6851f0d361f545c7854b1535147e57f8838844b104c0a9851f1535077e18d8a8482a7275c3e18a9908ae2e440128a69147624c40ef877710ee1a1456f8acf196a2b3454982250b5e1adc3a6817903562672011c97b0046023c3c584570e2e0c0454689d71266162c2e986a9197a05e42f6887f01f2235c1b183cb079a0ad406a8719160202840a9806b133917b60808b0682f31c5c1808a8d0b161d345398b0510fd008e166897b0e2e) (q (ReplayFast.packedGroup 6 0x72103c207003916162c2801c8b13162400e46298c52007227fc4ff003918ae315801c8c03180400e45ff8bfe0072310c621003913e627c801c8ba7174c00e45db8bb600722ecc5d90039189e3ea801c8baf175c00e41fb83f600720ffc1ff003917762ee801c8c3f1f8400e461b8c4e00722c5c58b003917562ea801c8b9b1f4400e45bb8fb200722dcc7df003913ce26c8d1480b31f3c3ed805889c71d34121802286b3148400e83590faa29c21acc521003a2aec2b085810ad615d44a78a5d14b21f842868705132213cc0128a150b7229b41ac878307da23d456f8cb50f4e1ddc2d786b70d1e29943a6862304ea2c1427145b98a42163e3ed801c8a571a3c291c57b0ee514862bd8aba89e700942768a4689a7013c3888718897713cc2dd861e8907040c39e8d810bc212442a14059804a01642e64453884e18ca150c017001e041200ec9d3003a0a82059c3ed004a0ee40598778881b0cdc19580a087431c2c1328bed0ec90e163d78048852b05bc3c74009869a0f8c3c480251842128c43088e315a20cbc5938008831f063c33d81a2803b274c01282950772114c00e874d081a153214ac295151502ce3c482e5000202cc47788630f522ac4291884286f32f8c177434786be12ea097c779025e1dda185c2bb0d9a0bca00ec01d13a50c160a98b6c85e3080c47042db86163422169c203068d08b61fb86870c621e82040cd5f0459007630d801d13de26d404082d305b626645278aa106f10b6e16982db151612742df42db8c6e0fdc35f82350f16117216cc49d05b10b4e08e829515160cc4150ca4f0e0a266214ac201149d09561fb86bf046a1a1c22e40bd8d1a0ee2040c01d13de186c5278051010235e40b58a768103293c345877c803b02f400e406f8d160ee200ec25513320b4c34d806f082618dc3d180551576020454880990466064c15085ed0b721d345db801d0a2215844908aa1160a03e408b89690a820a5426987230bd502064da825513320b4c55d85610d3618dc1fb878301022ae447487a70f521adc2d782db0046146c13a8721124233045828a7685b71d342dc408184aa26640378421143a0d0c2138a05136a0b4c55d8561069618dc1fb88bf06d6088c06d8081075609b4550826707410b4e4da806f004a2a2c3bc863707ee1afc11a834b15f62ae4474887910b62b2c5308a331252352c3d382f10c0a1c743c38a910cb2132429087d7111a171450e841f083a1b8c356846484ab00941c2412d8c7e120a037c9b5004a0d2c037838116b6095405e8253069618dc1fb8025146605e41698a9105b62ae45e2836b0ef2088c096895715e6016216dc783004a23a447b830501d50b4e1a58637046614ac545862f0d7e08d457d885b15961e2c32a425580de2d6c129834b0c6e26d41fb80251466266463d8bd504aa215455c8b2711d203ac5488aa70467005402a852681d70fdc012878318921ef46a58cb5159a164c26686fe80df2b4443a89b50c6e03ac50e834b10c62ac45e28adf07ee117c169806f0f5903ae31b89b507ee218c5588adf00de1f5c65a8a908103036c4ab80e512ee0ffc04080eb14ed020634d874d171e304c11984b50b9e0202119cc3d098617842c7406f8b5e18dc4da83f706962be4545836b01b62f14119863707ee00945308a3312521de40378a770e9a24842b78aa083df1ac436182db02da07ba3e1c3e3156d18de31b89d28f7f05e40744637951e18dc3ee8a1c8efb00943be43a18e161be205ec40d077102d61d5826117d20e8421c869717061c2c05a80bd18c91ede0288d78895b10142564637951e115c01287cf1522016431b47af8c7601ac34b478b8d1e293a3c2c3f511e11dbe1d5846988d20ac43b6c11907311d9e08c80a086df0f841b7439b990e0e6a15ec3f91819097e1b082bd04bd1d0600b82b7009e2baa396c50d030a1d1a005c00b19dd050e005814283df002c0f74131801604c2391c00b0fe91c8600588cc826f002c09b40b9801602e21bec00b06f91c660058b9c8e2f002c41245fd801617f2388c00b16e5167e005859e8e17002c44446f980161fda2a5c00b0a950cc600583308563002c158422f801608ba37bc00b10210e8600583a08de7002c61846f18016341a375c00b18590d1e0058346868b002c1a246e18016244a361c00b0f5d11f6005847c8907002c24144bd801612f2240c00b09011ac600588da8967002c25946a98016235234cc00b12310cb6005832c800f002c003469780163002173c00b05cd1a560058bfe8d07002c5cf467f80161f9a33ec00b177919ee0058822886f002c21b408980160222050c00b014119e60058aa28ceb0fd44e6466984c603a2330c4911be1190e6e889de8c83115c32088ab0ea61ee43ed80588c83224c55d858110ad12fe3b88c05023a162425f44cb87f22b1a174c00b115611f424085610af2269c445874b05d1008e26580228c771b0c01141e783ce008a295c52b0045149e293802285b30b6401146338f6e008a312cd6b004518365d880228c1320bc01145fd94c6008a2f6cdb1004517063e980228b7f36dc01142898512008a142c2850045129e25380228b3f271c0114577964a008a093c127004515b639680228a9b2a04011454b8e22008a28fc66917f9018633480608a3b299c011451b96e2008a26bcb030045127e537802281cf) (ReplayFast.packedGroup 6 0xa5c09d83a902320ac41528685070a08bc56b8a4a852f08bc1c287550072050c132814d0e1609841c983a902b2362c03582970d2e19fc15f885701f2292c6e1856516c2294215fc22f0ec20e12117c22f0072050c132870b07260ea412f8159023a293212fc3a900d618cc526422f8072050c132814d0e1609841c983a9045e05646c5806b052e1a5c319867f1106274439a872901f22b9c1008a82845f0e1434587550072050c132814d04c2045408e8883020231fc53a414d8e160ea4178876702a9050e1c98385075204ac3b7829d14220a6c342806900d61acc34b867f07321cd408a81190142050c0a6822f13a2220c11082b3136608b434d8a82845f0e141c983a914221dbc14e8685053601a403586b30d2e19fc39a8399022a0e84238813b0e520464050812b0072050c0a687a30e6e01842f788571392097c11082b3057e103c4d6822d14a213dc55f8a4a829b018454485ef14ad050e030868501222e045268bd30b71024604880d38fba2952048c0610bdd00e630f814d070a050c1c983a906861fac3eb87dd0d2e10ec219806b05360a941308395072e1a6c387815118ca00e404880511af20de2048c0510b1a1d3c11780d31b5a12fc26080910b4505361d4846d070a1d542b0814d028a2ab4152414d8a060e4c1d48467135e053416585638b1a187a165c3930752000c23388bb135e0e14165810106f303e438a42cb8b16119c1d4839907260e7439b8729000622ec3b289af08da0e140a181510ac601a438a87dd0142235c1d4802f081e0de42a18499171a12dc1654379875200bc050859f187212dc1bc414d88ce0e4c1d4839d0e6e1ca400188bb0eca140c4d7846d070a1ed430f87090b1a0a94034806b029a028447984990a86167c38ac88310ae12bc435459f875200bc06c81770bd5140e233846d07260ea42cf829d089e0a942d8826500d60534050867f0e6a1ca439b8dc31b72198c3da847d0a06235c38a47f58b36181a2cfc6850fea0e121c9c3850752167c1a1829b054a0e841c9868502b21fd62b08b508fe729f408088ac8fe30104378459f86be0d740348893004a215c1c2897f0c3d0e162cf83848fb7161428687690fb51fbe2888480826b1e6c20080f7174a1a0c224844b03ee04d23efc2530d0a1b9433681850fbd1d263a5874900511fae1d58b9a8fd3068c01c81a48fcf015432f47e38d3e17e23f0c6bf0fc10c161d281b306090c2e27c849680ff0aec1fe86cd0e9a18f418582ed0cca0cec03f47e1846a11723efc05501c51a8e0128c268c671dc434b8c910de5147e28f8bf0823f05e40d9838c805f045407b87f9023e0282016c02f005a0dc2317c0fd01ee21aa0ffc1ff0141165e34585968c2b10dc1e5459797a617fa257c56b0c5d126e1a9878d0c660edc41d859710a2126a172c41506a61e2443a8877065e2b7c1da82e50f5220e435184cd0d0e12ba172c3e71a71060e3ac83530f120f7420a877700021de4172886315a223bc40588750f520ed41db8461099a16543518615030617123edc5ff0aa91f661f98c068fab1d4c62446358c6a1de23e9c02914f22f5c52547d180521f262018bb28f8f1084043461b8c36056a3e0c235117d140604a85008f5f1f1c38946599a92216c55c8acb11d22f1c32c479187f216f4430467b82a619ea37bc2e71b8a1bda390c4cd0d3e12ba2a7ccd91675063e3cf8173031d085e02a8213171e2e8c362879d0d6a105c35682170e411386270854e81c31e4407047a18b4e182a3c9c6751766061a3c8c02513b519d620187910b0215e42bf85610256353c497867512491e2e3a68b8f135519d659d868500aa1d34095827713921e2c2d785d7163e03941fc8cb511de2c4433a8371135a088c578478b939206142868a2716761a143a686490a7e292468f80db0f16130c34e8b8f071a088c10a82490e320b3420b8b1f13fa128c45a85c30b6a12ba3c5c0db1392289c2c885fb0d3203340828857030225b44fe83e310862ae44748acd0f161adc4d6823f06ed0b862e985c905c11e460958c51125d1e3e3b4879712291ac624688810d6116ae3f58566821b016408685ab06b3310c4e740b386b202ca097c359025d0b961ac82e480030d64000408b86b2022a35dc3590d751e2e1ac8c028f0f0d64557477d86b2226a16fc35905bd1dce1ac8d2c8e3b0d6469a445986b21162388c35919f112be1ac84ae8b8b0d642e2405f86b2017a371c35911191b461ac87f28d870d6440246b186b2221a2b3c3590acd1ab6006801704911a962df81b3169a127233dc1b30aed195616187768bbf2c8c00c801b002219022d5c7910f26130c39d85ab0da235622d5c6850b56177c1dc8cd28b571d243528561176604322d2c01b1c35168e2d185a48b5316a42d5874686830d0457b82a481db14340764359948e0d644e546378ebe1f02319c427140518be3ad8bf08017115c005408f87ee023a181c78d060506de3c681b6894b12d425243a187560e821c2c3ab07090bc61d582f08a671d7c29942af8ebe0aba168c5cf05a104c604a81308c5b1a6c65d40598fba0162307c60f0fc51636307858c8bd7183c2f545e78c1e179a280c60f0a01182e307860a8c0f183c30345e98c1e17a2297c60f0a5d0076316801c840b081400e41f183e200720fac1f5003917ee2fd801c8b97172c00e45c98b92))) (q (q (ReplayFast.packedGroup 6 0x1a84240416382ba0ea41278a1100a206ca0a3c15d0752093c50881b303ae285c0a3814d05ce00fc0b182a4849f05340ae811d07520e3c27d864e83af05340ae811d075205646c5806b0c9e284413281d70365057e0a6815d023a0ea42c4815f0c9e284413281b30386075e05081cf00a2329a0e1c06b040a05620afc15d0b1205343b8811d0752362c27d8205071e20aa0a6c15d023a02bc28e40dd82ba0ea43b8811d03a2000c4e181d7112a284c06e85610b1205340208522829b00940af40dd800605741d48771023a07440eb88951426037401f806902b2093c27d82e70386099415280a10d0a0534102424f823a0ea44d7851d0e8a014460241d7800605741d48b4d036614545098051180a1624020814d8006148c4e140dd87521dc408e81d10006053444a835f169a0f2413281b300a203720a6c003023a0ea403481570ac2270c012814d02bf2ab4245414d80060ea408e806902ae161c50c89c30b1200940208ac881bb0ea450b8589023a145401780d91b5a071c2d387a10fda05f2054c0a90ee2047400183a91386009406e89f912a206cc3db8a1902be284a06ec0a907521dc408e81d100060ec41ef80dd13520534461889481530ea43b8811d03a202a41d883d711ce0f640a688c3112502a61d48771023a07440eb89c107b202a40a688c313f5075e1d48771023a074409585290fda36cc4a88445014206cc03587b7043205dc1f681d6843306041f582ad13b6194c01441d78ee20ea408e8529088a36cc050806b0fda07440bb8025026205440eb805912f9075e1d48771023a07440a680fd06421904317417792ca185c3fc417582f2058e3aa8b4482bf010463f415d93a2057c541849d02ba16fa0afc2011499057602083b8829b0d7c1d48a110a2a0994017414586be118c0a280a101b2111439b839c828b05d423180a082870cac452410980822cea05ac3ed00b22952057c04115b902460348d9680831d541d486850d161a1c5288039012202bc42b82450b620d1408c810900821c3433340af8d161a1c52883a90d0a024432989ad0006284c4e483e9016a292c0578a5714b6189a084cb4302ad02d6345868714a20454342809107521edc07c8a4d02ae31142c540918072000c50983a900d201ac42b835f022a27243598a570122088c121828d135a0e641f48413015e03e459f815d038e028422189fd069a1e341db836715e9024603580690072215c1af86b314ae27240018a1304ee0244057805904a1024608a835f00d60ea407c8b3f0122308c373873502ee1e2a048c06b075202440e3829d04ca0282057c0631495024608a835f00d20ea41a282931b4e071c39b8dc301f2036201cc3a906ba098411e84db089e0c241a283390232369c1cc8729088a2e3c1644003870a00e4048823d01de0e140018297023a04ec01c8091043208f414c80b50e6e051439486cb015e1d5456b8c7f04bd02be3aa8a4b14ea07ac53c40918072000c14b811d022a00d41bc83848007000c1d4839305620a8c1c280910c3e1a145ab400381221464001811d0ac600e41328003070a04741308115029a00fc1bc400384ca1c2c04883a902b2000c051843d0ac20e1428f89c880070b2c1d48109000602ba084c03904ca1c2c1d4828b08e200fc06d828f04c2024428c82230e861cc41af835b0fe2042444989fb080e050c45a8d93049d02be01c82650e160ea4145847107aa02444d7815f13a2187c4ed80af0fba27620afc0910147296c30f409187520bc41d9870b074202441b7888b01860d7c08a89cf0596056400180db01ee25cc05181d70731028e53f856112460e143aa80390446104c34b8433014628041a682bf0f1a0f8442a832f164e0edc0b1815f0c3e2ddc3de83030eea19ac285856683af00e414585610752000c111838506e626bc2388a7507aa187c53f80db12461d5422b85f50fba29f43258c0d0b7a0b5c477830703c2075c58882bf05bd0dbe178809107661c2c01c803f00760b2c0a68119023a0ac405088dd0b1a18aa048c3a107661c2c01c8223070a0ea43db836f048a00fc12082cb02320ac4151839508e20f543eb8091149a2a2454189b30d1618c45cb839681231d844e489ad14a2295c116868701210e8601c83a9042a11a45c1439388761db21b7c36f070a1edc1bcc8570ec2220a178c039051e0e14178837908120e4c01f82cb0fae04741d0439380720a3c1c283a9111608645088a750fae0e4a204c38507520d7c08a8b4d00060e8653a8393895e29fa1bcc2f106f20e140288d79072615ac3fd43938fae2a221bcc37906de0e140288d7905e200e41c9888313a208ec11e89b3150608b41cbc7dd150d0e4e257838486f30bc401c83a9007e0de41c286850eaa2f4a1bcc2070b16056a178c03914960dbc1bc8857048a0bc21bcc039047a0bc617889c886df045407c82ca85e30e1401c86850eaa29443eb8a5706de1ca439b82f115b21b2a178c03f01f20bc21b7c3850fae295c5288039051e0ea41a3836f05e3215c11d82f086df00e41c287d714ae294412082f1935a08b406942cb87521d943858150857f0d341b7429780720ea4146806b0d2e0e62117c69b13a9050e204832080730e143aa8039028609940a683a9045e0a5c08c813b05620a9434285ef0286099414b8039029a04541308857020200e40a18265029a) (ReplayFast.packedGroup 6 0x1ec445f8b6306d227f404180db07aa0fe436a800b12de0b5c14a8a4a859f1a4c165825704a625343428055030a038c12d870b01561f7c348823314ae1e0c3ac827b164e114c3de87bb13fa10b41ba85f10ef215845c289c90e02289c02a875905ae2ae447482d901060b3c4b782ad0c3d0b663c183f71a96218456685930c22133461542cf80160b3a16bc8bf06d2020c1fc800b12de0b3e525804f118211fa165c25304ae1a44119879305931a4c162ca55057f01644e442ad86961e42151c38d0426061424e80e8847f08fc041429b8036004400c847e85331e0c21087df052f1ef4149c8f904f22722119c69304662942148ca4b0b6e2952121c2430105037e14885d901bd0a4666d85dd12e1049e09385c0851f19ec0a981b3024e0e6a030c74b00c103763ac80dd051b0c6c4e441319a4a0c941f88d4b0efa1b4469c86bb078a1b8a06ec9d1051a270c1f887590eee1de4342856104fe250409885f101ba14344e4857b0d161a3c34985ff0bf627544c189db00aa188c21087d50f16050411e80f9112503764e780dd16ca17fa098c9d10eee04c40c2868b139104c63bc827f128215843bb868513a22e144e4868b0d1e15d434989d5139e260c28686230262224a146c7590eee1de41468b19139d0a363a68285989e275213fc581139109963cd86830f99098664d808284bf1a940d9842484a3176c5ba424f867a020a112c3fd010508662de8d18840b024c0f981cd0ce507fe33e88b883eb16f40f18b28839307244ef41f1858e0b1418880e283d3161458741db83b607a436141d7933e265c49e8961103a26520e8c1f103fd073e0128c808393001450d415782aa37040ab41c7804a0dea0e1c3b9139d06d600289d0832b1f740b8417784ce0a6a04bc771012d05c602c89c2810b0ee44e14083810a020c4d841638a1a0614586415d8a1a161429f40c9883a2ba2041c083134900063ac841506a621d4568838110ee2b7c197878907ba00041db87a70f5206d406482e50b2a1334388415980ce00a20a6c6fd01fa1b820a3c2250f99021604289ac828b07243d041438c7e0d843a341098e62207a042c10901090466381814a821315ec0a185d30b922c7408481191379050e0a180830212376a0a1c581127e15ac4d985610d0a1a4c347868b130226dc0c2874d00aa2edc582885f026317b43808274823315ac4d9850d0b0224fc2bd85610c4218a434c811b16761a14349868f130226dc1a286c50e261a2c10941098af6189a05cc3570705025e1ae8e0a810726b44d187050105021655d89a28107268c4c08025010624fc054831b1359020e4d189ad004a155a02bc15300ad01862f1871880af015c21540458b0a2c5a017ca4904fe14fa013c02713aa02a43ab81eb1391009e01383a900c201a4122802f139e162c080862314e6056c022850f0a62174c2eb820500221b3404140618c92018408a8119045e025a030c061010a192401383a904ee08bc01c889306be02e42c5874d01f2144459f81550a7e05140fd81f50b9205f205cc9cf00c6163c12840858f72192401383a9025601ac0e1858b139e018c10c822f007205da030c0270752276c3b5806104c2224c1af811516d21acc1ce806b040a05dc0c084ff068a194c05c8085018102e6324822f068a1b4c3d74061804e0ea44ed876b068e224c1ae81d1047a18fc6cd86b3032a136c035820500c20b2435584b7005e273c2c5855301722362013c0a90a8e009c24e89c90ec216fa05cc53502b5025e1d48345007216c44494027804e04641d480b9014201ac04b854a817302a405c89db0ad21d5c0138119022a2ab40548547021201a424e89c9112612bc073410984ca0ea41a282a2817302a42a382d9012f275405485690eae2d82030c119022a0ea40358291059e224a017c0a90a8e12744e48bf30b7d009e0548027005e1472022c495048a0112013c027015206cc017c7611391009e1d48027005e11344ed806111260424253406187520d1c0578152805f00bc013800307520184449835f068e1d443b580dd01f22cfc0e380a108a204c423b406187520744253876b0212276a017c0270152151c1d4802f07b20ab423184450e46028403587f902b203fc2c6402f80060ea4095802f0886113418983db0272276c5b5874900c2224c30b835f068e1cdc39980d90cde05c42ef86cf1b8d01861ae81d104762552017c003075204ac03080b9027200bc449835d03a208ec39a87370e66221404b81430ed621a20a1c6950142276c0e381cf0e9219bc2d68b74805f0ea41a38737005d02e60c083a9009e11140bb80a080c302a42a383a90256239c4b289c1050a1fb4263844500c2224c050806b026211dc10c4027875201a401380b9028e09040a1884b0142239c22289c0828f0ea41ec82ad08c6212a05cc0950522212c1564027875202a4013869509f6151c2c6875709f61584034810102a22ab405c4027875213ec03480a90a8e009c06e810102a20b9c66282a28153057408e8771015201440d983a903a22d3423f8179091503764e7806313b502a60ae81470b0e15840548abb139d02a60af8a5b1392057c06e8a5b02ba02a40a3858700c604743b881630abe05341d489db0f96075c0d981330e8628420ebc7550b2d058e0ae87450752284405781b2828f0ea40ae8771023a07440a38163180a)) (q (ReplayFast.packedGroup 6 0x32642c385e905a2004424885e11065004e0fb872303f607b40fc80fd0e7e1d0c26082c1033a1ad40e4820d0e3e10ac216831700260d6c26087390e62183c13284438c0e15bc21ec4330eee33547008571063d10ce0128cd0885b1ce43a1870901c510ae39c874304ce05e407143b785f201e4173420d8e460b0439f8743033a1b1c35a41c9839202cc3e787310e460b040fb81c901661a0c00980fd03f607b42608739033a0994303856f0e7e1d0c35a81f906b60832173c241076d083626083390e3e0b9c1068adb152908363b180dd04aa21f20e4c72305821cfc3a1819d0d6a13040fd81f902561d6c0e4871f005208320e4c4c103da07ec3dc860b0e460b0439f8743033a1ad40fc81d306b61ce402886890d8e1adc26083390e3e072405382e7000a349c543419d8dde1c8a009c19d00250ed637d8264863f26144c784331335059e1da816683d704540ab41d58ac214fc2d785d70f52184c572413187e6218c5688adf10ea0c7c23087d903aa04c2051c0590c9202cc28c8159004a16cc0518a23072a2d544778b110f820b7c0f58a1281e303c43c2441183f62c7a166c38b059a2ad21a3c06908fd0cf64c78aef13c90b8615e8b1e85af16bc2de8b590a790b362eb804f05f20b5c38c87ef020601e41e2853d03a2010c166415f860e2c7a059c0b3068d052e1f4819481c31a4c41c40b3816613844d040b38166038453f40b393b600943bb842d152e1a6c3a680b314ae03e4080868b10d608f413182750e1a052a070c42b14ad02ce070861f144a104454e89db004a057c3bc85610eee10b454b869b148624dc3a68a570d1615ac0598055071e2a245068bb70a1a06140ae8541082a17241708621086a1e2c36282130d6a2e1419e44338d1e2f42216c15f06e6306c6ed441180b2276a0c3c5710501057e208895f030e057a208c15f09c226844fb89db004a0dec05442a98b7e0aa426b43478822257a0afc9db004a057c49787788637175c58f415f89c226844fb89db02be009418d8a5685570d1c08685e3055510ae0b589da884b0eac4c143e787ce2342211c7b10f8610763288b3a8613161436d42ed844a1d3466f82b706c210d430a830905d90dbe264848d0d62220445185c707e2352a1a9cacd0f061ef43ea85930e410cb6119837684070eac19a836f04061c2c15a817700d20d4a169c32d06b60b4a125c57f0495105e2808712830f15fc0c341bb837617da208c41113b5105612d82670aed104660f8aba872f107c20e834b0f0e12ac22c40e98dca03a2130c4570696190a044c23304c21974426803f011104d60b9813505f2013c1cb84bc881f0d9c19c82bb05dd019e4ae806714f9103647d890b1222000c480440b950e1e0c54442b98c8a0ae435a43138d362e3a186c7ef1b3d0b36189830d05c9059e0c782828107059c04141ff83fe020a048c091010507c616681f088131b7c04144078dee020a09ac135010501fe03f80828803230404142838506020a0f7c1ef01050ff63a0808287cb10340414295852a020a1f0c2cd0b490f7e16686ac87bb138c04143db893e020a1eccbc301050a26144808287af104404143c9882e020a005c00b01050f163c0808287470e8c04142f185e2020a09bc13701050ede5be8082876b141404143b389ce020a1d8c62d01050df61be80828743108c041439d971a020a1cdc71701050e663928082872f12c40414327864e020a1cac2cd16b90e4e7048082871f1534041404f809e020a1c2ca5f01050e0e36b80828703320c04143799aae020a1bac6eb01050dbe5188082865b0cb40414007800e020a163c2cd058d0d9e33e808286af311c041435389ba020a03ac07501050ace159808285770aec04142b98572020a03cc07901050ade15b8082868f102c0414335866a020a124c2cd04910cf6166867885e70bcc04142ef85de020a03ec07d01050bb6176808285eb0bd4041433b9556020a19cc6c901050cde36c808284830904041423b8476020a123c24701050cae19b808286230ce404143098676020a183c40701050be6200808285e3191444242598b0a096208dc10300f637d2085c10b02361a041588c0a83e70eac04e81f30df10bae2c382ea856b0ad404142eb8a1a347c5828a4908f90b9e56d89f085cb0bac04142df93be02a44c442d785ae020a16cc27f12810b5e2eb84d281d3094c07442cf95a20cbc593863685971fbc1af8746835b01644a0412f81a2251a000c353082a0f743c4800108c21574056812f076a06b417c8786825f1d64436832f10ca238c09740d1976603444a083b90d162532155c6dd01050aa6286849c84af043425042338daa020a0f3c77f1766276c3bc87550eb226fc4e4868f0d2627544c1805503cd078601389be82cf1a6c5c340cb800a15ec213835307ca1d4c3c48cb50ef6238c476868b065e2c9c45982a9076a0edc0db85f30f7a0c0c15586ff0bf212ec46388c5119e18e444b86d1100207840b380cb100502ae66a825700aa094c3428527046602ac2a38693093a295c07480050dca0a5c14cc61f14250a5e3c1875908420a5a119c0ab0d262954002858e81bf172c06f40ab8d263354162825304ae1a4c348823314ae1d640558299149902ae055827b8d262932055c2570d26094c02a82cb04f61a140c280ab01c6284c4a6825b0e160b3c42a89c90696) (ReplayFast.packedGroup 6 0xd240388a7d16ca01ce0c080de80e316bc1fb819b10c208ac4ca40658e8a25b410d807b002100ee07e8013003e01cc059809500761adc032835906b604d40c3801301fa0fdc56688ef16220fdc1a4877706d21de4342856102b601a412a8c7c80cb00ec35b80fd0026061c00f802900e602cc04a807106b61cc41a4806507ee14b456688ef16220da4111861f075a0c4c50f406580e200a4094403b812a01c403280fd0026061c00f802900e602cc39f873106921d0c35a83bd078e1fa40cf803b007a199405181298c3e270a051c52d033629e204ac0710052187c511407180ca0d6c07e8013030e007c03980b3026a130425b873f06921d0c2f3860f07fe068c1e386b50d8a01c44ec8a7d01462a52038cb65139e14b453c406586c2061c16380fd0026007c014807306b602541ff806503da1aa4094814d137d01961ff84c1096e03f4032807103fa179c314861b08de03020a6c1df061e13ac212847082530d6c009801f005203f4039809507fe37443f582130c3e13ac52d8994812b270c5118a190c1e066c3838abb0ac20072039c73f0e7207ec37687cc80530d843a28731025601cc12d80950052068204ac0730252172c2ed801108ae0d6c0c38095041a1cc43a2836104b60d240a681a18c4e02ca0a6c457072a018c1608245062504a6398874506c201cc12d801f002603f43a1812b12da086c03d803b007a0044094874512da086c03d801100e21ce401480b30dda099204ac7310e8a0d84039825b002603f40958405029a12242ee85cd00222f7401480b280e7004c07e8073012a178c0b8c833007a086a04ac07306b60254059813500b22e5204ac7cf00e7115c0c3835b041a01cc0128ac280e70d6c22b8187041a0e5400f801301fa0d843a280310166373c0028257084201cc2c38623182a0512039c0b30e8a1cc42058a8703aa2eca018c2d10e7e1ce40fd87cd0e021c1c376801100f6198200fc187002603f41b1836106b61d1439883490e86087422b8095041a007c12d8073007a00c441985af02e101ce398874506c2007c12d80fd002602541ad821d08ae061c1068349043616bc2cd85e1002201cc0b8c52104de29520a2c31714a901ce1b1835b0e621d0c24a807302531b143324073848a00d41d68128806303f4018401f86b6087422b8187012a08340a2801f030205c403981a1004a296c2ff85070ef1068622b8395069229f45168a790fc208d457d86bf0c0a1a3c32c8ab911d2189c17f836e80e70d6c0c38095043a115c106814502e2004c07e83630e621d0c018807282e327ac55d8a5b0aca17fc4f640738e7e1d0c0b881a9033e166c1e3807282e31cfc3a183bf077a06842cd80738e3e05c424980730ffd05c6398874317261972018c031007600f409486630d360eb20a2c09506b6087422b8187041a0e542f8801301fa0d843a2873106921d0c09580b3028a0efc12b802900c60b04122869b00d205c41898663002200f42cd81a084af115c1ca80fd0e8a1cc412d8dcf0842001412b8a55150e0ee42c3868f0c462a5212bc7450e6205043ea41458166115c1ca825701fa096c0a287e9033e166c01e8d710a5d095e07e812b0052018c16082450d3601a40b883130cc6004401e833e812b087422b801301fa0d8c1ad873f0e8604ac202814d0912004404a8129075a1b1c25687cf016600a434d8c54812b004c0a680fd080a1224008803700ca00c40d4819f00ee17740a280950141087610e82570c3d07b61ff81ed086d095e12b85710831095e1ad836301fa004c10e8257063e260c21983238f2a272218fc187032a03f410e831f004a0d6c1b180fd0026095c4cf879514a90c7e55d85610af6292c18bc7450692042431185af04df18145284257875601a4094421d86c2270c012821d0e8a1cc412b825b8bae162c38c4257943205466268aba8253056c0a88551025109563988743006a325a10dc1a9077e06820fdc683077607b61e08da2833b270c7018a22826b00943af89be812b12dc04a83c70b421cfc39c87310e861bec1da81350d6a1fd43d981970bcd061e17c807901fa004c0d4819f0b420f1c03b814f814e07fa09ac0950c420ed2053c3e504820b92009c723014e0edc09a80a700261c8c0fd81f901fa0d6c3a28731029e061c0ce89f1188a32845418a790b0e32620cec35b033a2d244fa419d86b60954106418784b610aa0a7c1ed03f604d41ad81f90026029c10680fd00d209140b88011004a1c8c39c8415068a1a6c02885b11826053c289821a82e301ec1374135832a1cc420280130712095c0c340a781fa029c09a81710bc6377c0c34171814e04d40b881878f9e06720b8c0a7080a0d6c00981fb01fa1cfc398874306a200442e88173034e00ec01e86630d0a0ee40c389ce826b029c0fc8170814f07e4272801303f607b40fc81d301fa0d6c1a48135062e029c6ef85e10b9e004218bc2f900f20e62053c0a7041a0c5c4c28ca113290c5e5a98afc858327ac4ca84210dd108364df80dd13b104d60ce81fb03ee004c391835b0e721bd413281350b3600442f0843c826b06741ad81fb06c21d143988349041a04d421e80a703a61c642b0831f0646119443b8ab115fa079a106c739033a07dc39186f504ca07b40fd80fd06b61cc422141c985f20ad40ff419d802607ec0f680fd0e8a1cc409580b30052)))) (q (q (q (ReplayFast.packedGroup 6 0x89456380db0d0a00bc01b8a5100420cf410183ab068210da01bc74d072614fc39385c90b4200144828a4c80671a14019874d0c46125459a40338d0a294419e834307560242017c07f00420f22014c9c907aa0fe41f18b1f13fa07e402780290632292c14a8857164201e403b84fd00220aec0a7401d8a92293200bc00f129a15c4103800a801f04ac2bf8403124a1434007801714aa00742d785c90bae1c9c58f802f142604a405982d901ca0fe42518cb513fa23bc3ce8b1109960dac4f283490ee205c2017c02f006e02ca017c57f080604ac492801714aa00742d7800f0b921c9c2eb8b1f006600bc02289e480670fcc286812b006602cc65a802f11de27945628771177e27f41ad8bc880671d3428687690bfe1f6c12c87970f1e014406b8146805f0fcc2108cb515c21f6200ec12b003a0b62010c0ef167500762bf801714aa04ac00e894b004202cc14c83ed0f8d0086095801d1296005c52a800f124a100c286857f02521da42ff87db04b2284c0288021098a1c9c3cb814708260b641f68086803b15fc0d0812b05b2005c52a87b9003a04ac49284030a1a15fc2b0802f14a21d3431f80970a76046c21a89fd10860ee455c868511d21f0c33a86b71752263a017c01714aa1ee400e835d025624943b8800f080614342bf85610c9203b4395802f03d201441348675167605c44c78685030e1c9a00ec12b124a1dc400b8a55001e100c00e874d00661c9c01b8159016500de2bf86268067100c2b0801d006614f43a6800f093200dc021848502560b64528872b124a14342bf85fb0b5a1a640e2801714aa15fc31380b3011e0d9c33a8b3b131e1a14323829e806704ac201874d14a2249400b8a550a1a15fc2b0802f0d320c240918857007e00cc31380b30cea2cec4c786850c8e0d1414f40458ee20562017c12b08061d344928771002e2954007857f0bfe17ec05981590e4d007609589250ee2003c201850d0afe1584076815d149214ec38c87f110ae0b640178b1f061201142ff85fb00a202cc393867700ae04cc4fe81dd1425005e007812b124a100c286857f0ac217543a580ed02ba292429d810d002e27943b886f1012e19dc17485fb019d005e2bf8403025624942b0800f0baa1d2c07680170a1a29240ae801d05d2033416c86990bfe17ec059872717ba16e41ea87c7142500762ea874b02ba04ac1504017821a100c3a5812b124a14342bf856100c20aac16c81950296025c4a587c71939003e2bf8105028a284c00b8561080604ac492850d0afe053452885d3144e246c0078b2105b20fb427c801d0c4e307c0e981d101161f1c03e833713ca137c3b886f1061207a423f805103b2013c13582b313fa08841118272801f15fc313814514262c7c1f9812b124a100c2868561002e1a642bf85d3016613e400e81c1041202fc05b8125066e137c24882d9005e1f1c0ee872913ca27f40f48309001e11fa092c561080604ac492850d0afe053452881451426289c48d808b05b1005e2bf8017020b163c52a401782560b642bf812b124a17fc05987830ea618042f88561080614340a68a510ba6289c48d83ed01161f1c0cb8367066e27944fe84f9001e005c5a287130dca1eec47a8adf083a12e200bc08b066e1e0c3a980170f761b945a28712802f0fb425a88f911ea2c4456f877306e22c7c06d8b21050612ca007c91b0ac2100c2bf814d14a2289c09582d90116174c25a8017001e0d7415b804f163e04140bd81250a7a0f4c1ce841304462dba0cbc7830ea630fc1a68b27065105363a6814c830f29444a6850d0ee2289c48d8561096a17242fd85ad0c3e03b42ac8309038a284c16e82d9068a022c050838509fe126425e801d0a7a11541444171922e05663dc86751676263c077811e824b25342bf8561148223242d785c90bae1c9c0928b1e828b15fc30f41338b0215fc2dc8a55025202cc0998144829b174c5dd4145825616042018051028a170c2da869d03021e0c2868a270ea61584395879d13fa0b640178c250d3221542f88b27090d04ce2c081290cea263c4778b11025604cc16c8c2501ca27f4563830513c905160998cb4824b1e744fe83e711de2c4461282d881af072c1c880d7024904ce1fc82d8825315fc2dd411b81b6039418d815c81bf0b640f3409f85b22eca04ac5ed0cd201ee0c2849c80e3287c0ac8a7880cb33544cd403b99aa263c347899a803f007c3ae40318fca15d4393401f8d1e1c9a009c36306c2004c398801f11261d1412d888b157615d442b402988ae066c0f78006803f0d8c1b080131126009423e87450e62007c44583191686150200fc36100260d8c52d8892802700a40ca818701fa004c00f802900761cc43a2836104b600c41ff835b086605c42d781ed0fd601940cf80710a6e375c0a289c880e315040cb856100e200144df89f518d62612038ca8713a231ac4cb406581fa004c00f802900761cc43a2836104b600c41ff81ed0fd61ce41ad843302e20b4408d80110e8600f40cc8541079e15842c386af013e127409982c30ee900c60188a1301e602ca01dc029003e004c07e803b00ca01c40f6819c80e3007c03880fd002600ec03280290fae0672038c0fd0026007c01d806500520d6c0ce83ff0fd601c403d85cb04a101ee05989cf026a2d92038c35b016604d407e8013003e00ec0328029030e) (ReplayFast.packedGroup 6 0x336a039c111019201ca033c05b0086115c1c583eb163e0fb41f483d500ce0444066807280cf004c0278321031e0d5c1be8cdb02da01f40e480a080b7115c1c583eb163e010c00983ed07d2013c1ea84b709820aec1d0832702da22b403c814e80870fac58f83e908ae0e2c02783ed07aa019c28c80d301ae22b403c8087008627a415d80bf013a024c0b6805b079e067c3418a06817f0fa422b838b07da019c28c83eb008627a415d8b1f07aa013c06980d7115a01e427e814e80870fa41f58b1f08ae0e2c02783ed07aa019c06980d7115a01e40d38043009e034c06b88ad010e0f1c1e180d080870fac58f83e908ae0e2c02783ed07aa019c06980d7115a0f1406c80bf00f2010c17240d9809e019c06980d7115a01e40d383c5037e13f405082b505ce07fa043c72b0905010e1f683eb163e0fa422b838b009e019c06983d501ae22b412082470086021c10f404387aa0fac58f845707160fb41f4804f00ce034c06b88ad00f213f428680d9078a069c0df80e50a86010c248840f0021039602780d307aa035c4568079034e0f1427e87310e56101c1c1833b01a103661f4845707160fb4033851907d627a415d821f163e175c1ea804f01a6035c45680d90482110412589ba81b301e419c82f281af0d8c0b340d3820603ec45640d1826e0f6417140cf8e9a12dc252404d802a18f410980e28097012c02686a31215033652d801c819300742b880c9004a079a064cb65003903165e6837f05f6076a05bc13d05dd02d617c8b1e803b273c012801d0166292c6eb8626815729e44e78333077102461b8834f06d100e61888179012100763e980ab17121f2406881c30f7200744ca89cf0c9202ac5168923015a27ac1d4803908260104093403981561e0c3dc801d132a248c51686490d0a273c05689eb016a2b141d4803908be0c742d8888b022a010419840b587521d4c47c8041051d02b63c1875308421de401588ef11f212e43d487bd0faa13341a9869f0b2602b430881310b8902b63c1875308421ef41a58b5b019219b4075402b88422b145888867175611845638d490d022d6c05680c5005606bc17d820f0b5502ae4e7805914f9025e55d800f8b02003a045c8090f4d021e54a899f150e1a442cc407f8bfe02ca03bc7d701650186287858b0b9214fa02ec1a9163d015e090850d0b52168c06c85390db5008616d84171a11007601086931426034c0108693003a284a01bc32d06ee0fdc58540338af20a1a00ec0b3176619d400e894c805f1b1439340218d261a4452882c9016600bc3a9805701661e0c34680550066054c01785470ea61a4c342874d093a00dc073809b0c1a1b9425287270a1e01744fe841b0f7a1e4c0a080d10202008202ec35b17dd00ce34989e5005e001401980458d260412019c0b3008a1a44349803280af2cdc66c403388421d4c513803713920d2c13c86e911de00ca022c4210d260a4a019c353196900be348869314a202cc3468033005209ec3498685005e14340598045058a1d3421087530f061f1401b8b1f1aea2ecc06880ff028207543ea40458e9a146402a8185016609dc2c7858514aa00dc14b86e50f262ecc07185831142211402286710d6e1f8c3f382f71a110116210832d1392088c3048d48805f1a4c66c80631732163c01740338d2600cc526403f8b9e2c7a019c693057e1a443498a51016600cc34686930d0a295401f89c90e9a015413b821113fa0d6c10b872d094a1e7c393403f80aa00dc3a680b304660cb411f89c90a36100411186f10e5a10d44fe834d10c21e4c2d782eb129900de05a89c880671a4c66c8063005f2acc52a40298d262792010c0f910ad007613b85611676005c66a868d13ca3224525801d149a15a430f401d8e9a0e9c02a81530a1a1cbc08e86230d32129c69e864f0b46081412e817d1209005e4e48b3b0f06003c4a680250ac20d2c00b83f7003a263c1d5802111c623bc568832f164e2c4456380db0052292c08385710aca2c7c103802f149a05544fe83ff021500a6007894d06960fdc01088ef16220da41118ac701b6238c568852d14a22cec34280250ac200a4279874d07560d0c5c782a5053a1c9c51e85c90a1e166c09f80050d322932014c74d02ca2d043c54021801e25341d5852d14a20fdc59d86850ac232d456685af0d6e0d0c2d880210e9a2c140d5885680431e8c148861e803b27241a5852d14a20fdc34287830f460094007894d144e09dc34680ab18f608ac42a8ab910c22b4459388e90b5e1eac351837f159a352c4fe81b90d6e1b0400e8a4b052215941aa401d80aa27240128a270ac21d345398b050fce146c10b86a710ae123c1f083610b221cb400e8486802f272459d8685001e25342b08029002e292c0108ab911d232d456685af0d6e00dc0198cd50d1a1d345398b050fce08fc42b4037840e07e41704033801e25344c783ab0ac22cec00b8a4b00422ae4474885515a2187c15e8005163e2934183810b1a7900be213805d0f5606dc1818533055e1524336849a80430d2c1b48223158e036c3428a27123600844fe80090b5e059401782cf11c500be56684230d6e211c528402186960da4111802f004208cc176402186e6294401083d7067900be112894d06e60d2c1b4822300662b1c06d8857005e07e414a402f929a0dcc1a58369044600cc42b83630fde)) (q (ReplayFast.packedGroup 6 0x241c05c86b70d721af438984f10ef21584513805f11de23b456282d5116628ac1b6846508260bf4058405f8b7a1d643bc856907e634ec0c886e300be209c45380a5116e08642fb81bb06da107c59640a587e634ec26881e30b7a2b1416a8a2b06da119422c80a5031a0624063816881731d641f980e501d623bc4768ac505aa22cc515836d0ef2104c17e856101631e1c1f981e30b7a042c05880a5043206342f880db016623240cc4011821200941f985bd0d0e0264347868506e60d2c00886b70d721af43288713012613c442a885d15721de456888b310f223a42b4804b06da34ec51380c48023134448780ed06e60264085827701ca03ac47188ef11da289c5688ac51166012c5158413072e02cc058819c80031a1c13b80b9120e07844e280010022270409e803f07922dd205cc68f0d0e1a1407a865102120c4404c80f50d6e1c4c27886bd0d72004c012851906e60d2c05c80931a76215442e8ab915a222cc43c804b06da071c51381830186031602f871d114e031426a40f581ea042601281c70ef202a46e640f580260c4405c8c190f5a030e2d780250ef2158408489fc80b7009402d848516860b5a05cc3730026009428c88e311de2b44588804b158e024c1118237045202e451380f48173042c04c85ed018602e41298173068e0a7a0dcc3b912820ee40dc40eb8b7a0fcc3d6401196b2270405a80eb0022061a062c45b018906e641c81e0833b17c410c4109816a2d6408480ea8243068403889c30a56284a075c12101d505060a0812300e105060d080710b6615f2090c1410241064e0e789e48247260c100898e818308c40604121816a048409180a081d7048409180eb00b901c64ea819300e104ce43c88e90c3a28ac192845880e304cc528807119ca275404b8959015215ac5d9407193e2339430f89d5033a2a5451b892d143e01c428c81a3802602b41dc40478636162c5ac8046833b163c0c989d4826727540128c41133504c662280a8814f0d84053407d827a01f402e412181da0484099412381da048c0984133816a04cc1e640eb80ea0282032c573004a1f4404680130eee1de43c186850ac2019434780eb0546293432381850a1a27941a58421161a0ca2075c02500ca1de42b087770a8e311434786850fa2084c25b849d0546183412986470e521cdc4f28d0d01d60c740174065804a02343bb87d10a32004c4968a37015a27c4043806483371d4c14689d0829b18f411f840105960dd2081c7570eb202a44fa40ef81de257203cc09704fe079a008c07902061d14398824106220bd417288f306720f1c008803f0299061e1b183611125052e0e78a5481fb01e407e805c82630ad41e540ef812e276206ecba700b902363a9807b18962a5203dc75300b2061a023c1650bca017201dc131029500c63a9823d133e01143bb402f803618a4389402b82f21efc03d838c8037067400d81a10b1e212454a808d14a9006e0ce81a109b22cec00d802b0d8a00ea015c7270d2630ea00dc61f0035007e00b89e4803713640ce81a10d6e16bc3c187a5167600bc018831b11de006c00f8339010e0fec0238a13144e246c01589e4808f1a3c50f892d146e27c4015c02b01b9006e0d086b70b5e2ecc007812f09b206743c187a5167600bc018831b11de08cc362871f00ce0fec00d801916462dfc023847300562dd2017c0ef0d1600ba051c4a9131100c626c81a1033a2ecc59d81a308ae00c4362833901de0a14051819b04c2021c70041a380e615d450987270d8a1f420cec1a10b1e17240a281a30c3e06720dbc3f3003906be0d28bb28357013c4a941a994961724393407f80fe03ec0f441a78eaa03bc3bb41a5880633a20d1c7d1003a0fbc119419f82f206cc14e419982161cec08380ff0536026a0cbc9e5137e08044f8419583b219320c9c52114a1063e1d283430c75061e1428776830315ec0f3417d8ea613b20bdc58f144505ce04c87be829f01d40a741718b162d6418d853e82df0ae411382f082db2d642b7411b8246046c1384167807e2d020b2cb59063614f209bcaed0995029e05a82b7014e04dc1e841278ab60734093415d830217aa0acc19f163d053e0d28b1e829b069c58f414b83462c7a0a3c5db163d05162e58b1e80eb01d458f407980f22c7a07ec0fd163d040e0818b1e828307dc58f413f83f22c7a07bc0f7163d01f603e8b1e827b178458f413782e62c7a099c16d163d04c60b78b1e82531ee430741278f72182a029c7b900a502ce3e680b2824b16ec0594123889202ca090c44b0165047e30180b281330264059411b888e02ca088c7cf0165042e0c980b2820f1e6405940ff8f2e02ca07dc769016503b63cd80b281d7004c210889f107d015e1af805681cb0fcc0fa405b80261962006c00d00b502263a6808881b30e5416640d780ce097a069c015042d0346288839a819b1e0c3de40c187ee1f8205fc79f15a9029e1b083fc80830104161409d8e9a1a9a049c0131a9101b6001806c810708cc041408782a6047a031c28b05b50076031801c80e7007450c4067815216fc2a3849c80b703e40f5404f801e2eca021c0c90b1d004e02c83eb163e0fb41f483d508ae0e2c02780430642004c02d8067010e024c039837c8127013c0b7816d115a028403c82b5014d021e027832100ea01ac1ab81f70656067c0608173099e) (ReplayFast.packedGroup 6 0x3d615480008113022400040f1848e0002077c2430001020e041800081d7100400040e987020002073c23f000103961c7800081c3050c00040df821a000206ec67b0001035e3c5800081ab001c11740d38fce0002068c0d3000103365d1800081971a9400040c78b7e0002011c0230001015602a8000818b09d40004015802a0002061c3a3000103061bb8000817317f400040b187660002055c3b1000102865398000813f0344000409d96f60002048cae70001023e3118000811b130c0004087875e0002040cbb7000101f60038b3880f7198c0004075847a0002038c245000101ae247800080cb196c000405d892a000202dc65d0001012632f8000807318fc000403584660002013c74d0001002600480351386037c01380490002054c02a874d002a033c04c80390602026c07180b1093a143408e85870c46055c1c3872c8093270c01380479306195c4e44035801200d403b80010e9a00340cd40198002054c02a874d002a033c119865d093a10042fe86f10c1a03e408a8b3f0b52006201ac09f00ed00460008153074a035a004c9d9002225042198009041a272401a80010e9a0e3a01fc18113910086000810b00aa1d3400a823301320cb4067802101c500d62178982801301dc01a89bf0012260c07089c88013187c0038001139205844838055000a27442868185007e16f406589c1019e002201fc001030a161c1d58b59027e07cc0aa86f90562045c13384308073041c07f8b74806b10cc4df803513060c8c30f4035800201543a68161176e090c1ee833507b60eac204826d054a099c131806b0e160284058847d022605540308587036900ce0008015171d00b612982a2802309fc140400b800201543a68585013a1cb2004c0010e9a2edc0c38bc90e8e1e7c5ba40078c920006008800700021d4c038800908ae02340de83f303c616f40978c0d0e3623b4459800b005a02a421f898e805b065c000808d00121f14003401180e2039405c8011012201c400080070b66000c3a9805a801b000c1d38587023a0034253825c80230044214402b81e6284a008c7dd000e00040088dce803f2ecc079801e8023001c000875300e21c6c0008a55002e2eca005c0070c320002004c00100f600240008129000d00260048001000e1d4c038871b144d002600080091a5e001a004c1a70012054c016815f0072002c063893d066a0e940d98049033e021c0bc818f006a08ec019856d0d2e11ac455839f01aa053a005c02d02be04fc1d3800316b20b4c127847108721a5c21d807500ba056401f8be102fe129c126837880131f74003800100e204d4004871b123500260008135181e031c22b864300722d6409f800b000e0014015800903ae2a1c1d58010805700e45ac813f130610944e880118b0e143437c82dd002100260038005007201c4004852b14990026016813f02be2d6403e80070002161c286818501ba16bc01f808100120a6c1e48213130e00ac1d582670df100e60478006806704f401f814880170194003c039000e187c039400780e20314000804700721f4430f89c31312002c3a9802d1696001c2088cb9025d002e00580390155002e01c800b035e0002005c033008e0304103802d00160a12023c07101821a3c08240338066000401c87d100e6031c4e1817b0f06082c5f582de8067000401c87d100e604bc4e1803302f500e60638071024600e407580c301ce011c000875300e203bc24e81a702f202440cb842106960ca45688b27107e03a406640ef8002011c2c5878300e2069c048819708420d2c0b18328808f0f541f9804681cf187c21440e581ca284a023c411008d00e607580a90a8e0ea4016858b06221274057817902a618940d9803904fa039c2b6839f02760c32075c61f0002013e027812e817301c405c894d01cb1a3c06040b9809e0002047c065139e01c42958a4a80cb15c403240818b3a049c2aa4053862a014a032cbb3000100b6048802d0102030c30f800100e208b403283f516aa23bc58886bf046a11745d9808f01e20dc43478561090a01cc06d853d0ba606a2040c0b9005a030c038823500020af44778b11117e1d4c3c1871b010235dc5d98dcd129a0dec054898e805b00b4048c001050a2cea016c00100e2030c3c1808101ca02440008bb3001e23ec016409180e200043c18081046a0fdc5aa88ef162222fc09580eb08ae1034016c0710d7e08d41fb800116aa23a445e847511de2c440478bb306e200b4292809081d701c41fb800116aa23bc5888235011e2ecc1b884850ac214940b2807281030fdc348808081cb00043a980c300e21c6c697894d000201c41fb8b5511d234bc35f8235117a11d44778b11117e1d4c0478b65176600b46228dcd012202a448040c780e203166f980008187023400040c19676000205cc9c9050a2f6a058c0f90202224a000c0770001016e38d898e8023161c365818b03e6056c15881770e150006090800102820684038811100b60042052c0df012e06b2008c0ef002203044a0405b8192017c02d80a5026227d2052c0c900be016c087883880b7042435f82350696016c302405f804e0832000c11103420004008c0970afe079a000c141034201c4000895d02061c6c52a4001824205040d08071019206e4347894d0d1e1a1c3428311000200440f083f303c6026418882770eb2))) (q (q (ReplayFast.packedGroup 6 0x2d6408080db0f46007400f8017131e289c48d810902662ae427740178006003c00c89c2802b00046a78009002a1e8c2bd801f0036263c000800f000615ec2b485610f46009c28c817501520144513891b149a3734286856f000e150407d801700d6144c0ae401f8006284a00ac561006a005400ec001001e014401a8561004e15a42bd807d149a263c044800501061a8423e401b8006003c00cc05f1305005e000800f00a2009c07d850d0b0e023c35081670a82043400b847c802b017467f80ea801f000400a875500321de40008051124a01fc00781a512a500665d98001001e05f44a640038006187a00bc07501ad000e001807680230b0c56e40038002000c00b40058072039c02440038022000c00240118fba004200bc75b0ca9005648f8008802300043ad801f12fe2952002c0010eb60012006c0bd0001002e00085711769000600b80010016016402189c280170034005801100ce000400b81a101921392006c00b0022019c00b8001001a00544ec81b713850036005801100ce005c000800d002b004c272400d800227644e18023003a00cc006841107aa00541e4803701fa00a444980f70075005e03b80110016187c000801b0ea6000c00089cf130613d44e44011805a06840008011005a002c064802b09c90046005802d024a00440128020802300444e489831bca0682008c153036605e4063801100da0e9424e87310de6032c04380ba801700642c7800a801b0fc400e400b802e0004005800d14fa05ac52a400d8002002c009800d0f0600bc039820b13bd0036006801780320682006c0310002003403980470026284c0e78988801b00c4000803f008a003400b81931309005e0d88abb039e005a022c54f132900fe01880468053000402a8028806f05140a38b74806300640d08001005e01cc018820d00260542018c00100e610cc0188c67006704e400e4031816a030a017c0190c3d00b600081af000206aa009c013003900a607380a70e56024200cc43316ca00044e780010031008e3a9800116ca01ca010c0010c69006e5cc80198a42292a006c14b133d002e00089cf137e324c4e440099576079a000c0010b1e000402c803e80030004005800d0216015404c801501361274004858700350036000800b0216009c02a8099002a033c01a80ff0602026c0cc80eb020e00b423f400b801a0004005810b0012009c02a8099002a033c04d80e3033212742c3850d0e5a06540f8836501f22e142a0811f01ae145c03286b4801703b40858009004e015404c80150136038c00580190a1e0384010811b0a1202ca005c0550136009c04085ed00161272006c001001a0682010c0270a1e02fc070808f09790036000802701ca0082005c8eb0e590006000800b001900660138055002a033c017400b804600242c5801902a6009c02a80150036127404d87010015008e62e810f0037005402a80cf0032054c00480271af204742868559011e193c2d180d705360924134804c8033019c004400d80020034004858b02a6009c00c80ff023a143407385590c420baa006c1290002187c0138009001a043a005c0c107be02e2000c00108f211ec4f08a3f0ea61e0c0058a0f0842006c4c581e51389006e51f878308f611e401389c50696004c5af808b10aa1adc04982230045002e08a8a3e8013029401480090036002c0d0402b8132037200dc01b1292025c4e2801b805606b404b802b0b1e00ac00d81ad0afe037c07a85448057006c013802b025e004449e8657129900b60a9802700aa016c016849c805f03441f080d6805b015c046401b803600a603c8948803700a4088801a8057025c0044029809e163c0278d2f0fba04ba00dc00103420024005c025000b247c3bc4001801201540138121009e00144fa8a2307721a14067800b008a267c040801b0446000404988ad10aa03e45688061107e00b466d401b8b160154013851901a6035c00d8061160a1fcc13181190129002e0798a54800b013c0048121004e00142c580d90056002c01780f9013a261401483b8805f009c030858b00aa009c00a80cf16fe0334151821300ba0854031889d005e2c12005c02b0f06015401389e5002a030401b801b01ae23bc0308bb31622036c2b5884306d627b44ee8349001500ae2c580270a320d2c274802b0062088c45f886110aa2ae42d78ad111d20284582804b159a001c35b80a3018a2252018c4e900aa009c06986b7159a23bc5888ac701b6018406b402b8696015401380f100620174015807b01a6018435b80db026e2b32015c58b00aa009c5ac8171063601843a2873d0fde027c03d80e902dd00166e7804f0012048401385190696001405883950056088c15688bf10c221542d78ad102da012c59d80ad143500ae02a8027006200ac5ac811700660232058c009069602c411180ef01ce13940098112816302c4015c7c50055013e0278121822a187c0048025054d03c6111858b004e039c07887ef02e20fe443085af160a11f429d40b180aa0484274807b804e01ec058808c82432d6408bc02718ba059a08ac01f0c3d044e01388610b5e0bac087ca9f176503863cf80e08063009c274807a800300c4000410d825a0002083c14d0001001e00381a2806f00dc00040cf819e0002056c00701590136026800080cf019c00041038626000207fc32d0001) (ReplayFast.packedGroup 3 0x260058007800a000c03940058002353c00e800f0002006400f80f902021d5401380050caa0004004802300021d54276801f0012146400a8a271236001c0d040059306006c06a8893006a001200cc0011a9e006400ec0090b1d006600087550caa000c000800f0012009c030858b02ea007400c822300ea01c400b83950fde14fc2d78021102e0052010c00100120d2c010802380de0412010c00910c2068200fc0030002007c3458084803b05d40078009004e01842c5810301ae023467f4019801e00242c58027011203bc081808c801300040048859058900560078001015e2792004c001002a00246a7800f0af6)) (q (ReplayFast.packedGroup 2 0x353400b400b800202bc0074003800a000c004820d001603240084007800e00340d84011800a004c0d0400b80060024106800302a2001a004c009001e00040208adc801300040088005006a05d4077831101560024005830b0e26068400280010472125c17784b700a5002e007800101de01a401e80b7053d) (ReplayFast.packedGroup 0 0x14000858f0192007a000c0090006002c00380010eaa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474453 : (runProg 6 (evenMask 217) (s2474453,get4 s2474453 0) p2474453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h100 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z800,Z4056,Z800,Z800⟩,Z1534,Z2415⟩,⟨⟨(R Z296 u69 69),Z3635,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z4140,Z989,Z989⟩,(R u101 (R u65 Z1703 65) 101),Z2645⟩,⟨⟨Z481,Z3899,Z481,Z481⟩,(R u7 Z1141 7),(R Z2059 u100 100),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z652,Z3980,Z652,Z652⟩,(R Z1364 u28 28),(R u60 Z2243 60),Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z4074,Z859,Z859⟩,Z1560,(R u128 Z2464 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3729,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1020,Z1819,(R u37 Z2706 37)⟩,⟨⟨Z535,Z3920,Z535,Z535⟩,Z1187,Z2128,(R u57 Z2925 57)⟩,⟨⟨Z700,Z3998,Z700,Z700⟩,Z1392,(R u101 Z2311 101),Z3155⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z902,Z4100,Z902,Z902⟩,Z1589,(R u121 Z2525 121)⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,Z1064,(R u101 Z1901 101),Z2773⟩,⟨⟨Z578,(R Z3942 u90 90),Z578,Z578⟩,Z1225,Z2167,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z736 71),(R Z4018 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1485,Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z159,Z3572,Z159,Z159⟩,⟨Z945,Z4118,Z945,Z945⟩,(R (R Z1629 u28 28) u64 64),Z2590⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,Z1109,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z605,Z3960,Z605,Z605⟩,(R u121 Z1279 121),Z2223,(R u57 Z3013 57)⟩,⟨⟨Z773,Z4036,Z773,Z773⟩,Z1506,Z2373,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z805,Z4060,Z805,Z805⟩,Z1542,Z2430⟩,⟨⟨(R u7 Z305 7),Z3666,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z996 u28 28),Z4146,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1726,Z2651⟩,⟨⟨(R Z491 u90 90),(R Z3904 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z676,Z3984,Z676,Z676⟩,Z1372,Z2256,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z4080 u100 100),Z873,Z873⟩,Z1568,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z340 7),Z3754,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1028,(R u37 Z1875 37),(R u101 Z2734 101)⟩,⟨⟨Z545,Z3925,Z545,Z545⟩,(R Z1205 u56 56),(R Z2140 u58 58),(R u121 Z2930 121)⟩,⟨⟨Z704,Z4002,Z704,Z704⟩,Z1428,(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z911 u90 90),(R Z4104 u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,Z1594,Z2541⟩,⟨⟨(R u1 Z398 1),Z3822,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1073 u69 69),(R u37 Z1910 37),(R u120 Z2783 120)⟩,⟨⟨Z584,Z3946,Z584,Z584⟩,Z1235,Z2177,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z746 71),(R (R Z4022 u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1494,Z2356,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z181,Z3589,Z181,Z181⟩,⟨Z952,Z4122,Z952,Z952⟩,(R u128 Z1641 128),Z2594⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,Z1121,(R u101 (R u71 Z1988 71) 101),(R Z2829 u56 56)⟩,⟨⟨(R Z625 u5 5),Z3964,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨⟨Z778,Z4040,Z778,Z778⟩,Z1511,Z2378,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4066,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1552 u90 90),Z2436⟩,⟨⟨(R u71 Z319 71),Z3690,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1001,Z4152,Z1001,Z1001⟩,Z1756,(R u60 Z2662 60)⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z680,Z3988,Z680,Z680⟩,Z1379,Z2276,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3473,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,Z4088,Z879,Z879⟩,Z1579,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z344 7),Z3759,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1049 u5 5),(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨Z559,Z3929,Z559,Z559⟩,Z1213,Z2148,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z713 7),Z4008,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2332,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z916 u90 90),(R Z4108 u100 100),(R Z916 u90 90),(R Z916 u90 90)⟩,Z1603,Z2554⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1083,(R u101 Z1934 101),(R u120 Z2790 120)⟩,⟨⟨Z593,Z3950,Z593,Z593⟩,(R u57 Z1245 57),Z2203,Z2999⟩,⟨⟨Z754,(R Z4026 u90 90),Z754,Z754⟩,Z1498,Z2365,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z284,Z3610,Z284,Z284⟩,⟨Z964,Z4130,Z964,Z964⟩,Z1653,Z2618⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,Z1126,Z2011,(R u120 Z2837 120)⟩,⟨⟨Z632,Z3970,Z632,Z632⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2235 60),(R u121 Z3041 121)⟩,⟨⟨Z788,Z4044,Z788,Z788⟩,Z1515,Z2382,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4070,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1556,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3710,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1012,Z4160,Z1012,Z1012⟩,(R Z1761 u100 100),(R u120 Z2680 120)⟩,⟨⟨Z525,Z3914,Z525,Z525⟩,(R u71 Z1174 71),Z2117,(R u57 Z2921 57)⟩,⟨⟨Z687,Z3992,Z687,Z687⟩,Z1388,(R u37 Z2294 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,Z4092,Z887,Z887⟩,Z1584,Z2511⟩,⟨⟨(R u71 Z365 71),Z3769,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R u101 Z1895 101),Z2758⟩,⟨⟨(R Z572 u28 28),Z3938,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u120 Z1221 120),Z2158,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z722 7),Z4012,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1472,Z2342,Z3211⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z938,Z4114,Z938,Z938⟩,Z1608,(R Z2566 u58 58)⟩,⟨⟨Z436,Z3841,Z436,Z436⟩,Z1103,(R u101 Z1939 101),(R u120 Z2795 120)⟩,⟨⟨Z597,Z3954,Z597,Z597⟩,(R u57 Z1253 57),Z2219,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z764,(R Z4032 u90 90),Z764,Z764⟩,Z1502,Z2369,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z290,Z3616,Z290,Z290⟩,⟨Z971,Z4134,Z971,Z971⟩,(R u37 (R u1 Z1677 1) 37),Z2641⟩,⟨⟨Z470,Z3886,Z470,Z470⟩,(R u7 Z1132 7),(R u120 Z2051 120),Z2845⟩,⟨⟨Z641,Z3974,Z641,Z641⟩,Z1358,(R u60 Z2239 60),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z796,Z4050,Z796,Z796⟩,Z1519,Z2408,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,Z4057,Z801,Z801⟩,Z1535,Z2420⟩,⟨⟨(R Z297 u69 69),Z3645,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z991 u28 28),Z4141,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 (R u65 Z1704 65) 101),Z2646⟩,⟨⟨Z484,Z3900,Z484,Z484⟩,(R u7 Z1145 7),Z2064,(R u120 Z2889 120)⟩,⟨⟨Z656,(R Z3981 u90 90),Z656,Z656⟩,(R Z1365 u28 28),Z2245,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4077,Z864,Z864⟩,Z1562,Z2465⟩,⟨⟨Z334,Z3745,Z334,Z334⟩,Z1021,Z1830,(R u37 Z2710 37)⟩,⟨⟨Z538,Z3921,Z538,Z538⟩,Z1193,Z2130,(R u57 Z2927 57)⟩,⟨⟨Z701,(R Z3999 u90 90),Z701,Z701⟩,Z1393,(R u101 Z2313 101),Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4101,Z903,Z903⟩,Z1590,(R u121 Z2529 121)⟩,⟨⟨Z387,Z3816,Z387,Z387⟩,Z1067,(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,(R u120 Z1226 120),Z2168,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z739 71),(R Z4019 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1487,Z2349,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z164,Z3574,Z164,Z164⟩,⟨Z947,Z4119,Z947,Z947⟩,(R (R Z1631 u28 28) u64 64),Z2591⟩,⟨⟨Z450,Z3873,Z450,Z450⟩,Z1112,(R u37 (R u7 Z1971 7) 37),Z2804⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,(R u121 Z1280 121),Z2224,(R u57 Z3014 57)⟩,⟨⟨Z774,Z4037,Z774,Z774⟩,Z1507,Z2374,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z4063,Z808,Z808⟩,Z1546,Z2432⟩,⟨⟨(R u7 Z306 7),Z3668,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,Z4147,Z997,Z997⟩,Z1728,(R u60 Z2655 60)⟩,⟨⟨Z493,Z3905,Z493,Z493⟩,(R u71 Z1161 71),Z2086,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z677,Z3985,Z677,Z677⟩,Z1373,Z2262,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z875,Z4083,Z875,Z875⟩,Z1569,(R u128 Z2478 128)⟩,⟨⟨(R u7 Z341 7),Z3755,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1032,(R u37 Z1882 37),(R u101 Z2736 101)⟩,⟨⟨Z546,Z3926,Z546,Z546⟩,Z1209,(R Z2141 u58 58),(R u121 Z2931 121)⟩,⟨⟨Z705,Z4004,Z705,Z705⟩,Z1437,(R u101 Z2322 101),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3530,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z912 u90 90),(R Z4105 u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,Z1595,Z2542⟩,⟨⟨(R u1 Z405 1),Z3823,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1075 u69 69),(R u37 Z1911 37),Z2784⟩,⟨⟨Z586,Z3947,Z586,Z586⟩,(R u57 Z1239 57),Z2191,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z748 71),(R Z4023 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1495,Z2359,Z3257⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,⟨Z956,Z4123,Z956,Z956⟩,(R u128 Z1642 128),Z2595⟩,⟨⟨Z456,Z3877,Z456,Z456⟩,Z1123,(R u101 (R u71 Z1997 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z626,Z3965,Z626,Z626⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2231 60),(R u121 Z3038 121)⟩,⟨⟨Z780,Z4041,Z780,Z780⟩,Z1512,Z2379,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4067 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1553,Z2442⟩,⟨⟨(R u71 Z320 71),Z3699,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1002,Z4153,Z1002,Z1002⟩,Z1757,(R u60 Z2667 60)⟩,⟨⟨Z520,Z3910,Z520,Z520⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u120 Z2908 120)⟩,⟨⟨Z682,Z3989,Z682,Z682⟩,Z1381,(R u37 Z2278 37),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,Z4089,Z881,Z881⟩,Z1580,(R u57 Z2493 57)⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,Z1050,(R u101 Z1890 101),(R u101 Z2746 101)⟩,⟨⟨(R Z569 u28 28),Z3930,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u120 Z1215 120),Z2150,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z714 7),Z4009,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1461,Z2335,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4109 u100 100),Z917,Z917⟩,Z1604,Z2557⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1089,(R u101 Z1936 101),(R u120 Z2791 120)⟩,⟨⟨Z594,Z3951,Z594,Z594⟩,(R u57 Z1248 57),Z2205,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z758,(R Z4027 u90 90),Z758,Z758⟩,Z1499,Z2366,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z966,Z4131,Z966,Z966⟩,Z1659,Z2626⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,Z1127,Z2022,(R u120 Z2839 120)⟩,⟨⟨Z635,Z3971,Z635,Z635⟩,Z1341,Z2236,(R u60 Z3060 60)⟩,⟨⟨Z790,Z4045,Z790,Z790⟩,Z1516,Z2385,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4071,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1557,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z328 71),Z3712,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1017,Z4161,Z1017,Z1017⟩,Z1787,(R u120 Z2686 120)⟩,⟨⟨Z526,(R Z3915 u100 100),Z526,Z526⟩,(R u71 Z1175 71),Z2118,(R u57 Z2922 57)⟩,⟨⟨Z691,Z3993,Z691,Z691⟩,Z1389,(R u101 Z2304 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z891,Z4093,Z891,Z891⟩,Z1585,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R u101 Z1896 101),Z2762⟩,⟨⟨Z574,Z3939,Z574,Z574⟩,Z1222,Z2164,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z723 7),Z4015,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1474,Z2343,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z152,Z3568,Z152,Z152⟩,⟨Z940,Z4115,Z940,Z940⟩,Z1614,Z2586⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,Z1105,(R u101 Z1940 101),Z2796⟩,⟨⟨Z598,Z3955,Z598,Z598⟩,(R u121 Z1274 121),Z2220,(R u57 Z3010 57)⟩,⟨⟨Z768,(R Z4033 u90 90),Z768,Z768⟩,Z1503,Z2370,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨Z291,Z3618,Z291,Z291⟩,⟨Z974,Z4135,Z974,Z974⟩,(R u37 (R u1 Z1678 1) 37),Z2642⟩,⟨⟨Z473,Z3895,Z473,Z473⟩,(R u7 Z1135 7),Z2052,Z2847⟩,⟨⟨(R Z647 u69 69),Z3975,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1361,(R u60 Z2240 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1520,Z2409,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,Z4058,Z802,Z802⟩,Z1536,Z2427⟩,⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z992 u28 28),Z4142,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1712,Z2647⟩,⟨⟨(R Z487 u90 90),Z3902,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z661,Z3982,Z661,Z661⟩,(R Z1366 u28 28),Z2250,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z866,Z4078,Z866,Z866⟩,Z1563,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z337 7),Z3746,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1022,Z1833,(R u37 Z2712 37)⟩,⟨⟨Z540,Z3922,Z540,Z540⟩,Z1196,Z2132,(R u57 Z2928 57)⟩,⟨⟨Z702,Z4000,Z702,Z702⟩,Z1425,(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z87,Z3515,Z87,Z87⟩,⟨Z906,Z4102,Z906,Z906⟩,Z1591,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z389 1),Z3820,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),Z1905,(R u120 Z2780 120)⟩,⟨⟨Z581,Z3944,Z581,Z581⟩,(R u120 Z1227 120),Z2169,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z742 71),(R Z4020 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1489,Z2351,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z178,Z3575,Z178,Z178⟩,⟨Z948,Z4120,Z948,Z948⟩,(R (R Z1632 u28 28) u64 64),Z2592⟩,⟨⟨Z452,Z3874,Z452,Z452⟩,Z1113,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨(R Z620 u5 5),(R Z3962 u90 90),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1282 u90 90),(R u60 Z2226 60),(R u57 Z3015 57)⟩,⟨⟨Z775,(R Z4038 u100 100),Z775,Z775⟩,Z1509,Z2375,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4064,Z811,Z811⟩,(R Z1547 u90 90),Z2433⟩,⟨⟨(R u7 Z314 7),Z3670,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z999,Z4148,Z999,Z999⟩,Z1734,(R u60 Z2656 60)⟩,⟨⟨Z514,Z3906,Z514,Z514⟩,(R u71 Z1163 71),(R u121 Z2093 121),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z678,Z3986,Z678,Z678⟩,Z1374,(R (R Z2270 u100 100) u124 124),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z877,Z4085,Z877,Z877⟩,Z1572,Z2483⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1038,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨Z550,Z3927,Z550,Z550⟩,Z1210,(R Z2142 u58 58),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z707 7),(R Z4005 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1442 u90 90) u124 124),Z2325,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z914 u90 90),(R Z4106 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,Z1597,Z2545⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R u37 Z1913 37),Z2786⟩,⟨⟨Z587,(R Z3948 u100 100),Z587,Z587⟩,(R u57 Z1242 57),Z2193,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z749 71),(R Z4024 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1496,Z2361,Z3263⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3593,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,Z4128,Z958,Z958⟩,(R u128 Z1647 128),Z2601⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,Z1124,(R u101 (R u71 Z1999 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z628,Z3967,Z628,Z628⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2233 60),(R u121 Z3039 121)⟩,⟨⟨Z785,Z4042,Z785,Z785⟩,Z1513,Z2380,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4068,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1554,Z2448⟩,⟨⟨(R u71 Z321 71),Z3701,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1004,Z4156,Z1004,Z1004⟩,Z1758,(R u120 Z2674 120)⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨Z683,Z3990,Z683,Z683⟩,Z1384,(R u37 Z2285 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z4090,Z882,Z882⟩,Z1581,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z361 71),Z3763,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1051,(R u101 Z1891 101),Z2748⟩,⟨⟨(R Z570 u28 28),Z3936,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1219,Z2152,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z716 7),Z4010,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1469,Z2339,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,(R Z4112 u100 100),Z922,Z922⟩,Z1605,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨⟨Z595,Z3952,Z595,Z595⟩,(R u57 Z1250 57),Z2217,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z761,(R Z4028 u90 90),Z761,Z761⟩,Z1500,Z2367,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨Z287,Z3614,Z287,Z287⟩,⟨Z969,Z4132,Z969,Z969⟩,(R u37 (R u1 Z1666 1) 37),Z2627⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,Z1128,(R Z2032 u56 56),(R u120 Z2841 120)⟩,⟨⟨Z637,Z3972,Z637,Z637⟩,Z1352,(R u60 Z2237 60),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z791,Z4048,Z791,Z791⟩,Z1517,Z2388,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4072,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1558,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z330 71),Z3713,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1018,Z4167,Z1018,Z1018⟩,(R Z1813 u100 100),Z2700⟩,⟨⟨Z529,(R Z3916 u100 100),Z529,Z529⟩,Z1182,Z2121,(R u57 Z2923 57)⟩,⟨⟨Z694,Z3994,Z694,Z694⟩,Z1390,(R u101 Z2307 101),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,Z4094,Z894,Z894⟩,Z1586,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,(R u101 Z1898 101),Z2770⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,(R u120 Z1223 120),Z2165,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z725 7),Z4016,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1478,Z2345,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z153,Z3569,Z153,Z153⟩,⟨Z943,Z4116,Z943,Z943⟩,(R Z1627 u28 28),Z2588⟩,⟨⟨Z443,Z3861,Z443,Z443⟩,Z1107,(R u101 Z1941 101),Z2797⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R u121 Z1276 121),Z2221,(R u57 Z3011 57)⟩,⟨⟨Z770,Z4034,Z770,Z770⟩,Z1504,Z2371,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨Z293,Z3619,Z293,Z293⟩,⟨Z977,Z4138,Z977,Z977⟩,(R u101 (R u65 Z1692 65) 101),Z2643⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,(R u7 Z1137 7),(R u120 Z2053 120),Z2850⟩,⟨⟨(R Z649 u69 69),Z3978,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1362 u28 28),Z2241,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩,⟨⟨Z798,(R Z4053 u100 100),Z798,Z798⟩,Z1528,Z2411,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,Z4059,Z803,Z803⟩,Z1540,Z2429⟩,⟨⟨(R u7 Z304 7),Z3665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z994 u28 28),Z4145,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1724,(R u60 Z2649 60)⟩,⟨⟨(R Z490 u90 90),(R Z3903 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z673,Z3983,Z673,Z673⟩,Z1369,Z2253,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R Z4079 u100 100),Z869,Z869⟩,Z1566,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z339 7),Z3752,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,Z1834,(R u37 Z2716 37)⟩,⟨⟨Z541,Z3924,Z541,Z541⟩,Z1199,(R Z2138 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z703,Z4001,Z703,Z703⟩,Z1426,(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨Z909,(R Z4103 u100 100),Z909,Z909⟩,Z1592,Z2537⟩,⟨⟨(R u1 Z392 1),Z3821,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u120 Z2781 120)⟩,⟨⟨Z583,Z3945,Z583,Z583⟩,Z1229,Z2170,(R u121 Z2945 121)⟩,⟨⟨(R u71 Z745 71),(R Z4021 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1490,Z2354,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,⟨Z950,Z4121,Z950,Z950⟩,(R u128 Z1636 128),Z2593⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,Z1114,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨(R Z621 u5 5),Z3963,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1309 u28 28),Z2228,(R u121 Z3036 121)⟩,⟨⟨Z777,Z4039,Z777,Z777⟩,Z1510,Z2376,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4065,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1551 u90 90),Z2435⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3689,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1000,Z4151,Z1000,Z1000⟩,Z1755,(R u60 Z2661 60)⟩,⟨⟨Z515,Z3908,Z515,Z515⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z679,(R Z3987 u100 100),Z679,Z679⟩,Z1378,(R (R Z2274 u100 100) u124 124),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z878,Z4086,Z878,Z878⟩,Z1574,Z2488⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨Z553,Z3928,Z553,Z553⟩,(R u120 Z1212 120),(R Z2143 u58 58),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z710 7),Z4007,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1446 u90 90) u124 124),Z2329,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),(R Z4107 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1598,Z2553⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1079,(R u101 Z1933 101),Z2788⟩,⟨⟨Z591,Z3949,Z591,Z591⟩,(R u57 Z1244 57),Z2201,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z4025 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1497,Z2362,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3596,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z961,Z4129,Z961,Z961⟩,(R u128 Z1650 128),Z2607⟩,⟨⟨Z458,Z3879,Z458,Z458⟩,Z1125,(R u101 (R u71 Z2000 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z631,(R Z3968 u100 100),Z631,Z631⟩,(R Z1313 u58 58),Z2234,(R u121 Z3040 121)⟩,⟨⟨Z787,Z4043,Z787,Z787⟩,Z1514,Z2381,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4069,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1555,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z322 71),Z3708,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1006,Z4157,Z1006,Z1006⟩,(R Z1760 u100 100),Z2677⟩,⟨⟨Z523,Z3913,Z523,Z523⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨Z685,Z3991,Z685,Z685⟩,Z1385,(R u37 Z2291 37),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,Z4091,Z884,Z884⟩,Z1582,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z362 71),Z3764,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1054,(R u101 Z1892 101),Z2753⟩,⟨⟨(R Z571 u28 28),Z3937,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1220,Z2154,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z720 7),Z4011,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1470,Z2341,Z3209⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,(R Z4113 u100 100),Z926,Z926⟩,Z1606,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1102,(R u101 Z1938 101),(R u120 Z2794 120)⟩,⟨⟨Z596,Z3953,Z596,Z596⟩,(R u57 Z1251 57),Z2218,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z762,(R Z4029 u90 90),Z762,Z762⟩,Z1501,Z2368,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z288,Z3615,Z288,Z288⟩,⟨Z970,Z4133,Z970,Z970⟩,(R u37 (R u1 Z1672 1) 37),Z2639⟩,⟨⟨Z467,Z3883,Z467,Z467⟩,Z1129,(R Z2034 u56 56),Z2843⟩,⟨⟨Z638,Z3973,Z638,Z638⟩,Z1355,Z2238,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z795,Z4049,Z795,Z795⟩,Z1518,Z2404,Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨(R u65 Z851 65),Z4073,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1559,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z332 71),Z3716,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1019,(R Z1814 u100 100),(R u37 Z2703 37)⟩,⟨⟨Z531,Z3919,Z531,Z531⟩,Z1184,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z699,Z3997,Z699,Z699⟩,Z1391,(R u101 Z2310 101),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4099,Z897,Z897⟩,Z1588,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1062,(R u101 Z1899 101),Z2771⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,(R u120 Z1224 120),Z2166,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z733 71),(R Z4017 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1479,Z2346,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z154,Z3570,Z154,Z154⟩,⟨Z944,Z4117,Z944,Z944⟩,(R (R Z1628 u28 28) u64 64),Z2589⟩,⟨⟨Z444,Z3866,Z444,Z444⟩,Z1108,Z1957,Z2798⟩,⟨⟨Z602,Z3959,Z602,Z602⟩,(R u121 Z1277 121),Z2222,(R u57 Z3012 57)⟩,⟨⟨Z772,Z4035,Z772,Z772⟩,Z1505,Z2372,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3620,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z983,Z4139,Z983,Z983⟩,(R u101 (R u65 Z1698 65) 101),Z2644⟩,⟨⟨Z479,Z3898,Z479,Z479⟩,(R u7 Z1139 7),(R u120 Z2057 120),Z2858⟩,⟨⟨(R Z651 u69 69),Z3979,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1363 u28 28),(R u60 Z2242 60),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z799,Z4055,Z799,Z799⟩,Z1529,Z2414,Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474453 ok2474453)
