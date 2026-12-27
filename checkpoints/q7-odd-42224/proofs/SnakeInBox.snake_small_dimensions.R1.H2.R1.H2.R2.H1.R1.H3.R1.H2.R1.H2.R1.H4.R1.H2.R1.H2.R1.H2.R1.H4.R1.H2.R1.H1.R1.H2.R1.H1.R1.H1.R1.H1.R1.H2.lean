import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2295635 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (lf 53330676293649) (lf 69823216672815) (lf 123710025212113)) (node (node (lf 5436088337) (lf 3318163) (lf 5436088337) (lf 5436088337)) (lf 1368229) (lf 1477229061658427460) (lf 17114718383)) (node (node (lf 30238247673875) (lf 1277980) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 134704738771093) (lf 17114816699)) (node (lf 120409073885339) (lf 135802505322663) (lf 53332555767837) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 140200551866543) (lf 15772442787)) (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (lf 102816082665643) (lf 7315497029) (lf 1007699)) (node (node (lf 100615985488019) (lf 1572928) (lf 100615985488019) (lf 100615985488019)) (lf 12953460881) (lf 122610110881943) (lf 70927023825007)) (node (lf 10478164980977407000588) (lf 11584834533905444192282) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 10268778629) (lf 3490121) (lf 10268778629) (lf 10268778629)) (lf 11476983971) (lf 70922862534705) (lf 7449976939)) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 59926403964965) (lf 6510223377) (lf 1859795)) (node (lf 84626873552489231146975240) (lf 12282388627) (lf 5973385241) (lf 140203773386943)) (node (lf 2080595991) (lf 16980074669) (lf 69825498701915) (lf 3490073))) (node (node (node (lf 918828892453707908) (lf 3375445) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148121765) (lf 696389) (lf 8389501005)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 14295916691) (lf 2056315)) (node (lf 7969714099905612644488) (lf 1098977826827436180) (lf 6107586587) (lf 17249067233)) (node (lf 14966841503) (lf 1135009372759752860) (lf 140202699579551) (lf 3522851)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 106115691405495) (lf 123709890961617)) (node (node (lf 10805715085) (lf 3440993) (lf 10805715085) (lf 10805715085)) (lf 11879620745) (lf 876621) (lf 16040960209)) (node (node (lf 47832447000599) (lf 138550008840236) (lf 47832447000599) (lf 47832447000599)) (lf 1369121227842879504) (lf 8117540287063797563540) (lf 70926889607261)) (node (lf 837756402579759250) (lf 1107989974220161190) (lf 68725718556749) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 23891640356)) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (lf 102816082649251) (lf 100344827939109294114897932) (lf 2023669)) (node (node (lf 963857191877664914) (lf 139652339056726) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187619) (lf 1108004270019068054) (lf 69826438225983)) (node (lf 10805813397) (lf 12819325099) (lf 123709890863261) (lf 3358995))) (node (node (node (lf 24740957921293) (lf 3260747) (lf 24740957921293) (lf 24740957921293)) (lf 8338730055520019054755) (lf 11806492703664705503264) (lf 15906726115)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416781) (lf 14027432081) (lf 16980549813)) (node (lf 84628054252200188107210760) (lf 31339638579237) (lf 123709622509721) (lf 9445881521099197104318)) (node (lf 6375596055) (lf 16980123829) (lf 69825364451415) (lf 3277083))) (node (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (lf 810742502000967812) (lf 46734412128261) (lf 13429788191944845393964)) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (lf 4228243495) (lf 51132995625029) (lf 8389615675)) (node (lf 972865490711117960) (lf 34638307680295) (lf 14967070931) (lf 17249050817)) (node (lf 35736342749213) (lf 35738356244511) (lf 1144036915530088606) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 106115691372719) (lf 141302345474209)) (node (node (lf 14027071633) (lf 3375461) (lf 14027071633) (lf 14027071633)) (lf 32438747504683) (lf 1925339) (lf 2105581)) (node (node (lf 10256777031044749778962) (lf 1474612) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12953460911) (lf 9003002018649834291348) (lf 1711438235534573660)) (node (lf 981886983952621714) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2617548835) (lf 9371806279240076607646) (lf 7449665575)) (node (node (lf 7748434236364146507923) (lf 3539307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053937981860438178) (lf 15906480325) (lf 2007219)) (node (node (lf 18143619768341) (lf 2080894) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 53332287348821) (lf 115457138711704186097745982)) (node (lf 14832345237) (lf 12953542837) (lf 139103053717661) (lf 3211543))) (node (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (lf 3557072931) (lf 12953575585) (lf 16040943787)) (node (node (lf 46732801122309) (lf 3375485) (lf 46732801122309) (lf 46732801122309)) (lf 11879686315) (lf 5839167571) (lf 8523800663)) (node (lf 119307280507029) (lf 1387139475112869908) (lf 123159866687640) (lf 70927023841377)) (node (lf 10805829783) (lf 12148121757) (lf 123710025195735) (lf 3440925))) (node (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (lf 3691372583) (lf 13691822212) (lf 16980484269)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 12544200349672429731860) (lf 8255266875)) (node (lf 32437539397651) (lf 93696104730989123407855638) (lf 53332555817045) (lf 3195139)) (node (lf 35736342732825) (lf 69823350956087) (lf 70925010313305) (lf 3506479)))) (node (node (node (node (lf 2483200005) (lf 3277113) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 140200686117023) (lf 9445746397716005191840)) (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 58827831894059) (lf 6241787981) (lf 1153052362329948336)) (node (node (lf 118207768879251) (lf 116560715481146) (lf 118207768879251) (lf 118207768879251)) (lf 11879686289) (lf 103367511432038939215151126) (lf 17249050845)) (node (lf 51129505521685) (lf 35737953542169) (lf 123709890977949) (lf 3244301))) (node (node (node (lf 1677860873) (lf 3375433) (lf 1677860873) (lf 1677860873)) (lf 11208532131) (lf 70922862583865) (lf 196820500791334)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 26941055131685) (lf 8707854109071898083468) (lf 2023603)) (node (lf 18143619768329) (lf 12148170915) (lf 53332287348761) (lf 141304358756543)) (node (lf 2214846491) (lf 12550840493) (lf 9298167940976811278492) (lf 3375385))) (node (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (lf 3557072901) (lf 1153027620231053472) (lf 1941613)) (node (node (lf 99516071190675) (lf 3473789) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 5839151123) (lf 7986667575)) (node (lf 88520954912905) (lf 12148170917) (lf 6241869907) (lf 1729453183866994784)) (node (lf 12819095707) (lf 864793395117523100) (lf 123710025162911) (lf 3178785))) (node (node (node (lf 2214731785) (lf 3277149) (lf 2214731785) (lf 2214731785)) (lf 12282355879) (lf 4765294601) (lf 8523735147)) (node (node (lf 7822122132367603810436) (lf 1245208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 121510599237843) (lf 16980599003)) (node (lf 10404369013426501148690) (lf 105015642841255) (lf 51133398294557) (lf 3285391)) (node (lf 53330676293661) (lf 34638576148511) (lf 106390194929471084095471648) (lf 3309873))))) (node (node (node (node (node (lf 141839281831940) (lf 3473717) (lf 141839281831940) (lf 141839281831940)) (lf 87046200935750735069642768) (lf 69823216672799) (lf 123710025212065)) (node (node (lf 5436219409) (lf 3342687) (lf 5436219409) (lf 5436219409)) (lf 11879637129) (lf 1477224662940811272) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 100067101294636) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 121510330671253) (lf 16846250171)) (node (lf 102815008776339) (lf 135802505322647) (lf 68725987057741) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (lf 123708011454609) (lf 140200551866527) (lf 15705333922)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 5167947789) (lf 1007667)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 1108007568621101266) (lf 70927023824991)) (node (lf 10478164982626875768844) (lf 11585104751532957909034) (lf 139103322218709) (lf 3293455))) (node (node (node (lf 10268844169) (lf 3162443) (lf 10268844169) (lf 10268844169)) (lf 12013854883) (lf 11806208975238511067168) (lf 7315742763)) (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (lf 59926403964941) (lf 1513262256791060496) (lf 1728691)) (node (lf 84628054144109948558278664) (lf 12550824099) (lf 6510288921) (lf 9445881521099734106334)) (node (lf 4228112411) (lf 16980074653) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (lf 11611185285) (lf 5704818693) (lf 8389500973)) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 14698602707) (lf 8523849851)) (node (lf 972865490711134356) (lf 1499191) (lf 14967087323) (lf 17249067201)) (node (lf 8191210140627843104918) (lf 1564735) (lf 1008928926708973726) (lf 3211559)))) (node (node (node (node (lf 10872832132) (lf 3408183) (lf 10872832132) (lf 10872832132)) (lf 106113677910169) (lf 106115691405487) (lf 141302345474265)) (node (node (lf 10805715081) (lf 3490145) (lf 10805715081) (lf 10805715081)) (lf 1351817) (lf 181426532859980) (lf 2105583)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 11879702701) (lf 9003002018649834406036) (lf 68727732019293)) (node (lf 981871590655615122) (lf 1107989974220161174) (lf 51132995575837) (lf 3522821))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624773776) (lf 9371810785588751548590) (lf 23891312676)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 129204361715875) (lf 14027432133) (lf 2056437)) (node (node (lf 963870386419859607) (lf 1835104) (lf 963870386419859607) (lf 963870386419859607)) (lf 3557187603) (lf 1108007568621101206) (lf 115457138711704186634747998)) (node (lf 14832378013) (lf 12819325083) (lf 139103322218653) (lf 3391763))) (node (node (node (lf 24740957888517) (lf 3293515) (lf 24740957888517) (lf 24740957888517)) (lf 1351717) (lf 96718788228421268019740704) (lf 15906726059)) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (lf 59926403915789) (lf 15101206673) (lf 16443416757)) (node (lf 84628054252200188107194376) (lf 31339638579221) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 6375858207) (lf 12953428125) (lf 69825364418591) (lf 3326235))) (node (node (node (lf 1433745) (lf 3539285) (lf 1433745) (lf 1433745)) (lf 1368103) (lf 5704818693) (lf 16980484331)) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (lf 7449468967) (lf 51132995624981) (lf 8523833451)) (node (lf 1269787) (lf 34638307581975) (lf 14967070875) (lf 17248821441)) (node (lf 35736342749209) (lf 69823350956091) (lf 1843297) (lf 3309867)))) (node (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (lf 106113677893785) (lf 106115691372703) (lf 123709622460577)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438613270563) (lf 15705260236) (lf 1941713)) (node (node (lf 10256777044239291965458) (lf 102266795671606) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12953460909) (lf 1761367) (lf 1711436586065690716)) (node (lf 1286173) (lf 35737953558581) (lf 105181121531399715726917660) (lf 3326217))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (lf 2885984291) (lf 1581121) (lf 196820501119046)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 1053944579064430763) (lf 13758931085) (lf 2056439)) (node (lf 13745439023113) (lf 3959840803) (lf 5973401685) (lf 115457138711701987074490430)) (node (lf 14832345229) (lf 12953542829) (lf 139103053652125) (lf 3227927))) (node (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (lf 29140078338053) (lf 17248559295) (lf 15772442795)) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906218155) (lf 6107603027) (lf 8523800631)) (node (lf 88520954929289) (lf 11363446580124630417428) (lf 123159866671256) (lf 70927023841345)) (node (lf 12819112095) (lf 16980025517) (lf 140202833862875) (lf 3490077))) (node (node (node (lf 1140957193) (lf 3473751) (lf 1140957193) (lf 1140957193)) (lf 1324087980348203042) (lf 14228693124) (lf 15906480301)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 12544182333624451366932) (lf 8255135803)) (node (lf 50031738724379) (lf 93696104703966975552176150) (lf 68725987057755) (lf 3227907)) (node (lf 53328528777241) (lf 69823350956079) (lf 106390194929471084095537232) (lf 3178801)))) (node (node (node (node (lf 4630683653) (lf 3309881) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 105015911309487) (lf 9445746397716005126304)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 58827831861283) (lf 7315529805) (lf 1007735)) (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 103367511405016791359471638) (lf 16980484317)) (node (lf 10477894764999764770828) (lf 1405154423445291032) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 1188963496839159812) (lf 3408201) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11476967587) (lf 35738356162593) (lf 1612353545167224870)) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (lf 26941055131661) (lf 1712209) (lf 2056419)) (node (lf 31337759301641) (lf 12148170899) (lf 5973401625) (lf 140204578824415)) (node (lf 2214846487) (lf 12550840477) (lf 9298167940976408625308) (lf 3408153))) (node (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (lf 11611185315) (lf 1613893) (lf 8389501035)) (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 12470404365078758055954) (lf 17114783959)) (node (lf 119307280490633) (lf 12148170901) (lf 6241869851) (lf 17249067261)) (node (lf 14966579355) (lf 1135012671697354924) (lf 140202833862815) (lf 3244321))) (node (node (node (lf 3288473609) (lf 3211615) (lf 3288473609) (lf 3288473609)) (lf 100067236438178) (lf 5436399625) (lf 8523735087)) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 121510599237829) (lf 16980598971)) (node (lf 87421711769747) (lf 105015642841239) (lf 68725718605853) (lf 3293443)) (node (lf 35736342700049) (lf 69823216705591) (lf 106390194929471083827036192) (lf 3326257))))) (node (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 96114251527134608856825886) (lf 123710025179345)) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450151) (lf 1477229060987322376) (lf 139654017663150)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622125) (lf 134705007206549) (lf 16846119099)) (node (lf 120407194820755) (lf 135801968320663) (lf 53332555702301) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (lf 7084274890716363292816) (lf 140200551833775) (lf 7315431461)) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 7315628109) (lf 679987)) (node (node (lf 118209782210711) (lf 1736788) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 999917878962176150) (lf 70927023726687)) (node (lf 10805813403) (lf 11585104751532957909018) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 83572548509828) (lf 3195211) (lf 83572548509828) (lf 83572548509828)) (lf 15235080355) (lf 11806492703664705568816) (lf 7449960491)) (node (node (lf 29138736029701) (lf 3506547) (lf 29138736029701) (lf 29138736029701)) (lf 26941055082509) (lf 15101206733) (lf 9224480056518695862450)) (node (lf 84628054252200188107210772) (lf 12550824083) (lf 123709622509781) (lf 9445881521099734106302)) (node (lf 6375596059) (lf 12953493677) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (lf 12148056197) (lf 565253) (lf 7315497005)) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 14430134419) (lf 8389615723)) (node (lf 972861642219094152) (lf 34638441930791) (lf 14832853203) (lf 141304358772929)) (node (lf 1318945) (lf 35738356244535) (lf 1144037465621479582) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 106115691405471) (lf 123709890961569)) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (lf 96768164659336) (lf 1794253) (lf 1958097)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 12953460911) (lf 9002984002601856041108) (lf 14020102025499227553884)) (node (lf 981886983952629915) (lf 1107986125593821334) (lf 68725718556701) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (lf 8265006124671490523280) (lf 9371810785588751548574) (lf 195720318058532)) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (lf 129205167022243) (lf 14832771277) (lf 2007267)) (node (node (lf 963870386419851410) (lf 138553498501216) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959873587) (lf 1108007568553951382) (lf 115457138711704186634747966)) (node (lf 10537312397) (lf 12550758555) (lf 139103053717709) (lf 3178773))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 42334217805837) (lf 42334217805837)) (lf 29140078338083) (lf 11806492703664302850080) (lf 16040943843)) (node (node (lf 46731190509573) (lf 3187075) (lf 46731190509573) (lf 46731190509573)) (lf 11068262641749675245580) (lf 123159329734800) (lf 2023543)) (node (lf 88520954929301) (lf 31339638464533) (lf 123159866687700) (lf 9408965512754617893054)) (node (lf 86441664369572614550798358) (lf 16980123821) (lf 12913288357932669026334) (lf 3375389))) (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (lf 3154436131) (lf 117111747289221) (lf 15906726061)) (node (node (lf 117110136316053) (lf 3244417) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 46734814781461) (lf 8523833435)) (node (lf 17044376608787) (lf 93694038668630720082395158) (lf 9224371956933029675162) (lf 3162371)) (node (lf 53330676293663) (lf 35738356211759) (lf 53332690051105) (lf 3440941)))) (node (node (node (node (lf 2483134469) (lf 3178809) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 140200686117047) (lf 9445746397716005191888)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 1679437) (lf 1941681)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 52232641470487) (lf 1711438235534458972)) (node (lf 18143888236557) (lf 31339772813337) (lf 123709890978005) (lf 3178765))) (node (node (node (lf 1140924421) (lf 3522881) (lf 1140924421) (lf 1140924421)) (lf 2886000675) (lf 35738356228145) (lf 196820501119014)) (node (node (lf 15944596496403) (lf 3211631) (lf 15944596496403) (lf 15944596496403)) (lf 1053944579064422562) (lf 15906611405) (lf 2023651)) (node (lf 31337759301653) (lf 12282405043) (lf 48934106603545) (lf 115457101795695841518534718)) (node (lf 8117288054694580748428) (lf 12953542813) (lf 8265136760400524181660) (lf 3277079))) (node (node (node (lf 112709673787525) (lf 3178833) (lf 112709673787525) (lf 112709673787525)) (lf 3557138469) (lf 141300197744817) (lf 16846250155)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11611185293) (lf 5704933395) (lf 974935)) (node (lf 119307817394327) (lf 1387137825643986964) (lf 1794139) (lf 70927023611969)) (node (lf 14966595743) (lf 16980025501) (lf 123710025195679) (lf 3522845))) (node (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (lf 11745419427) (lf 712775) (lf 1135037413930401964)) (node (node (lf 117110136283269) (lf 102264782405656) (lf 117110136283269) (lf 117110136283269)) (lf 11745452199) (lf 12544200348022960848916) (lf 17114833147)) (node (lf 50031738707987) (lf 93696104730989123407757334) (lf 53332555816989) (lf 3252619)) (node (lf 35736342732817) (lf 69823350956063) (lf 106389051217826615441096736) (lf 3211569)))) (node (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 105015911309471) (lf 9445746397715736690848)) (node (node (lf 5570224147) (lf 3359079) (lf 5570224147) (lf 5570224147)) (lf 10994736874783114616866) (lf 5436448781) (lf 974931)) (node (node (lf 118208171548823) (lf 1523770) (lf 118208171548823) (lf 118208171548823)) (lf 1581233) (lf 103367511432038939215052822) (lf 9445872513900345131228)) (node (lf 10478164982626875818004) (lf 1531963) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (lf 12013838499) (lf 70922862583857) (lf 1612353545167224870)) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416811) (lf 6510223437) (lf 2056403)) (node (lf 31337759285257) (lf 12550856883) (lf 6510288981) (lf 140204578824383)) (node (lf 4228128799) (lf 16980074677) (lf 1826911) (lf 3424537))) (node (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (lf 12148056227) (lf 5704884293) (lf 7315742765)) (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 14430150867) (lf 17114783927)) (node (lf 119307817394313) (lf 99517816152213) (lf 8255168603) (lf 141304359002337)) (node (lf 12819095703) (lf 1135012671697354908) (lf 140202699612375) (lf 3359011))) (node (node (node (lf 5435957257) (lf 3244383) (lf 5435957257) (lf 5435957257)) (lf 11879637157) (lf 5973270537) (lf 1648386740300103726)) (node (node (lf 7822230220957885309060) (lf 102265050841116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 134705007239381) (lf 17114816747)) (node (lf 120407194837147) (lf 100617327796375) (lf 53332555767885) (lf 3326211)) (node (lf 53328528744465) (lf 69823216705583) (lf 106390194929469984315408416) (lf 3375413))))) (node (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (lf 106113677910173) (lf 96114251522628260181950494) (lf 123710025179297)) (node (node (lf 9731940489) (lf 3408225) (lf 9731940489) (lf 9731940489)) (lf 1368201) (lf 1477229061658427400) (lf 1958125)) (node (node (lf 47830836387863) (lf 1409068) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605713) (lf 9003002018649834406084) (lf 2072701)) (node (lf 120409073901723) (lf 855784546461073558) (lf 68725987057693) (lf 3490053))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 140200551833759) (lf 23891640388)) (node (node (lf 12013707411) (lf 3539303) (lf 12013707411) (lf 12013707411)) (lf 129205167038635) (lf 7315496973) (lf 1666398940255895602)) (node (node (lf 819742003801809042) (lf 1753174) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959857203) (lf 9076798002144061571222) (lf 69827243663455)) (node (lf 14832345243) (lf 11585104749883086422042) (lf 139103322218701) (lf 3408145))) (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (lf 15235113123) (lf 11806492703664705568800) (lf 13355992209000642732074)) (node (node (lf 46730922074117) (lf 3539315) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416805) (lf 123709085556881) (lf 16980549845)) (node (lf 84628054252196339615170568) (lf 1482805) (lf 119311441764505) (lf 9445881521099733975230)) (node (lf 4228112407) (lf 12953493661) (lf 69825498701855) (lf 3244315))) (node (node (node (lf 148437157003280) (lf 3473749) (lf 148437157003280) (lf 148437157003280)) (lf 99517413499013) (lf 5704884293) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 1744981) (lf 8389615707)) (node (lf 972865490711134344) (lf 31339772698647) (lf 16846135515) (lf 17249050849)) (node (lf 18144022470681) (lf 35738356244527) (lf 1144037465621446814) (lf 3260711)))) (node (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (lf 123708011454623) (lf 140200686117051) (lf 123709890896033)) (node (node (lf 11879587985) (lf 3539297) (lf 11879587985) (lf 11879587985)) (lf 1400875) (lf 1925325) (lf 1958065)) (node (node (lf 10256632915856673923090) (lf 117659824472116) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450159) (lf 9003002017000365523092) (lf 1711438235534573676)) (node (lf 981886983818403986) (lf 1107989974220062870) (lf 68725718491165) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (lf 1335331) (lf 9371810785588751483038) (lf 195720318058532)) (node (node (lf 12013756563) (lf 3506539) (lf 12013756563) (lf 12013756563)) (lf 837765199746654370) (lf 14832738501) (lf 2007251)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 1777753) (lf 115457138711704186634616894)) (node (lf 121506572181645) (lf 9224227823600260169882) (lf 121510330736797) (lf 3195157))) (node (node (node (lf 9887797121270329483268) (lf 3440973) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020202019) (lf 12953575601) (lf 16846282987)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 11068532859376786243596) (lf 1728595) (lf 1040503)) (node (lf 84122774184073) (lf 1387139475112869924) (lf 119311374647448) (lf 2105473)) (node (lf 10805829787) (lf 16980123805) (lf 12913288357382577635358) (lf 3391773))) (node (node (node (lf 11678236816) (lf 3408215) (lf 11678236816) (lf 11678236816)) (lf 3691307043) (lf 14228750533) (lf 16980484301)) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (lf 91277957943850287122169894) (lf 12544200349672429731908) (lf 8523833403)) (node (lf 32437673631771) (lf 93696104730989123407855654) (lf 1810525) (lf 3187075)) (node (lf 18143888220177) (lf 35738356211743) (lf 70925010329681) (lf 3457325)))) (node (node (node (node (lf 4630618117) (lf 3211577) (lf 4630618117) (lf 4630618117)) (lf 106113677893777) (lf 140200686117039) (lf 8302034753247350751392)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 32438747488291) (lf 5436448837) (lf 2105521)) (node (node (lf 100615582834835) (lf 1490998) (lf 100615582834835) (lf 100615582834835)) (lf 1450157) (lf 103367511432038939215151174) (lf 16980599021)) (node (lf 51129237069845) (lf 35737953558553) (lf 139103322218715) (lf 3195149))) (node (node (node (lf 1677795333) (lf 3547567) (lf 1677795333) (lf 1677795333)) (lf 10699336765825203077155) (lf 35738356228129) (lf 196819963920422)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 1417261) (lf 14832738445) (lf 2023635)) (node (lf 48929945346069) (lf 12550840499) (lf 6510288983) (lf 141304358985919)) (node (lf 1302559) (lf 16980123835) (lf 9298167940976811344028) (lf 3326231))) (node (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (lf 3020201989) (lf 17248559265) (lf 9224444023324234498218)) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (lf 8707655931444491223180) (lf 6107619411) (lf 974903)) (node (lf 119307280507017) (lf 1387139475112755220) (lf 6376104027) (lf 70926889394241)) (node (lf 10671579287) (lf 16979959965) (lf 140202833862871) (lf 3522847))) (node (node (node (lf 5435957261) (lf 3539287) (lf 5435957261) (lf 5435957261)) (lf 12282290339) (lf 5436399685) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 12544200349672429617172) (lf 16980599019)) (node (lf 10404368998033204142098) (lf 93696104730988573316399126) (lf 68725718605909) (lf 3260675)) (node (lf 53328528777233) (lf 34638576148527) (lf 106390194929471084095537184) (lf 3244337)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391803) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123705863905425) (lf 140200551866551) (lf 9445746396616225063072)) (node (node (lf 3422773267) (lf 3408231) (lf 3422773267) (lf 3422773267)) (lf 96218878664867) (lf 6241755205) (lf 974899)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 1450129) (lf 122610110882003) (lf 2089087)) (node (lf 10478164982626875817996) (lf 67624193450027) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 9731907717) (lf 3457353) (lf 9731907717) (lf 9731907717)) (lf 15235063971) (lf 70922862583841) (lf 1925227)) (node (node (lf 15944596496389) (lf 3391859) (lf 15944596496389) (lf 15944596496389)) (lf 24741897609229) (lf 53331750395921) (lf 2056371)) (node (lf 48930482233353) (lf 12282388643) (lf 53332287332377) (lf 140204310388927)) (node (lf 6375612447) (lf 12550774941) (lf 53332690034775) (lf 3473689))) (node (node (node (lf 918828891648401540) (lf 3342675) (lf 918828891648401540) (lf 918828891648401540)) (lf 99517413499043) (lf 630853) (lf 68726792478765)) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 14698586323) (lf 16577650871)) (node (lf 720660063086346376) (lf 12148056213) (lf 6376087579) (lf 141304359002305)) (node (lf 14966579351) (lf 1135012671697289372) (lf 140202699612319) (lf 3391779))) (node (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (lf 11208532105) (lf 5436383241) (lf 17114718443)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 121510599237781) (lf 17114816731)) (node (lf 102814874558611) (lf 105015642742935) (lf 68725987057749) (lf 3350935)) (node (lf 53330676293657) (lf 69823216705567) (lf 123710025212121) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p2295635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b42525c35110032004525871095cf03fc2de852695cb19441584ae3864e0d52570c4d70b7e145a56fc8d70e192b7637187510e5d1db6466876d00052b6e084814695b303fc28d4ad78d661aa456ac66f0e392b4e294852b09c617920acc08b004205640224ad186a22b3e4c584f0959b1b1c2d8850f0a1213742a84acb8dd22b262c38710909b21342454ac786a22b163ff8140958725742234ac18a7e032455fc14b157b1ffc1a84abb864e0f945444ab98d6e141a55bc5b10a152ad62cd856c93b70e341c582fb13b52ace5538a370e21144636583610d861432284c5090d5e1442558c6b307112abe3518aad8e262aae3e1862895531344299846109e627943134aa78afe13c2552c39707ca0cb42218aa392ba2a22550c6a109e12a7e192834e953b0414080895495370c941a94a9984d60e3254bc39906ad2a56230862695271a942784a918e262a3e51b84f0951b22543134a8b84ee26d2544c1090db20dc24f5c4750c71225e0f985fc8f8727ac44b47c193be1f023dec8cb0f791e363c687c28f3b1e740334a878ffe052a542c4750c652a0e287845b09092a0635e86ab0c3e12ac2834a7f823202c253ec1230719211e423848a938b07c422349918cba250a431c99110c522f626886d509e6271443088e1117929ee08f852894f314fc0ff814494cb02ac5324a77819e29d62c08a6e94e71bd44984a6f8a7a29ba538c46113a129be23084f694db047c1c54a6b819213ca51dc2551476189a0a9c153051929a613b8388909321e43bcc48b0ef22122533c2f504820ad2532c1d70321298e44687c092b325643de47858f0a225c3144985841a2612530c11f0719297e3ab81ff135e1c3a52ac59b14a92976064835690db23844364a5b843a296618d845894af019c20388298f4222dc41447ad83aa023c03740d5800603543b688cd0f59295626f850e94a71744271852293af0fc4222498d931a207246fc8df11c21ff2421c30f00dd0c8619089d68edf1dbc421848a94a30c9c1a74a4f919e1dc2526c6e30e1d292e46588d6845b07640c44229845201a41164a498c82189a523c1db0ad61792522c4d10a31290e242807d09012906064854106a21a94279473384d61b3c31a47318e661a6c3984a3f8dde0e8a51ec69f0d461cba51dc951069d28e637483e50e2225a42244a3791ae21964658864946b1b4c1fd837094671a8c3884a318dbe0e2a0bfc17f13852116422848a8fa70cb41f283a48f131e243e947818f02218c2794a2f8dba0e2a516c421084601ba515c75d1453175c36d8746944f096c12447b784b60a323bfc0e70b621b1c26e850a881b1edc245877f1099102e205840c944b170c3974a23861601ba510c6db124d287e364892e943b107c1c54a1b84f2106c1c34a198d82142a50bc55f0ab617e250ac72f13462342509c417083201ba508c4090715283e13c806e941b262c2794a0b93160d52504c89d08991f3e46a87ce940f1134502c89d06ad280e30a861f03aa0892500c6dd084e0e2a4ffc4b1095e1c724fec6f50e3927ee1f2844293f31c041d749f78dc627d6331870e93e7258431c49f18dd21c424f7c6a10e2127b643288cb0fa127ae45d88d893d309dc19f838c93cf105436e8744881b103403749e5912e22ec43349d984f2276420889e38d720e3a4f0c277067e0e1a4efc88d11b5277617989db83a601ba4ecc411070d1f563c687d48fdf22ec3f749d7861a01ba449c8d51125275626f850a93a7161c0d149d189a213ca4e7c5d70db6149a4e6c58d0e25272e3d887c5919e1f124e4c0e1138526ae4d58862938f200c3c288970c55227649e882e8bab17542b6478f8f1e227431949c589a21a9a4e1c4e101611fb6448862a859f0b3c31687ed112b232c44a47e7916e1f9a4e0c9a3110926fe0ed818a937b0fec39749bb828a202640488e10f7126e6033848b0f3a26de4678844936b0e241c681dd025126ce2d2850a9363168c28549af92d21132445c88d111526b62fb88d391a626ae46a8886935320bc22649a789ba14a24ccc99911bd228646588a090271e3440949a58b0207e42fb49a391c2237a4d0c8a1119623924cfc1d70156049a4cec8e5101b232c406499b91ca21c646588709333238441649978f1a201a4cac4dd0a45264e344861a8fff1ffc4c8c8d50f75263e3538711117a263647088d0931725c4402498981b6138428549878b1a1c424c2c21f00dd260e45e86a693030c7410584588f4b019c3bf87a492ff161c2fb497d84aa0d3a4bdc24104f525e6107822300dd25de1d1870f057a11124bac3270e260d444b9c78311ad25c63c4886892df0c9c1a8496b83fe25aa4b6c969088d25ae223871112d320bc4b3c8d511a52596265861a92c71a1c38e49619122257e470889c92bb20b44adc8e1101108fe11f862292b3232c418495783460674025817102de255600180670ee2233c3ce47998346067402781710f321dd600187738eea1dca4a9c62912a3200c4a7c8bb112d25361928350906b1e3441a494b81fe0dc24a4c415083e0f624a3c8d510c52516034806b0851250e001848b0ee6232442349418b461c723c1c783100124fe374870e8efb000c3bf877c927b23543ff493b80ce0c243cd88cd0fe524e610c820900dd246648c893788c213ba49ac5750b7e17da499c393122123c61c9839711e1) (ReplayFast.packedGroup 6 0x1694073850a901f216c4074bd98a0e2f5e2858bd5805a11c25e9c5a1098a187a454c8a9095e233a5e8c4d709b2250a5e7c6df023e269a156c2ad04912f3619f834100152f2e083810312a92f2619783310ee12c26352851686330c642648b088e071c0c3b0841f0dba2c524d7c9af0e292f1e3418744978b19dc3194bc38da2170c3954bc18a7a13dc5b4845d88ba26e25dfc0c30b1a2e9c5d04bbd874a026c5ddc3a3074a190c0bb87cb10992ee62698577174a1c425dbc85d1021274629a89d0976b14fc2bf8ba70e192ece19a836097630cec5d7c33900152eb629a8afa975705bc0f3819c92d714fc55343f98afe25aa1fbc3f907ee1e1a5d4c9670e212e9e46b886509ed2e9646b886509dd2e8e26a84f283730fa40dc844697431ba44c341b983720e925cfc6790c652e7633f86fd0e852e6e089814897330fec3964b978f8a05da424c3a70746070c0bb4591909216425cac415145d2e4e0e083a49723138c3624b8f83f61e1a5c6c6a10de21bcc24f884c971708bc3ba4b898dba0cd420a8388970f16f43974b8583fe111a201c4c50c35100620184010f392e0e0fc844697030b843964b7f8ae217da5bec499092e13da43cc837093f13c424f84f28b271de443c859296f707ac1f4844696f3134c2ab84f096ef03244b74a4f949e044a0dfc1bd037e1cba5b3c6ef0b8e2d9a5bac4f308d61dc25b9c1a309ee011c22d803096e3239c42d863296df03245af4b6d81f20d825b5c0ff02892da6269857109e12d9e1ff872e96cb011c0494b6387d627125b0c2bd147d1e563b7879496bf25bc1f58b5c941328244b74b5d913a111a5adc85b10052d661f983f50f0d2d5e14a89b896ab12143158b53912620ea5a8c89b0c552d3e37783eb14492d361c4838d03ba2d2e0528128969321b43dc4b47928e13da5a2c53f018616042784b438dde28922bec5710afa21325a0c4c1097a2cfa512c6d114492cfe2e085c713711e8e14987a28147135408080a2967b19bc2494b3b89aa13c259cc6f107452cde14983a281bb03bc06e800a966303241a847bf907e1efa597c645156b000c3f5829c94ff05dc4e5811094330a444aa49f992b2052a470c6d306dd23562c381f90339233e35586bd0a15233626587610c3d220e3d2888291971ab450c48c989be174c45d48c7867a0a8c12d827704921ad41c683890236106c0378043062a0a32462c0db022e0d140af8a1b1187010c03748c1864a22041a888bf927a202a45dc7050ad922de19e841f13f122c606d8a7e915f0ca41958774915b0a1c1c445d5807e024a0c3c4df0e0a061c2ca85d4915717042e187790f56260a1a2c34509c204540c180b091531aac35e850c914705a40af85470259223635886c30a1d2206192837090eb0c941b7485f8eea198442348458db22cba415c6f915691fee41587fa8f9720ac3e5479390561e4a245c8810915019e4408066800722040014777916e1dda26dc8c909b51f9646487e48f6723243d94837919e21123b8c8cf0ee11ebe46787ae8f2f233c3cb478b919a1e2a11bc837046d073641b81cc803f20dc00f484f9196213a41ec8cb1079212e46a884a8f3f23543cf479b91aa1e6a40fc8d5103d1e9e44687a68ef722343bd485d911a21d2420c88d10811f7645d87dc8f5322ec3d4485b9176228a41fc8bb107d1f8647087e08f4723843d140a391c2028a353c8c30d4d214e46286a690a3231c353484f91821a9a425c8bf0d4d191e45586468fe322bc32347e19152191a3efc8b10c8d1f76456864689b7216c26d47d790be136a3d5c85d09b512a642784a88f53214425447a790a612a2245c84b09150bbe3f882ee846f1f8411b47a38fba08da3cfc7df046d07363eb81cc81471ea4051479b8f56028a042c7a70109019e3d180668f171e6c03347878f3e019a00fc78b003d1dee3c3801e80071dec00147778eee000a23bc53708ed2cbe29a8b309503168454049fb872627ea55ac4df1569286e19e8a1a946b0cb451a4ae5883e2cba52ac6c714a925ee17a897a85f30be45724b35882a1d8c22c4b3395421c42598c4d1021214623d0c7a100cd293e0018a4f0f61292e2c68a4a965f1b74380874c936f122c4db887a8ee31dc40014b2d807e0a32595c81f11aa238a594c3a5104b20dc412481d91c220724eec08f13b92c9e091838a930723844c14a238632288a3b9c2a5049110b60bb80030ee61f1a215c42d00da10aa592c0430e9605a425b802500c12c8e36f812507152c8635f8746963f159c2b1874695272a4c1a84b1d8bae1d3258dc6810d312c665478710962f047c2924b158cfe1d12589c6010d312c4625684b50d31090e12282430d892c3e021815e961b2384147881d07452c2e2e585c913711f663ec806688ef17cc23b85168fb31e6c46687d89497033c525452b823a1764292c5250d6e14aa414c6e30e211016202882900cd1e8645b87a0961319cc34c4b078dc61cba403c837064a201c1a84b058cfe2c0e336869889db13b43154b018232149a57fc0b309e92bf614a83a295f713442784af987160e2408d8a0e95ef09e41c448018dc6200257ac6770e592bce209841100dd2bc64a9834e93bf1094213806e8e97010c04947498e961acc3a4486990d2277c38a4aef8e222bb635084ee95d7134428d45bb80460a322dbc5bb091a16da574c69f0d3a)) (q (ReplayFast.packedGroup 6 0x18e267dc45f08ca250a486c5c319661a8428b413588ea118409a863891ef0e340ee8388826b227c452894710ba274409a8aea91e3243447888f68e571b8c3a8872a99f31184675479f865a1b5c1378293049e18e43cf889e99ef146c67ac85d10a533ce268858d01862a42678c6070c0a024a677c85d1131317e36b8c5f06ed33b636b8475021230743194ceb8e262a3446b4ce984aa0d52673c5990ad91f0e2bf87c3152933962708bf10d860d82469c58703f2234a577c94712ce2bba671c50d0a16116c2b78ce18f86189a66fc50d0a1612bc23848d38bfa234c38a4cdd84f210941c44cdb88c2219444a8a6f19b318ac059824b06c1335e36a86a10c722fcc28d4cd58c9a1b12545c33f151529a619f8a6899a71384052850e99a311d42404ca199422c62654c0ab1951333e11a8272999b1b3c1f9867b0e59332e0908a00914307e42c088a090d3030c2c6886909e1332617c88b6998f10dc4d64cc583fe14e42bf85f7110a221c4368947148a04d45d64ca18d4a32841aa4c318a7e170c6188c031489330e3d2865b0cc22132660c50b01c2002a65fc663152132f64368a44968b282c5a24cb5882a0e2422c8279040d245620b88f38d021d12200c6d308021e742e3872e914322842fb48f191e223ca486ccb5121a245265ac399196932ee3e081429973259c4fb4cb7865a0fec1bb490d921a0e5447b4cb591e2242a659c755144932c63d087c9137205dc37883a4995f0ef41e4891d07d62482656c6dd0dbe24c4655c5c3124d32a60eb8128994f031401b814a8533211c14c8786936315144d84ca58ba61bfc3a342a985520922651c1630042059a650c8050f0625c446b8b32993f16345d646178bd2185a64ec6e31937161c4d64c998dc62b2253ec399088d278e1a08a7c870f278c1c340fd88ea1b4429b85c301f9325e26e85450d8e168c5ec4c958cde19ac2494c9385ee0bec1244b918dfe1b6c5c84c918dca196c3874c8f8aea17042fb438f84d60a32186c31b061a2bcc037811b071d323608f86df1917151c4d34c4b8af6312a644c2550cc60d3c351870e990f046c0b34c8582d207440b24c83938e0d5a640c2df0bfa17dc04181cb0f0d2506363894098ff175c36d852298fb0b8416e863498f71dc43fa4c7984a21dd263bc2550611081e10b820700dd2d762eb87610e8504e634c87490996176c0374133826604e45ae835098eb1d5c405895b12ce20b42238c718eae0fb41f787a50f161fcc63885730b0621341848c738dca197c3874c718f161fcc38887150dca1b9c4dc8667061131be0ff87570899275e3a989d698db1de443f85ce98d7079422c49ef92ce251c2bf875713de25aa634c3250da61b8c0848a891182202c40680c112ce23945268711160e1cb42ab84a50c821642633c06b00893196128834e98c721ec2e64c6190da147262ec6d7021214ec23a8c5d0a361a941b98c5f901e18e262ec6d718b721cc42d8638824f175c29185250d7a139409381dd0e8d31660ff8c578a7e15fc2fb4c558d4a146a4e0c72f138217da4cec72d133a0dd24d9c0f31365314e05c80c70ee1314605a8774989f039c2844b538c4e2d4c2404c3f8dce2b8461f8710989b15cc625c6e70e213126388870f094a311e2b98846988b1b8c405880d12ce239438885ed160d310e222844d15820fb410089b89883077c0964c3f92ce21ba2dfc5c50b7e26e261ec85b10cd2f162de8bc4958b2b1454b4c3b952e0d3c61cc0c5115d30de3ce87870ee222bc05b8350964307440ea8b20959f032456788dd11ae265c4328a92959f0324519871116621a845674c3590fa22bc4c14c3388b6143a559c4d10afe2aca618c4d101922a9a617c6e3135b26b43884c2d93462b724bfc1f312fd22864508886985702540874c29911611dc2774c27823e29ec29286c30e720e2a612c7b3021d1f0e3e187149847170c2e28a56984329341f8896c8a2303b42884c1f88b6189a590cb21071530765f9851c8c4b21444c1899710c223441aa84f50c4a1c4a4ddc9bb11012bd64d18af4981330245c24c0b9022203442e88e518152b4e292852915a61b0c0f08b22935726ac2774a9986462a6260ac6eb1829306e2688516983311944574c1789ba141a60ac6ed1371304e22f8626982303ac286802302c9303e2cd850a981b1e3c4484c0b8a321a8451245f983f217e2604c89d06a122864a384f081fb18cc45288a110ba239428b86a1178503ee07d800501f9301e2c08c0589a213c428b8c03928e21ba600c0c911812ffe31389e593ca13ba5fec1d50bd12fee0f884f110c605125fcc9830ff9246626884e70a6624625a4c519169205125fbc33915152fd60f9814497e721744524bf184ca2fbe12e800a978b2f143a14bed81fe16f42924beb909e235a560c3ef151f07b422349f993160d421a9c1ff07322b0217ec0c30b1a2a3c5d042f585f60bf43a24011818a281c226801113f1090617a824080270314009814b0f7624f44a38353003a29aa506c25906a5004e008801314192ede5448bb710892f963698393019e2f92120c2410561210e18f8842970b1d545c24be9806e25525f3c541018607c41cc814514821eea5f2c3f111812f8e19283f106e1290649e89471481284619e8a10941b28341a94be194c6222c0a28ae70bed2f7e0e8812697bb152c36186b117b7) (ReplayFast.packedGroup 6 0x19cc005826305ad085e18e86d7122e2cd40f287630a861b3420a869f13ce37143a38677042e16f448080c10b0e36bc1a887fd100a257c531888b028a17d407f847b070e09ac31b4ddb8dae245c20a8acd0d9a1d7c6d8c6f50d8e279c3a385dd192a19fc6d889fc9bb30f8c3a64b9b8ae6217a4a8c9510c5928ee20f833d07211fee34d869f124224ac0ff8a3b0eae2b3428986d70a86376406280b70ff60d3c4be825100061ddc3ba87f90f6a33fc46e88350f1a31bc22382df17351fee4958acd0a26376405b85430eae07fc34d88050f06298c41888d718de111c387871105be12942b98cff1922198c3d9884d0ff62e6e184806300722e6a6ecc5430eae07fc367869b0d3e0d4455f87fd100a1e0c01c881d14c620c446b814518de111c38787111592071c16f84a50ae6295c4dc8dab0c860e9a5b2c5e10a4d2b3636a89269477139c6eb812f0d3e24bc363875b16ca02cc06089011b522b341eb89fd08b6241c32c8a3a96cb24ac4978dd70dea1b5449384e712421b1c692875b0d9a1b5c48b8dc50a860c7c0ff812f0d3e0d4455f88050066298c3c4888b028a03fc29685bd0bba32544fe856f1b5216c42fa81a3045212ec5b24dd78d9e24c26eac4bb0d31374e2d6859b1ba319fc2494a1d867a28726e7c0a501ed373649286cd0daa249c69285d70a8a148a6e5c3c31239372663c8cfe9b8f1c0419e86c49b8b277c3a387450bc2370e340806e9b83262c6d14785900619643c24dbf84d60f8c1c349298daa24a26d1c5411b45195632a824895931a6c3ab8ac89b7b116c2844a279a36289c0054dbb84a2217a6dcc0c9073229e26dbc6610b2136d6011847096d7298c5b5402d8a0e00b42854db38b3636c62d6849297ab141c28589ff17a92006400834e9b5f1a7c0f98abe9b5b166427181809b57026c0bb89cb022536a649289010b6224ba24cc5f7093217ea6d3c7b3022536961f584469b4711845354c0b8b86302a536c6df067a29b26d0c0b7018a1df26cfc10918013676022828c9b3711d428b4c478eea311a68ec3891a3a0e1a6b3cd6706ad3666270800a9b2f03fc28e4d958d7a14b26c9c1170719364636f8a6c9b1f143c01784709adb0cb46b64d8d8a8e2652093c6db024d27ce23a89f31529362e18389b891c30e4c19283f111c1362641b8305060e1e726c3c1f1154936162d9859f0925360e1928393069d360647b8d1700dd35fe222896913ed35f60e381449af722744a6495992b205021bac75314990db61ba869f06d935e6471872c8fff1ffc0a24ae795ce1cba3b6c76d0f2135de06488f89aeb092c3144a258dc628926b9c3251511281e06081f1140d35c64988d6f8ec224aa6b6c3fb11c135ae49e89671ad328cc1a84d67819622ba59dc0c909e102e605c8b3a9acb1afc48a4d6384a622ba6b0c67f0d31357e1938ce89abb0bfc34c4d5b80ce22e26acc66319f12c5637e8b14960313945804d5784b2217a6aac7a10f6a044a616cb85185a20b261cc6e31922293438886610ae626e254bc93d12ce2a5c1a78c3919fd354e2c381f90b8614dc4e04d518b1a13442998b189a9f23dc1c4824905ee10ba3ecc7d90405202640483709a9b0f8c1f287470e0224725f1c6d317c522ee339866d092506060c088ba9a9729cc6a4c6c70b361c725fdc0c317f507f601c81fc826b1b5409a4c01872a300268ac6ad1a29234e3ab88d296431b745904d4787322dda051c0b9014526c626e89b0855b188415644778afe1d44371871111a214c443684d10da2170c46b886509de236c4458476996b1b7465a4d238dbe348a604c399181104ce09d813282731d8409c4d3f8daa34fa0fec54303f904d629d813499db14ec676490d8da22432662c757198931163a88c4493770e544dd4c218ea630821fcc75707f100461cc80109a630e4c6984d1f8daa1e3a68ac6c11a2933063658cc0956714c45594bf780122fda5b7c39916dd31663ab8c589643109c5904bb98dce2ee23d1c3330f45028e19880a29a370c5468f4cdd8d72346a65bc6d3196d26c636389b0922b1d8c48a4b5d8dba337253dc6db16b90d0e36f8a7a855b0d0c1564b4f8eaa2d3a464c595119122c627288b097b7152c5ed49e38dbe278a682c6df1a090d1606d83449a8b1acc35a8d4385ee0bfc32b4d419512204c4284bfb8b1a2fea61ec4d108ea14cc2308639187a13ca69fc53308ea1344230862b11222264436884112e2146c24284f301fe00cc05981649a7b260c4484d3b81d234e613283609a6f0d343154d35816e25520fec4c103fa121c3dfc7bf029134ce642812c9a630f944604bf5821214e45fa4ac3958621d2697c9730e2934b60348043025a059a695c5950b42124a694c46504b218aa55ec53b157a05125edc6b70d522f6a693c53f0eae15fc5674d25924a13744934bcf8a5e150c29b853d11f2249c5e7892486270c4c4834d23807e34140054b2d86362cb2078c0f100153486204833d0711347e1318b2c9a3b1b7c6544d1b8d860df4296488f932e223a68ccaf3164601ba68bc33d04f2106c1c44d158a0e142c01680a50015344e36185229a230b5c1d982b49a1f24441ca89169a1b030c53a4d0b860a32c265cccb911c52a2e0048a8a8fc30a543f04d0990da145a683c1d9085d341627281230a59340e26082010bf9340626085fa99ff32446244cfd86ce))) (q (q (ReplayFast.packedGroup 6 0x9ac139838d00021adc01d8a8282db07e42e184750eaa147443b886d110a323c0fb85f7093205b41fa8bc282db265c41a872f147a1cc422486eb0cf6122c4dc88470ff207340b68309032e0d5412682530ee92f0e1f989b9182a19e45e149cb8b8614bc1b1812f03260f0c48e86ef07d62d3c19388eb11d2209442e83a50a3a2b8404d81c102ee272c0874d018cf226e41008d009c0b0f8c0bf82059c16278450782051c09382e021821102bd381e0af869f840a1a7a523c341148d283e50783869b57139c2a6811f0dbe14bc7058e070d860cf429685bd1222240448e83eb1b55381e2738e0b1c0e02cc2a6811f0dbe1d54297838b071a0f8c1358911120207e42c08dab0b7a14b426784f110c221ac432895f13461f5444481a30bfa340c7074b87899e1a845c3852c9c0f382c273854d023e1b7c2978e110d860d0419f833d0a5a16f470385811201384670584e70a9a047c36f87550a5e0e2c1c68a4707c609ac13b89110016240402081f90b02033c0af89db00e236ac2de852d099e13c4430886b10ca257c4d187d51112068c2fe8e0f893a383c59fc7550e5a333433c8b3e9c1f1c9c31a4dab8b0207e43aa89c10d4236aa705c4e70a9a047c70580d701c62f3436f838d1c1b09dc0054e0b89ce153408f86df177a0c8c3618341067e0cf429685bd0eaa002c48e80410dde0fac0af8dcd0e5e079410288eb11c601bc41a8825112609e422483a306060a341258263120e382615e86289c0f1d54005891d00821bbc1f5815f03ca27025dec11f0dbe0e345de8a4704ee38160af8e038082002a4f2c46113ca18aa6bcc679109635e26f7c58d1bdd38065fc8a508be71b8c2e18755105226b461f88db03da080444589b9097a17ca6f9c7551be5266648e8b4f13323692549c93d128e2a4a612cc2516b1326e0fc8c9a95f716040678afa83ef07dc6804dff83d207d43c34a8f87ea2a3a6fec5c3183537ee195810e9acf359c1a74df98bca14b26fbc1ed0bed37d606c80e90015354e3718d529aa31b8c6a84df383f23272614c4d111c623a44a3885d18512ef60aa8bbc9be3244449284d11b5505fe19e811702fd37be06786e314961a9458c4bbd8422276a523c4e5024602c45238d0497272e4c5de4ded8d960d841328cde9bd7038407a800a9bd31214521803a9bcf01041464dab819e228214dc4bb0901085e10b86cd053623e46d58acd0d9e1b5c4988917082a047c1c583870d7e1d1c17a85e11bcb296c0374de3823628026d5cdab05353786555870e9bbf010c0b34ddd843a082c0374ddb8a1a309e0118cde9423047c50848bb9176241a461c6ff0bba1d0a14dc29b0dae245a45cc16302d20474461469f842201ba001c00311710a6e6eb82170d9a23e44908acd023e287448e829b071a0e1c4bc833f13be14bc2a38549124a1a7c495429b842e23e456686cd023e1a7434d827904ee376c14d8c27008624bc0b281671b9a02cc10f89011256161c3ab8c8d179e2c644924ddb84ee09e410b88f9159a1b3408f8a1d123a14bc2a38549124a24ac34f8b4500de178466e469f842e23e434e869f00e2010c6e6890103f2033c2c084f112e221ac40288990faa0d540d18015152a095412884a70f313736108815f1b63038c06b800a984f1b3410b88f9159a09e414d811f0086059c0478091184e0d0c29286c309c60e2c3a08b65992a1a6214dc11f168a01bc3618b64852f128c00b82990eea0a5c14d89b892f30e341c3897917991ede68d83150f6e002a627c5b1189d36be03789df16452d164ef8af894b319dc2de8748924714f429b8922807b00f40b449798082328c0b289dd00560a324b5c56f0b0e142c494c0e712011e564b388288a0b1b3c4944217868e1b3c10b83991a1e24c44908415159a14143b28a290d7e2d7468c897914b114163668217068e343c36789310732248420a8a69159a1fec006812f0d3a1a6c4958daf0a0a2494064853f168a24bc2bf896b152221ac330865b0cc61f5418e8b35120e079459083cb07662404113891d13a60674038804f02e61e525a2c2170a0a2494064892b0732248434e869f079a0f3c483890104aa2d12282cdaf042e1b341a38d0f0d9e24c41cc8921082a29a456687fb1b620c7459a85050d7e1c0437e86ff16ba346465a82b507c2124c04482630ce60b5a282c217073224841a38d0f0d9e24c45668daf0d9a36c418e8b35125e105453487fb0d3e1d1c4f389151b8a177433f820701120244249862312020304282824b04c60d54483866312a51416236803f063a137414680310d0e12e428284ff0d8a0df44d34db18d9a085c1a38d0f0d9e24c41cc89211b5e2b3420a8db09b5f085c1cc89211b571b3c574c76312611fee5e68b270015085e34e869f042e24946e08b30842f085c367893109ce37322b8cca5092503c637a875d0e85037e06f80f0842f085c4958925019214fc2b8892115d215fc2c0892f0c6f0f3c48045718dae245c56685131bae085c49280c9125614fc34d869f16622ba43fe88050b0215c440e8a631b7218dc1f1841f123a0e940e08daa8c6f24ac10b89250d3e1b5c48b8b31100a298c6dc80ff159a04bc36685530a521b0c1c54217959a1fec6eb83470d9a24ac36b8917082a29a46ed892f0ec60c7459a82170d7e1c0437e86ff07162d7468c8cb507c20ad424981230112) (ReplayFast.packedGroup 6 0x14bc0978d83100a1e0c4b888311582111422382dd0402388a5f2cbe51c4f0f5c4804e25924a38846cb8907124238942a6495587261ff4416894d1b061114068824d060e0c144aa4e258a260e4c1f8852f025e09542308d830ffa20143c1895b12e220c45f188e11582111418382dd1c471e843da81111c2602f42794aed8bda2bb2710c871122d387e6898d3a9c3b04642924ae792b6268c573888097db2fb43974e1b8bca149202fc4b300bd386626f8c949c2f256c4d1837117da2c1a70ac1f90eaa161c4b64c0b98162202709c4d109aa0442708c86109dd26ae4e085f70d4226aa663c11d0a492ea63718755198e1b8c3aa8b071752238a707c4d515a13816041893a9c0324944888df3819e35ee6bd84469a271ae46894df1819e25324b6c96d10513666576872c805300a42384d978eaa2482614c5c30afe30a45124c0780fe301a489c3f107d6244a617c4610c552f0e66f802f0a192b4e00c823101a9272e3748dbe90e30004498479184aa0d5a102c33512462f0c5f740019242000419a82050f2221c4491c04101da1b2c1b0825d1b32337a438c7910086000419a820512461adc43880d9022e02c40b181cf034a08aa438c6df0d5224ac438892692471e440218001066a081449180d9022e276c0b14923840a1e4456980011256010c02083351246249c4e5800b04ee36023c8c001066a08145e1879117df03b436583611a762fba438cc2f0b861d5419a8bf1124a21c4480836109a202cc4504c2f8a6224923c8c20500021e4449586df1b2e248c3aa85c308ea30bc2f980b310c229c44924d978dbe249a3c8c92b040a2b4c3c880009787036408b81648f23249c2e18791185e03646cb80ff023630744218bc29b2f27a40054c2f990a059442180ff022e30745e1c26b156f2fc4146479181d209946428165108603fc6cb828c82db09ac5414001925624840008205125e30bc49385c302da240429b8df282db14dc497816d01fe11dc49285c30eaa1e4435486b712d620a4468886d02fd1e46497816d01fe11dc49280e70b861d543c881690082010c5e68af908ea0f8c28e899b14491e46497816d023603fc2e1821100de345c48e8b4f11d221740bfc4750a3905b623b89250eaa043c3c8817f0d521adc471891d12d6259c4f8410f81ce05940b18e0b00822f344ed40019242081400086a90d8e043c5698df0821f1b1c6178e0480031d5470086df156e24444938901195a2f0c1b1812f179e043c0b6800112392ade70086b7040a2adc36f8e04956f039c55b4e0781d6002a5e1c9250a622f0a700c20506c604bc56989111c0e37c470089269c0f081456989111c0a0814627845b07ae1d544938907179e11d42e182550be61fb2702c923124e0f0c4e54e019c0224744808bcf021d38064808bcf02da000607f80009be31d5449189270b862f0a4e5c925139624726dfc3271c0136ae3518af09b2f09ac60e45f390da365c2f94c1d93d614dc23a8c1c9aa3071c28c4871866a03944388c15124d340633b873092130ee44844935893224d44dc4c2f8dbe2b4e08f8ad2984b08bc14e4c158dbe047c0b281630116276a603c0830bf52f0e6f8890096ff17045bf4bbd909e2082584c6c306850816102893095bb136404a851a9507096c511828c948f1d4c6a84a3d819e301a50dc28702bd272e5a7847511d221746fe47e384f20a32102c20512551cae3b887e304e517ce4d1872a840b248410283350be6047c08b8151124e2fc41b086c90d9624bc23b89248be717cc10248e7995e24ba438c3d50fd311dc49745f38eaa0cd429787e9124e15342e184750d9603b41b08bf1138605ac07e86790cf621c448085f3125e0ef4657891d16861bbc47588e9104a217458483a48be7161c2f9487181da0cd4365836104c2241c3aa83d5125e32e43c847e98eaa0cd429786df0a8e1fa44f48925120237d40fc8581148e2fc41b086af0d9214b449785bd185d1fa619a80e51779081610289208e5721b44af85170d421cbc6df86388c7b01040718e06840b14bc3aa8dab122224942a3892708ea170c10280ff0a3a21bc436887112ce22144728b4f123a05b448083c3125e1b8c526882915ba1cac66684a50ae60fd4680416d88ea170c28e887111ca05b2102c9250a8e249c2e184750eaa14bc31e892f0dc637cc480879111d6238c474882512ce217452688290a3a2b8428b84a50d4a05fc48e83eb172505fe0738e0b143605fc102841d00dd1e4607385c3169e2b74702891c8c7b24942a3892708ea14bc1b1812f1396240408780011239043e0fc85c308ea1d5437783eb169e0c9c4e088eb11d2239c2c28575106a209442e888b10b611241d2851d03ee05bc04d810e800307e42e184750eaa0d8c097833d0f2223ac47488e7106a265c420885d1116216c28e8ae10a2e07dc2fb84990d4a13642b7800108920fd461240018d8e11d41b1812f021e019407e86790001043e08787b10f6a20dc3d0867905ba18f23c8c33d0b8611d43aa8363025e05b43c883e307ea0fcc1c3826b0fd21ed43d081f7110a1fe64af86388fd311d408784d918b6145a3c8c1f90d8e170c23a875506c61cbc51e8731121a1bac376867b10ee21cc4368835132e20fc42d8885089207dc2fb84990ade0006245876f0ff21fa43c883090c72000413980b3049a0d52000c3630c72)) (q (ReplayFast.packedGroup 6 0x259c196844516c229320fbc6cb19c9056e36580ed0a8e1374286850b03ee12bc0d585b90ac617b2042c05f003621c40ad89110eaa139c097891707e20e4c49789271c2a28944758997102602146c1415b9222006c438805f02b61d5448b83f1064a0e4c4978e1707260fc43aa882d11a2275c54784470402311447082dd1871056e488815b0726245a0adc5470a5e1d54273812f122e0fc4192892f124e38545128c0b11d6042c4cb88131b060d4456988e080bf006c3aa887100be056c48b83f10aea0ef41ea8927120224742e181f907a61bbc1968b4f120e23ac4748835104a222c2248a3f074a0c1c182829502de14dc49a457581da1b1c26e850b0b3607dc2ba85ed9c3a344c5f7457583aa17920fbc0ed02d2058c020892302322eba02fc05f00361d54438852f0a8e245c1f889270b8617b40fc891107a60ef4483891d0dde0cb45a789c111d623a42c28575106a20944458449074a28fc0fb830502de2d5a2f6c90107aa056e02f891081a72f5c60b405f80be034c29b892681a7034c710839307e2006c3aa812f0efe24040fc8b83158620b4417895b127a2f8c07f84dd0a260e4c3638d83129a08c405980bb0196142c3b8859b0f6204440db8e1a810b23845f180851299017e0698e2107260c941f887550036056c49385c3181603fc02f81f917062b0c416886d13462f94486405f8e0e1d5427389011b52039c62783d7078624743778b4f11d620d44128447074a07940b58161036a0104021805e82b70e4c1f886c70eaa04bc28984dd0efe24040fc8ac307261d541f88b83105a256c5f18833111620bc49e8d83129a08c400c80b301761dc428587b10ade283408840d3825e006c2738e210a5e151c3aa83f10726249c06989011816042c1e183d7123a241c5a785ed04a6093447580d5100d034e3aa839307e2302c08685c302b5021604a8ad2806b09343b8401b924a00d443889210a7a365c0978085125e15fc41488db1116283437188d11346237441a891707e21cb406982b7003607e4375c9ab0891006e23b801b126612fe1e8890081a715fc41488d113461b8c1f88b0711b6222c46e88351222034c0fc84490bfa020c25e8b3e81a715fc41488d113460fc458385c111b6222c50686e311ae219440e89071202340c1dd891d065a28fc1d28291052a034a042c12f0fd20d1c6cb891707e212fc5768085077e1baa225ca8d11ad1006127877081a72f042008097172d006e3aa857f1052236c4458a0d11ae21941f886e311a2268c39688dd106a256c4eb844b05c2034c3ce86a517922a9c00d84ee810b07e40424a8d912a18b253fc11917e1255646b84610cc62a32398c92f08ee249a375c3931b2e24bc371857f0e22247453f88d0897f0e4c192892f0afe200412a890682b707e45c18ac3105a20cc4d1888b19661cc40fb86eb05d624d2042c3931be500d6492892102b6365c710887112aa1b241ea8901077a0f4c215891d120e14f4377858103f20fc44e085bd0b86249c70e8bf1010a256c01a408597e21f344168449060e0c1470f8bb100160d8411780b312ad00d62c086ef07e207e44e085c30b8e1704196812f103a268c1d28a3f0e5a05c4147829105260a5433b8cab04d632dc08887b10f6a20dc3b887a1009a11a40668035060e12fc5a380849957170c49385bd19561124419888b168217f2655c303051a0c040218cc700dd25564888e21025e14f41f88d9712aa0f5c576c9331c0224024aac93307e225542c0890712020f0c48e86ef15da268c6598a7e92ab0c9449983f110a632ac605810d12aa241a655c93307e23804483890104aa0f0c6c1891d14fe1ff2069c36f01a60dc24aac5310b860fc44aa895b10da268c4708dfd17cb18c43984a7f8dde0c941f8895b103a268c5f183a516ce1cbc04d855f14fd2bb63fe882d129a2b0405e8954941b171c6fb49ab8bfa0b847024853817a383a225c2010896020c2fe44eb81a228320adc925124213ac0ad87af87a624420adce2107e214bc6cb87af1266241c1ea890103f216041de891d0dde056c65589c082b71b241de891d065a1bbc1ea89010b0207e41f8852f025e11844d585c715da056c5f2826b1b3232dc4298449105a20cc40e8cda90a70c1c18287870f66384c277897110a536664058811103e336e4458a3f0bfa0a4414a8b4097cb0a3418188430892047441688311346260c66d86b9170d056e0ad804117472ec41b04aed84962fc41af835909ca0464058816b074a2084411881d112a1e24416819f08920b2431647af9c420fc4275852f1b2e04bc48883d5120216045c1882d105e20cc4ad89a3128e222c4d28d030b8e118427786a50d420dbc3d7837081a7034c27886a10f5f384c39687b505d61e82069c09502221ec43da87af0f42034c175801b1b3113ae49284eb1241237e05e8ba289d713ac2a645ed94a2237c5a744eb9c42144c5f2825104b22bb4230839307e214bc6cb812f09d625343fe88050f06268c4b8883114de13cc22385ed0d421cba275c39307e20c9405e877d0eee1ed408885c7158207b44d5883109d615f4375884e95db096412884611b2e0fc41c9852f1102202c4ad880d128e20b447288c11582111422380bd04021dd43c382e10e622bb43964e0183f238025f2c5131c420fc47128d9717ca388c470880b127a360a711c4610726) (ReplayFast.packedGroup 6 0x14cc13c898504ee09ac0c1800b0082057c07f8c5b15d508e60598c3c81c70fc448b83eb123a0f8c47c80e3049608e41c38117086e002c46382a8886f092c13182a991ea241a11cc0e311f20fac48e83e3067a100411c827904fe09f44c2843702be060c1c2800b15f2009c26585d481c723e41f5891d07c629b449384d1067a1b8c1fa83f307e2100407182a904ee09e44c2818300160034020815f02d203fc1c2852f15f223bc0388b5908ea22bc67b42a9923a0cf41c483870d6a045c08d8c390082010c00582a900dd23f61c3811b022e24744638a231bce002a477c3e31205060e19e81170716057c35b80430162060c03740e381c6247221bc0b304ee36c453688ef124d038e536892701c610dc1c340e38166038c06b88ee81c709dc00580e3016623be5238900813f027c473463b8a6611d45758bf30c75027e04f83f1122d027e47788fd07c60cd447c870711de0adc1f58433013e0f7c07283610d520e2c1c4811f04d6198c4f9891a813f0f8c19a88f911de0eec04f8a6d11fe24241b086a9071209ac33189f292130f8c07480d9001609dc4f084378236053c61c409f87c60cd447c88ef068e10dc1fa83f307e2027c1b086a91205241657c8043043e05a2481c39b15f2206403887a0813f1b8c2c6871111ba1f540598df503460674117804b00922d643ba84d5013e263a0bcc56109aa05e247ec24b11eb27dc3318aaa91df0fac47788f5123e0f4c48248f5877a2422477c3f107d623bc47a89130772240a47ac6e307d60f8c56f890507a223f4130858d0e22235c432891901b223d248cc33506c21aa41c5811f1232246a47ac0e9001609dc4f0811b029e2a0a477c8f5077223ba200c40112551e560fd879c8dd720b44ad881d172628d2200c71f0866139c4d5891108021bac5cb879513822ea44974a0d865a24724e0c53f03fe092c3aa892f072e27043648917066a0f4c1b0890701660f544808581141a095c1278bc1089220bc4a38d0c97830c14183879d12ae1dc43e8886501712ea61ea8bef12012d1e5a387ba972f10041f589c1925e171e1de891c880310cc38f84e71356100448840dd81ba2402200c6e30dd610043ca85c707f126764838731877e24022e3c24b0b8e1aa4358853f0afe0fc41f181ff0dc61d5441489ad122e2344394838912be1cca2e3c6e30e6110062bf86eb0eaa1e5429f83971752245c2e38335195a267429f81ff0afe1b8c3aa882911a2237446b88db134620d4432888b0e5a112405c85fd05c2020c702879d04ae10024cec3e30e520e24414826b11a2257c31a479588661c7c5cb473187f214fc0ff857f0dc61d541f583f107e60fd448e83370e620d8462c85fd0166170c4f78b19105e1eec26a8c6f14f2020c6aa46eb8e3e10cc27386ea8e6315fc3aa8795110d1c3616e82e11339149e27281230a4d1bae3aa8bc11356006c48887310dd60f8c1f8843711f214fc49789170dc615fc4d6833510521ca465688d10712257c13586348dd71d543758b970a7e07fc49786e30afe270441485c711ba236c41a888b08920c14183870c8dd71d545cb853f03fe24bc371857f1382171c3754adf8772241a375c82911a2237446d89a3106a222c375872c8e63006c4d58bc112221d5456f83e307e20fac1fa83f311f214fc0ff892f0dc615fc41489ad122e1cc448e88db195a0cd4591888b1a2e01bc038870c9817241c5e4c3b912392dfe3e787ba95bf23e4605892e8e1b15fc3718b7f0bfa2b7c4dc865b08c2112c3864adf8cc22f2456f4c0b8dc60fe25e0c92b17820ef41ea8b9703fe14fc3aa801b120216046058397122e32bc48e86ef138216f42e18cad124e154c29184cf13c9311647b8c3990860a32607c33506c2099412e8bf10ff6048c27289e301620bec6834c0b87aa24046578bef8b02030c3aa8b831066222c0ff875517dd28363aa85c7141a2704443894715412fbe29f85fd105e20c44a387bd0a7e052c23f84f697cb0f4c4834bd788c22d4a5c0cb8112752f2624b849b15192f064d58910972f006c47c4859859218a23c9c79310b126ae4d5892096c331cc6c54b57915e136c4c14b2b84a2096442f88af016e30224b6c58d12d92bb626a898295a72cc46b18a5c935724944d5801b125623e41cc8d27125d2a3e26889829357006c47c892b124a26ac2c0892b0eaa07fc5b7891d13f30f0c48049ab803623e449589250a7e1d5406481ff07322a4c41787bb110e2a3c5c2844d14f217dc1f88c810b861ecc08988538656214a376c6ed0b821cba4b5cac112d5006e00d893092d73624621492392fa198c697490d958204342e28c61105921c605e89f911bd201e4e38d828fd3198c610477f87261b8c3a983f112b6268c2ba88810a2a2c1a2f6cb2b147d08c61c987530dc60c941f88d790aea1ff44688d83129a0dd44148019017a15dc42f823110a2204c4704575864a260a00dc01b125505fe23a884b19ee227c67e415b867603641b040858d8e137c607401b8036248202fc77d0fad006e00d887100be02140ad891702fe24bc1f886cb01da1d5449381f7144a25ac3ca88e2895f07dc285417f925e1b8c29783f10eaa12bc49385c31aa628945d4890111d6238c47485830ae60eec412896710ba2474526832d172605fa257c3f10eaa38544938901144a0eec1e888eb11c624744838835104a)))) (q (q (q (ReplayFast.packedGroup 6 0x300636e8dc497e71d4c6bf4bef8da230c24ddc2171375230610b88c090e30cac4384be38eae2e0a5e0c75119312e7e36c8d9e971f085c6984b518daa30f2589c217180105ee1a0817a83071b540c149eb8daa27aa587c6dd1b8d2bfe3a989f695cf0e646934a258ea2289256cc39317c528ee10e8b0e9103085c4404875842e21d2295c5490a55149e36f852691871b6c4614a1d8dba28ea259c6dd143900a625980288f5f1ebc4834a99817a0cac1a84a71824a01ba530c9970faa359c1a8819b002a22ba470c1f10186051244cc3bb1201215e48083d11221206636f8a6089d3150419283f1019204ec3a986e3159e253460087fd100a04cc4ad89a30aea2104470872d09d218c424248158a6625344c58a708c93192431146a787e21a9c4a647ed89a229c443087e788ea21b456c8a988f2b07ac3ca47c1864a2cc23b7c53314e109ce3f282728e67215c26147238ea621ac432899711ae2cc452e8a4d19220ca41958d568d4f2b9c3fe45798b1226e2215c1f101860b2c4c3435b83d62e3a00ec01d115d0b2e3e08144858307c44b6413b813e0e644888397122e0b041e989070d921c1c19a8433123e239c1ea83bd120224740f8813b06c2092c5f880c308c2150400f862b059622644f1897114e2249a09dc0c308c215041e98907025e1c7c273801f059603e436f892708ea29c4430886710da20fc575813b0909007e0258257006e007c5a842cb88c209ac1ad842b10c221ac433895f0faa253c3998a950c5619e433282cb0346066c2bc8171128510ae230826b06b613dc279858b0af21a9426a82ab0efa227c42686790e650d6e12787a30fd903e619a8389071a23dc0528bf1077a0f5421780f905e60d2e010828c82f704840bd80b086931b7c53487fa8583027c497839912221d4c2a0846112aa05b4483418f825e249c5a6813584d604d20b6c3b907a224745df8900813f063c04f8349122e1d4c497893311f21b241de891d065a0f4c48383d50802247c21c8b9f15fe249c29588430556202c160816d17e20d642728e1d023217440c680b082db0d840b6828c858309ac65b80ff02ca010413f8ba28557118440f889305820e8a0c7c09f0692245c3a9892f126623e436483bd123a0cb41e989070e3e10cc21583d50802247c21c874f01b237d41ad835f173e2bfc5d48927031e1ad4359852b10860d2c13a8249051a0aac0a785250ba20e6e64a849303c7169c38e418f94a632540c781e3061e09d4146814f0a4a14a42de86bd0e6a1c7433b8b1283c726141a5811d0bb2078a1a5c985108601bc2658b250c3d0d2604f84010ea624bc1cd891111f211841a4834d069618ac448894f10da1a9c493854912f11a9e26881830e461a9a1a4c09f08021d4c497839b122223e43b78979124e11d41a4853314e21c843c788608edf027c47c84010a5e1524493847514e22184436895f0c8f060c392863287370d8c47c8347077a24741cd8819102a1f9c48c892709a20cd41e9890707aa240448f86c906c614cc2308bc106c2092c4f2862b0b1615e444a876f052a197433c8646978314cc23a80b31bea29c461e822f10c209cc4af82eb0c65205e4c2816902c6010c08a806e82db01045d8409f902e027c47c816d1266245a0b6c40102da24bc3648917123e1d9c1de83d3123a241c1968aff173e249c5d4872f0b7a14946898e1d023a34ec0058bf110860d840a6814f0c3a0a34265827500dd2ea623088eb11c620944498a3f05832a54160862a973f1344299817e95ff14bc2a4892709a205fa0b6c4010dc6245c2308955120e09841e88901130e163446888d712b6268c432872f0b7a2e7c5d489270a4a344c70e80ff023a2bfc29186a90772387c1b0891d0016053c0b68cb695ff1abc2678aff06c12ea6268853313812e7e297854913821344493495592aa27da585c04302d1205e40b88f9080224445d48979124e14cc23a8b9f0a66205c5854ba9902e244447c84010a5e15244938475173e205c20088f90a92249c2978b0b92222c2c5cbc47509a20d8c4af89a313062e5c31c8ccd06521ed43f38272973f2c2c393c95f0e4e17ca585c8611122118469b8a709533257c31c8a9913050d262998461069125e636f811f068625e44f484e5001609e44c28ca28f03172c2e484d1106e2c2c3d88a4318561e0441d4b9789a20d8c43685f313062bac2e58dfa869334fc1a683491179291e19a8a469727099c12f800a948f0ef46a749c18b1a2e944c3481b83ea206a48fc6ef0b8d246e35a86568e4f1c9c319481b860e112240bc81b066a0d1c47c8363080224bc1cd86c907aa205c40c89010fce0ef448e86ef1232240c4934919866a152436f811f182a27a46fa490388c21344299847512060d84125862b13ca22442c5857912be2e7c41b49038a6602cc6fa8a71187a08bc43082731346333240dc6e3068e23e41b1809f08020e6c40d8903130e27dc489c90112130f4448349038dc6234446b89a3112a2c1c3968a950b7a19e433088ff0916172449348ff8a922c5a47ec70f0473235c44a8a94830713442998d9a81c715dc388409f87e2245c07183eb013e24741f188f914da249c0c1838701fe244411c892e91df0e1c08b891d118e23f421bc263001508e6299847515d621bc4a383c31202033c538418387c60fac48e8a6d124e1004135823908ea) (ReplayFast.packedGroup 6 0x10cc00d854b125e1d4c20e841b130a01bc462804302ce0dfc3db82a884070d8c0dd892f0dc60004488875311f2085c38f8433003600ec2a5820313ee1c44483856f191a249c2e5891d11de08c446382791122261431588c508b6002c0758508840723e41b181bb125e1b8c00089110ea6085c38f8433003600ec2a588d113462c1c2de8203046211a6257891c8463000447c803b1222085c38f84330036152c49787530376268c58385bd0406257c1ce82a913d609ac4774203962e249a0ddc3e307d624741f8891711f20004488892f0ea6085c38f8433003600ec2a582a9118e23bc13c8985118a11a4005409f805e002a03fc753042e20bc40588e313ae111c43a807f05ba06ea032c7290c6500ee118892f0076245c38f8001122223e410b8925013e1c94219801b08c2191c403892704aa14ac483884300ca080c3fe894d019e389a101c9250ce2000448882170e3e10cc47c801b064a0fc43b3809f12b6257c4d1887515b203fc29285bd090618cc39a86a10dde080c48e80cf13f1080e4a68203100a25c423e84f2890714942e887670cee1c8434c8983098a180426784930a521bdc354871c840719c410b894d100a210410186310e4e1cd2101c633090619dc6ea40658002244412a890704a2096410b871f086623e400d892507e2027c2f587330ffa20b44a68a99088a111c067877500fe1f6c3fb8c7700ca080a399c3f10002244410b895b13462b6407f85250b7a1cbc393c6ef07822472392c2170866006c4928549124e191e2308807102a095406784eb9c4e241a01dc03b11f200044928911042e1c7c219801b08c225e44938d3f0a6611d4275825904a220e44308de911be1db201dc8f90002249448882170e3e10cc00d852f0a92249c230847509d620e44308891090a290c46f8d290c5600ec128876c89d711d410b886d12be191c23a82170e4e2e5a118c9250e4a245c0008911042e1c7c21988f9003608c426889270a921354269832507e21b8c3a9809f1c2e118447e87fd100e196c2758dba8e4b249439288f90dc600044888753042e027c38f84330036118447e89790cb6249c69f853304b209444388bb910bd1c9647c86e3000224443a98925042e1c7c219801b0bd614bc2a4892708c223f45cb84751772198432d88390902290c41b87328c1f22746c1427384e6211a2e5c7530dc612bc414856f06ea19846488327042e312c42387e50b962244694860f04a2217c5e8817116522142307c8910ffa2b8c31580b31b79172e40e895f13460e8c4f58ccd199d12be193821711a2235c40e895f1346260c44a83a313d6333426c8d29046a1caa234c04101d605a201ec0eb007906fe04285a30ece3254467894080030d1c0df871f0866000447c8925122e1b2c07686d30036152c234892f0b4612ba234c8f9068e06fc4928001122e1b4c1f886cb0e3e10cc00d854b01da07dc285856f0dc61d4c10281690e220794308860f11a223744d188350e5a112433b83030d32196467142058082337a000c347037e1c7c21988f9124a08142a3854b0a0a000215ecc950e3907a62528bba837f1b3c64c8911037e1d4c49783d3120e0ef448e83d51202247c47c813b08d2245c19684610556202c51a8d6d04e209bc0f48821112a213c3158a9509a6135412b8665132107a6155882f027628fc1d2817102de0af422181f51bfe07a412b8774857b0c1c15e87a1152a1ed44488e13130511a63a9892f0d92100419a8919124e14cc23a8461059e251c4498cd90edd0b3e44f886f0c661c9460d41e9947e0e941488293052a05c40b981950f3a1dc44dc84690cca0b3a0dfc9111932172c48b81e9125e0ef448e832d07a6241c1ea8901123e04ec1558461105e202c4718447088a28d466681bf1bfe1ecc709898311222a54163862a83d3172c48b8c9903d2215a3c0c599092507a6371813b12da261c0f481f511a223744d18835199a275c4aa893a8b9723e44888401193223fc48e89c118b61ebc48c86c90dde0cd41b189270b961cbc4cd81828b97118423a853309a21bbc47c85cb120620b4417886d1346251c449862715d6333427784a50cba1e02481c13b088a111c40d83051bfe1e743f28902938323e448884011382246449349c1925e23fc48e86ef1382215a64dc6610c4d23fe48888ff142b0ef449748ff9932244447f885792aa215a47fc8f911fe249c37189c091ff1b8c19a84010a923054072890111fe261c2de8a14993332644888caf0ea624ba64cc3eb123a244444c83eb123a0fc448b88f9195e24bc37183e3066e364449389c189a214cc23089c098d3070404d8d5498c3194c404c2470c451f661cb880911c106ee3ec81bb037e1a8c1b84c5b92020f54488485790ae241a47dc3c3078223ea5b0c30516c130fe1ca8c3e952f1d5c54b401f817e007a4b6c75312d9313e3a88c9c9397085c4e54ac387262b0a51ec21714792bee19e8d8093e71b544f94a078732281a298c53115f52d1636e8b4494231b7c5084c3f973e31a254bc399152d05fe36a817e8c4b085c3124c3d8db2350200fc465003d15d610b8574921b1b644864c3b867e353a5c3c573187d1a7634e8b869873085c6df4bd58d8e2f52561c217158530c61cc8c3a85831d4c160463b8daa18ea3bfc6d10efd28f62988a3c983b1b5460e4c2b8eae326a3fdc6df0ff5)) (q (ReplayFast.packedGroup 6 0xab63a9882f12ce27dc48442a38d9e04ea098c9b3105a2d8c480401b8bd624bc37187530002006c48b839707e21b4c151891108360c9449382ad124a151470b87fd105a360c4a68a7d088a0964128813103d607ec3868c36855b1b4c27442a3922e24bc56f8001072e1fa401dc1f11131006e49782ad1222006c01d42a187321d4c57f825517e623741828345106a07ac53e403b8546000200dc001125e0ab44888483120e00ec36f85130bd612bc4928d250a8a14a407f87310ea6120c1f983f5073207c406082a1018207c41cc801b158912be3a980010906241c1cc85411bde1cc201dc2ad122224bc000803b05470a8c480875304620b061df890685471d4c15181be8463095447a403b924e000424189070bd61cc423a82c10a760e640f880c1046200dc00d82510075120e1f983f507321d4c57f825511ba0d1441a8997089a30c41ad42c18a760e643a9846109a229ac5dc8722855b0cf4497848304e6144c16089251a4a15143658ded077203d4070890700162fc43318aff04ee0ab446b8d2b112a307c60b42c180021b3c09d82c1113109ce1b1892f0dc61d4c38f89270a0a0ee4483866315fe234446b895f13462254583872d0b9233344f586290cf2189c127845f04e5120e19e892f07c601944938349146203fc23e89251a4a151407a8dec88fb1b3c3718753000204ec2a0842b113101963678753000214ec23a83b9120e2bfc468895f00ca17ca234c78b10aa130a20dc3f10ea630fa165c0c105962f020f4c75303d20dd61cc81f101822d7a0f4c32707d60e6410b86e30ea620b4417881d134624f44b383a5160e25bc1ba89f1038a157c05b81e8833304244ad886d03310f6e1f883990c1e2e121d6c0c111810e161cc81f1018235ea1a2caff060e23743c3899718610a86150882f0f7611340a082a9807224ea150c25104b21d4c150403b8a760e6423a803b007208c2151c25104b21d4c1cc81f10182111c41782a1927a259c1a883751922312c195885e8463085c0a58abf0f721a94436895f00ca145a01dc3f307322f2c5ac88af1579006e3a988f507e60fd43718399006e00e449d8b59140e30c401d801b12a501fe1cc821700fd06fe1cc81f10182281422341bb9346256c3778bed1469066662a8a88830f00b4660416183ee37b2087c6e30b8630aa03fc5c31859006e330801a8077085c61888af17f1006e3528af11002196c2ac859080031c7c2198001122223e410b801b007606ec03f854b037e07d407587670b461b1c12589110392095435e86f70df2241c2838493062e2a040c3829f130901fe497800112221d4c0dd88f9042e1c7c219801b0076152c27385eb02c224741f5810f122e24cc03f895b134628d4583877f01fe16f4292892680ff0c9c1f5825104b21b8c3a982170ffa20b4468896f088e1c440cc807f01aa080e04c884a821f058448e83eb125e23e40008911042e1c7c219801b0076152c1b18c8d021e249c2e5890082c3000447c8911042e1c7c219801b007606ec1258255120e0c5c11889171266080c49787530bd60aa42678161000e0a8c0c382a10ade34ac41482ad11a209ac4ad887485430004499892f0dc624443a988f9042e1c7c219801b0076152c284850701661aa44a686a70ffa1dfc4934187805211c425882d682c3000448882170e3e10cc47c801b0bd624bc101803b0376092c12a8907062e08c448b89330552133c37187530a9607d41c286ad0d621aa435581610ade16542d088290926234433682a715ea195a0b0c8f9007607d40008911042e1c7c219801b0376092c12a8907062e08c42a58509005205840058471068a123426284b105ae0eb415088b1130a185a0b0c03b11f207d40008911042e1c7c219801b0a96142448b8933037609544838317125e092c020846d02c20f6c16b4161800a152c15382a1092626140c38a53025a05821edc6590d221a4c61081e50c3d0e16285850d19c616542d080290cb2124c15382d685530c943718753042e15d44c7884b0ffa20b403f894d0332111a118c54b118e07d411882791a2e0a3435486b7040908c64c288171c0605a2101c001122206ec12a8907062e092c47c82170e3e10cc00d803b0a960f8c1f88917118e0cf40fa89050d521adc66f820518220e1414641f581b6381a0ddc001122207d448b832507e223e401d82170e3e10cc00d81bb0b46152c3638989037e072407380eb1b061af437d871700161ff4283891d07b2096c40e8029062e28fc14782d683eb06ec01d88f900021c7c2198911042e006c2d1854b0d8e26240df81c901ce03ac35d86b30df6002c1ec827704b630ea0e4c5a30ece2f5470c894083770004488892f0076085c38f843311f2006c2f581bb0392240408789171266360c49e807e821f244410b801b0b4a152c07388cb17ba08545ed810f120a05a408b837f0082010c0058afb1876096c1ed41c9837624bc371800112221d4c10b8203122e24cc1928d8310021ff43c1857b0b1e256c4d1883111ae21d456c8b070e5a111c64882eb039207d44dc420391f200ec0008911042e1c7c219801b0a9632344938363037624bc3a98203046227dc48383170b96247420e841b118e261403788c50086132c3a5800b004a05a2118c8f9007600044888c8d124e0d8c0dd892f0dc61d4c23488f90076000448882170e3e) (ReplayFast.packedGroup 6 0x3841af800b13d209dc092842f00d6011462240f980360f5448083d3120e0ef448e8caf011e24ac3aa892505460b2a047c08f0e9e000400d83d50d9203f4097871f086603e42d184dd0a8a325c283848f098a12c4501806b063e1a1434c40f98002006c65783bd123a0f4c48383d5120207c40b0808f0e9e1bbc07e812f086624942a0846101860a8418283070d9e03e42b784f710c221ac40e87d512ae0ccc59b42a1818611842a081f10dde110c4178947054103e64928461077a247437783d512020f4c4838caf0d921c7c18182cf0e3a196464a866b09c617442b6816b01f2245c19683a51042208c44a878903360b1431640f98d920cd436f8c0f0d8a03e413b8622859f0ef448e86ef07a6241c1ea8caf0e3e1afc37b86f90e2e124c26286990cee1a14035806d05fe0894501861b0b7a148439a8a3117520cb448b408f80360f5448083d3120e0ef448e8caf0d9203f4000812f086605844e2882d13460b2c2d184dd0a8a325c28384ab09621d9c5e98a030c2a023c2de8d010d310b2e00089c5105e251c37789250a82118406182a189e61a94155416180360ef436480fd0a26000438f8433072e245c15186df124a349460785a30a8a0d7c0c38277148e1aec0e440fd924e000407e891107320a8449581ff0eaa266449382a112561d5400081ff01fa24441cc801b0a760f041e18907120209540b042a18036000449380fd12220a8448e82ad124a1bbc1f583990e3e14143b382cb062e19c41eb894112021bdc37c80c1092625bc26287fd0d32257c33b8a848597249c488891d064e0e64483825514a21ff440e83a3052a0a4c12a8a511006253c3148c391a5219945e842c1864e1bbc1f580010732006c1ba890107ae241c12a8a510ffa200c3c1881d129e20c41d18e0908890ab62688dc11a8d0a8607e8911124e0a84492801b0df600041cc83c10786241c480825501820d5c401894f0ece250432c8628854300041cc801b09a2368c435899714ba095409dc3c1120d03f600089270e3e141400d8707027624ac0ff875511ce0ef41e983d5123a241c4808b4f11d623a441a885d1116206c22483050b8614ec23a80fd0a3a19e408389348277006c00089270a7604bc38f8433054224741f586ef02760f4c1ea8907120207c41568917072e0cb40848aa515120c14183880d102220845318a3f074a05240a2829302de025c5f442ad8ece168c3648335055a07dc1b0850f04ca11c43378ad7098a0a041c488f71086357421742ad866a1d9c1e980f501c20d7c0058bf704ee1ad435982491282192c34a82b318ce0a3209dc2a1123a0fac00d8001124e14ec38f8505124a04ec1ea890101861dbc4358947106a271423a82ce85430ef400d4273968233ec24041e983e203044dd4131818204c20b0c5c3018204c41ab88051006222c4a785fb08fe18aa098ca8706ad043e296899f0ad901fe333865f109901962bb84d31631006e4978001003624ac0ff8065122e0e5c1f886d30fd23854200807f12222b7c48e83450b8230b203fc6d307e20e5c0ff86e30ea60c9453e8c21185a302441686610cb602dc4554065803624ac49780010e3e10cc032891d07d601fc36f810f124a04c40f48e151222240436580f3181d04c636f8001025e1c7c219839912220cd436581bb181e03d407080f30016106c1ef410f8dc6000415183f880ff24bc032891d07d6000400d892b0a861d4c097871f124e14142a8810f00fe30a44808911124a0cd4079816080cb000400d892b03fe24bc371875300ca04c41398e1512020eec488821714fa30b441785c112ce2a5c67f8c9116562932139c6df067a00042a186e3073206ec68b8911083a01bc1dd83b900e224044838bc11856198c46888d3134612f43678b3e8263019400d892b125e0004493827300fe2442032c33d0002006c495854303fe24bc38f843307c601940dd81311222085c4d5848309ba241c39886df189e0b2c2de829f81fe14b2098c33d14620d2407f826508fa04c449241bb80020e64151834912222494132813181ea1b2c1b040658002006c4958543125e249c08780651202244424182c0803724bc3a980010bd6006c48e83eb055a249427481e912221b2c14f89170da60cb41508a89124e34942a281bb02610a861f586e30ea6202c4ad880d103e259c41688e5074a3244526882916c62c1c2af8db6853f0004497801b123a13a40f48911055a2494097871f086612bc14f41e987d61b8c3a9821703d10a7e274892f003624741f586e30ea6000438f8505053e24440f4c1e9064e0a846d28b7b088a07ec49d82e105b617b4396429f803624741568925125e00040978433053d13a64978433000204bc00d891d055a24941cb89170732244438f84af053f0a7c483866315fe235c44a833507be169407986cb03ee143c22d8361049618b2257c3350d961b7c26e8545181e26cc07a80e107be0d24005841b84ee23dc2178c6715050fd622d862c853f1c7c18b86cb066a09841b080f501c2002c54582770d6a0a341248045053e01a42178b4b13c10d1619683eb0dc61d4c61084470cc21baa156c461125e0fac371875300020a8c1568911042e07a41508b6f14822dec22281fb11c62e02156c6cf054624bc3a980010a8211845df890107d60ab45bd8447088a07ec371875312aa24ec66689a118f9))) (q (q (ReplayFast.packedGroup 6 0x2b3a2c9c493092a26e2295c91d0e0200ec219812f11e20f8c000852b087e16462f58911122e0fac2bdc0c90f8214d408487fe8a5714ac1f689168a5714ac1f789168a572474380852b0bd600ec219812f11e20f8c00086cd1222245c1f580c9064a13445fc894c8a570f8c48e8701007610cc09788f10002139c29589870e2215bc48087610e8a1a045148575883624e420e452b87c61d8451487470b7a14ac52b8071083514ae46e899711a221b442287c1121d00ee000803b126113ce3b085db0e7613a6511869887e31d842eb8077898a16a423e403b87e210e43ab874f007624741f2807707c6245c49580598dfa1bfc35986ab0d7e1c1c2198a6900b22d741c5892701fe134429a8bfb024111f63a4861b0d0224e2217c9390b522592216c5d70d6636521f8c0770d7e0f8c21686e10d661aac1c483f108fa249c4958ab3016610ba23ec6bf0d660e2c5ae86fd0dfe1aac538812308f912be3dd8a7888fb10cc09780ef9646124c1a48bf11086132402a803f06c2024c077822887e30f8c2168077000200ec219847c8243124c49380dd09a20d841f8812117e111f6383847d0a6a249c241c5eb1ae2016223ec5eb0d7e1acc1c48a69123a1aac3838d7100b2249c26882fd01ba10be140836080b31bfc37e84930d6629a435f8b5d056a0e2c2eb8b2314e2048c02c83490e92210c5f8819300aa0f7c34382d680b31afc359838b16ba29a437e86ff0bae2c8c53884931a46240442184cb04320164049442d80762474215c3e5122d10762a788cc88371d843a387450bb6370a03bc001126200ec48e83e507c601dc3a787570872000448b892b066a1b745148ca507d61d1c3a284d10a6a176c34084018cfe124c1c583f180de04bc07f8ca916962fec48089390b520ebe02c81b480ef00ec48e83e507d20f9c1f18076848319343114077923a0004120890103e2030c5d0858d11ba235c46d87d510ca222c0d1819d175a05cc176892b0a7e0a842fe85cf00ee220a176c5eb07d5090648b86dd123a1ba4120892b03fe14fc2bf89ad0b7a0b963a382a38d161d32120c9170dba0004273812f048217ac6b88745194a1a0433f8939092613142d4854f0c3d09062f5837482f3048c518403b800200ec1658001126210fc21c8757066e0f8c1dd83b902f1075e2b589be82f30004480892b02f20fac0b584d10a6a0ebc5fd80ff0212245c50e8703048105e6480892b018616341f5819d13da2eb2071c77500e21e1a01dc03b066e0e741f1800115be0a8c1cb82e11132030c2c681d70a7e27bc15087bb110e072c65685fd071603fc0a1807d14ae0bb4172858d0a7e030c4f788870bfa1eec0a1886f0542038c559869b08f62baa071c53f018600041f886670cbe05e40718c6c82f3237446b87d510ca23545538b6902f21f2c03f43f18b1a030c38a886911ae236435084d310ca1f742e78b7d136d075e0008adf05460b8444c82cb0b1a030c15b833707c604bc0eb8513175a21ac3ea819d02d60ebc4988d710dba2fdc17cc2f90e89075e0c982b707c60cdc49886dd09660e241f88401075e075c055818b0ad635c43a344018ca20902170c397122d0a8e44c858d15be0a8c33189ae85472b7c18388990b1a0e7420082e1038e1504151440185be163406188dd0faa06740d181c305921e743e281790a8221a21f9c7470b7a29121f8c92b124e1b6c58e43eb9ae20f6e514892686eb35c451443458a820512170c0e316c2199c38a42cf8d5235c43a242cb8e0224c2160c1c300ea295a151c42b0d422fea150c9ef110e315a0e4c96701c61c4438a8aef0dca12843bc40e38dce038a00ec01d14b906fe1998293147d06ee03d893a83530c9c5fc896e82c31dd4457824d069d03f619a8d90811f0dbc1b8827104de2a7200dca7d088a07ac0fd830516c21e1c46e899715a50006000808f12220e6410b801b086606ec48e83eb0dde0c9c07e892b03fe1d542a18b85105a20c440e89a30f7a0e9451f8b670e5a1cbc653864505ce17040b081a9120e2ad41eb8233037e24020d4c2b705260f640c9842c82c302dc04d814481fb006c0b080fd136202cc26e85a30d8e1514283808f122206ec48e83270dde0fac0008399042e04bc2198c97058212ac3a783510c2a2f4c3fe85bd0bb206a411289a30e6a0f6433b83188377023c488800100360f0c48080c103e20f0448386fb02c20e6407e851304aa0d5c40288030f06298c3c4894f106206ec49587550a860f6c5c28a07028a0fcc1838c6910b2066a0ddc54503910586000808f12220e6410b801b0e3e10cc49289ab0a8203240b0891d07d61bbc1938d470ffa20144018783103a25c44a78831074a0e8c0dd890707ae24040f8816f157e110c01c827385b624ea0ddc91d0bd624444928707056e0a541ec81930192150412a84611b4613dc269862d0cca164a0b0c01b011e244449280010782241c064839904aa118464140f99aaa044c14887b107460ccc3b8408f80360f5448083bd123a32bc000808f1256150c3aa81ff0d9203f438f843301f205845c1882d106220cc3de883d1116323c13989170da606ea139c6df181e02cc07a80e1028a002c07f89e883771bbc4d187550e5a1cbc4ad85431ada28d466686310cf209bc080827282c303e400d83bd0d9203f4000812f0e3e10cc1cb8917066a1b7c0dd8c0f01ea) (ReplayFast.packedGroup 6 0x247458983f101fe365421c46eb8bae1c046d686cd9ba229ea093c761025e049c297801d1222245c10b80c90f820c943fe8abf12b61aee01c8037011d100e3a187470d0228b449c8402839314fc0e446a78f7e121234dc41f071110f637484d1065a30f2155c757087901661558059125d19a614580928243314c5ba4059803a24041dd891d0dd20fe4495833516ba19a42898535066a1b740978bf701ba0d844808b5d12720eec273876100b2109c4ef884309960a2c2a780930366187a02cc7610dba04bc5fb833516ba01646528745071619fc090466992021b7449386318bae36bc2bec7610bb10aae497801d0002240448b83bb07a2247448386e9065a0fe415584d10a6a2edc544880b103e251c1d183a5052a0a4c2af81c50af90aae00e891d0dd20fe44958001122e35c419689010866249c36d85d707e210e435e86d7055614b4405894a8873175c21c43f1803a1ba41fc892b000235c41f883da8807100c2cc89648c1f131433984f28bdb1d5c495874f12021b7449385d70bda10942ec89de8bdb1d3c1f88a288bb324e44b2842f0b32124c37e84028afb173443d8c5310f115ee2a78618887b00740ff83f9088e1a8c551443994f619fc17f8429127207641cf849309c6339a215c53f1255072600e80010391101e2f580011ae1100e3a1867f09260e7e2d48402839307fc2bf83f9088e1a8c34d86e7105a20bc419895b0392222c1b8887f18b204142e742ed927225942cc842f1ba10b360ff8d70839724bc4f7892a815b0c9c568407383e2030c0ce401d803a01560008930804b030c3c6814b018607c43c687d511c206740d1807318d1007600e81fb03e20094064839900aa14d410b84d1039610ac48083c3123a0f9c6a383270f4a1ff4402897105d900ee1c5853509a2032419186b115a215bc4b1401d804a0e6402a857b019214d410b84d1039600042158a7300760f8c48b86dd003a1d3c21e87470b7a2d2407f8103096624741f38d47064e1ff44028803157e004c4b887ef129e127c193821713061bc4379839f128626e4245825100e622cc16686690c510076012839900aa15ec0648535042e13440e58001015a1eec3de893d128e20c45988d4713a2113400e82df104e101a056c02501920e6402a8535042e13440e5814b015a24741f38d47064e28243fe880500f625c43d282ed971a260a056c055004a0e6429a80c9028a03fc2bd84b3122d018e3ae85e280ab00042158a7307c60154515892680ab0f8c215800114e6018c02a81ff1255018e29f85ed124d01564938439000210ac539802501920e641a383e308661764031874f122e01543dd893d152629746a38581123a095447d405598021b6c3a385dd0e8a19fc24984c90bc228ac0978145029603fc019838b0d620cf45e685b300aa0f6411482ec80c700941cc8001015a1eec3de893d128e20c452e8b311a8e113435282df14d600743fb8827080e018c63b40ad804a0e6410b80c9000206f40a2814b015a0b7c03d87a51aaa295c54c832b09aa214c3fe857d0de2260a056c39900221134417893d153202b459845d987c600042158a730db600940648399042e0fb41f787c10ffa20144af8a63028a0dac2ec874f0e8a19dc31a45d9873203243e0878310620c9455f844d00f61e2c3f98c7708c2201a21cc3e3000210ac53985ec85db288c04940ad8652293a012c91100760bb449782e108720f8c1ea86dd066a0e2c07f8389000229cc219812f04ee02b42f5853f0452009436a875b0c1e1d1c44285bd1979009619a86dd071209dc5ae86c9000229cc49387fb164636bc1328361004a1b7442185d90ba902b636485ed12561d743a387450bb604a405682410d890bb6176842b0c6224422d9c66f0b6627f234ac5690d89191e0ff80c311c22dfc295463187c618c434680ff00021b74539853509a2144c3ad83d50e8e2b3448085bd0c8d1a3619a8a2e8c6318c448b464783e2030c5a4463187ca171a2f6ca2b12550bb6493842b05da17b4488461789a613c22f6c3e307ca17b2307c7470b7a26942f9c3d5120117b6364800114e628ac36d8433025e245c3ad8c010e8e1d142ee867f01df0cd4518812301dd17663ad868d0e8915e602982d68a5716040ce442b807624ba176c2ed12390d1650a891085db244450a803b800224c401d859108561b741f1852b07320324176843f0af21afc380891d1a8e201453183450a6a17062e08144868b14ac17685790e0224746a3880514c610fc0648399124e10b407f83448af310ac36e83e305da1d3c21f852b01920e6410b87470b7a15e42688535169203fc2ec83e3085614ac176874f0af20e6436e87470b7a085c064843f0a6a13445a480ff0396176c00085ed03531ba40d445ed8dba0d8c48e8a57143a01c417a806e8bb30f9c259891c8af317ac00083ea85db14ac1f182ed0dc21c0448e8327042e0e6452580c907e213440d443f18dfa1bfc493890107e2124a0e5c1cb0af1172e6b5882e837b06f46be45c98ede300c0c142ed8a560e6421583e300020bb429a8acf0ade16342bac6dd0ec21d143408a2909ce04bc2ba89008b8303fc1c5452b80762442215c42b007614ac2c8c91115ce24aa2bcc1bd038e2d22295c91d0e0214ac37286e70bd600ec219812f11e20f8c0008911122e0fac2c883ed07de14d40fd843f0af2)) (q (ReplayFast.packedGroup 6 0x16340618025124e2eb443587d5034614d43c6814b001e007441a844300f613444308575159a02e414f891d0dd22a4416484a7048d0a7e36e8703083e15c205cc025159a006c0f8892f0b1a030c4938bad10d61f540d185350f1a052c007801d106a110c03d84d110c2125405c891d0dd22a44164824793060ccc3cc40b9804a006c497892709a214d45fd80ff096615d2012c0250a8215d436e85d7173a1bfc2498701003624bc0c984330172277c39e831907bd02e6380891d0dfe1b8436e85d7173a144c2c68363018607c400e842d0e9203fc092868117f6238403786a509a61ee43dd8071017220743e7896708860e8c5d5871305b6190c2c940258a8215d46008a29083e109436e85d7173a24bc00d82b50926138c01286a5053d0096497891d0dd201c4289858d06c607c400e80b90886091c32c871311a2237440e802505b60e8a123c3030326139c219812f07be0f742968335048e048c16a805316d902e6374858d018607c441780b90f9e259c2f6c1a3094e1c4a2d9c4e30bae15b46828188856b15d4514841f123a30040388513003624bc2c68363018607c400e8495056a1a9419984f110d620d43c687d5004a110c0a581a3060a167e0078798856b125449785751452107c48e86e9180201c421286dd0bae2e74289801b0b1a0d8c06181f103260074219859f096a12dc05c844306060f7c1ee8247099e13942d984f0848f0cd4362852d02462e4c16b8247056902e6374858d01860074416882f106220743e787bd07462eac470894709e202e42698da70531167e4978a29083e24743748c010996175c2c680c303260074219896513ba0224682859f0972116c1ef83dd09ee16ce5c98861161a0b5a2cfc65919f115ee00e859f122d03c651585d70db603c417f8b9d03c615ec21481dd0a5a138c249457b83c61b6c2eb8b9d1456124c2cb84e3075615b20f1c66f03c515d600d801d000204bc48b857514e615ec2cfc39f124e0ef429a81090db2247419687d88af71b6c2eb8b9d0736165c0874013922e1b5c1de8a2d12220fc4038832500261ff44ad808e8aeb24bc48b801b003a15d448e843d0a82037214fc29f17f503764938917123a0cb42c680c303e2007406e86d709e22184435895b0f1a1aec0a54575922e006c2a0841d883a249c24fc4d102122fea20ec7010b1a030c0f8801d145229ec516867700e21b5c06e8bfb09e20414430886b12be20d43ea84430346107449d82710c6910762c680c309e221844ad86d700e2198c54886a30096023a06ec6d70bae1b6c032c01d099e1a9429680ff0fb1006e06e874f00360b841cc801d1222240462d8335125e0eec1e8891d120e1ba420e842b125607fc2bf8064883b000406e81b38bd635c206ec01b0732037462d892e81bb037400d82e1003a1644215890112560cd40ff87570afe0eec1e8891d120e1ba4032c9ad0e22237446b88db106a21944458449017217f4183830500ca02cc1b0824b0cc6118454640658dd21c4446b886511a220740328b1916fa1a941d281c51961037600d82e10732139c097891112020cd45ae89390dba10745fb805901ba16a42cc81b306c210e4265831f0cd1107636e863080b315ec2ed841d00dd006e00d875b00b224021a9c4270bc5016600e801b000229cc02c80c90aea167c215849f0ade2a4c41787bb110e16cc1eb83531b9516ce2b786dd1256361460081ff035606cc5ce814b088616f401983030bea12ec049449f8b3e016400d83c307ae24742d983539a8e1ff4215880512e20324531878310622074193801d120e24ac49381ff06a636e45b484d1088601ec0818107093e342a2d9c59f00b2006c1e1891d1a8e201453189fd0aea1b744958c951b72138c2ee829e8b3f240400d85750b5627f436e8c950ba61a1c078457580b20d1c000801b14e6007421989010aea16cc2f6859f07861c6c1cf84330db6124c33f8b9d0e8a1784231c94508520bcc23145ed868e0004539801d08660e7c0bec6db078627f42d9866b0926230c27185dd0ada1a043a3817d085115d653984e7025e16ac1e189fd0bda16cc33585750d6e124c2e9856d034a15ea2bac5ab13fa0f0c2d9866b0aea124c10485d30d9a32922f6c6db1456175c2f681d30d9b03c417f84288aeb16ac4fe85b30cd6124c2e985748bdb1b6c2eb8575932603c202cc0591221118e2668698821f138c2ee810e80b3016448042ab8db20662093c1d3085101661ea801b925e01642c8812700b22444064801b0a6a0aac23181eb020e1ffc2ba42ab9222006c36e882d10da0aac2de818288c7244410b80c9003614d426885eb000217b423a85750ffa201443689710a2e29ac5d68b790b9a118c3848c348aeb24043b086dd1a8e2474380841f0e0632942ba85a9092517b6273812f0036144c2a785350ec2007456784470ade079430c861f119a174c26284398dba124c4ef86fd0835006e49386dd003a175c2f682ab088e07ac00d42ab8ec220bc49e89011a8e10e448e401b803a111c0fd81e5088a175c3b086dd0a822b3c2b785770b12259430d801b098a24ec16c8a710a5a1af427186cc824f016409341c98eae0aac0e444398e02100a093c1270b210fc648887c1122d049e1f8812712010fc600e839f924e24445cf8916824f1d8400e84330a261b6c2eb812703ca0e7c3758911122e) (ReplayFast.packedGroup 6 0x1ac03889270a6a13443b086a902722e743a380dd083e240448e81f10b1a006c3748a9110c221ac331866113061e343ea83330296167c0d14139802e249c090c5bd0b91031e0078017124e007435486ab0a6a127c480843d123a05b42de8bb7065e1344422886f128e0cc409087f5021221dc409836d12ce20d43b085db01f2086403580710d46139c0978139018e1dd4138835b00b2110c2b78309031f198c389416d8ec2100a09cc6d9021214d4268801d108a2edc5a4887710de0cc41978813128e04841b682710f2903e60378a2d11e5005e0078017122203e4064892b0d5e1aa4273812f0aa614a423080ff148212ba07cc5d70d5603bc3b08a2903ba29ec340806f01fe1aa45ce891101ba24042308be681df1abc354852c802f003c364892f001e005c3648065803a24ac20d83f912021ba41dd891c802f019400785410ec2175c3548b9d0d5629ec3408c0101ba24042c680c30d5e1aa4296846101fe005c27b40dd927210bc3c0896480cb003c36480ef00ca03e44964065801e1b24497800f0d561aa435780650ec2144c2a08917083a0372077c0ef125d03e649580ef8392245a032c76114f628a434085d70ec214b40ee806f05da2402027c5cb088d006e0618c9e801f003c00d804f0eb600964958581085600943a780c303e2007449781cb054220bc44385bd089217f40418065123a026e3458ae480cb030c5d086e905fa234446e86a5103a1f541d181a317560b6c15d893a809f101c00740258e9e030c0f8801d05c2111c417875b0ec2072a007c5410036003c02782e107322444000843300ca29cc1e9833516ba030c273812f004a19643358c9501de107c15980f901362aa4493409b93be1b7404d40f98dba17742b48a8b0c921b12077c6dd14d21d1c3248694804b0f4c495833516ba1b740c984e7025e1c741de8073084e277c42180250e862e7433b82b3013634344938acd10c211d43c7409b866a154c29385250a462fc41bf86c1188a09246914073866a2d7436e8b1f07161d1c3a281df0cfe01bc07785e280cb003c027892b125e1d5c1cc891108c21f0c0b68663120d013e00782e10002013c53980b9048e132c18f8c951ac20e6a027c00f07322444170801b018607c400e8001086624bc2c6804f0cb2019420f89df123a01c437487131522234446e88d70d4a134c26a881d0faa21941d181a317560a5c27b4065866a1b741c580ff0076134436a8bad15222184370886d07e500ee2f5803b124d013e00d800f125e16341cc891105c2030c0f88193003a00042198065009e109c20f89df1086247403884cb0dd21a6433b846109ee33ac435886712e2198432d87d5129e01cc0d18bab0c5605c40b989b9002a217c119826d05dd013e027831f062e02e438083de80cb24bc1cc891105c2000421983030882013c20f891d08c22efa027c5eb066a2d7436e8389071604e413580ff0cee0a041b0863b031e00ee1f58701090500963a08563162216d200bc86311c1003e00d80251256160406181f1003a005c49382b5002e249c027830309a2003c36e80010036009420d8a73125616042198193025e08a421580c300762e743a38743083e277c33b891d015a0b244888493066a15943628bf70c4500ee49386dd09ce158c2f185b5084e077c588868d00762442027c01b004a106c4958581018627f432c8bad10ce253c54a4017801e0d8c000801b004a106c539892b0b0210ac06181f1003a144c600807100ca110c416882f106220743e7894715261ef429581a3154213dc48888e10382026c251801702261ec43cb804f01f2171a032c0010036064c012841b14e6003c0098065001e1b74000801b004a106c5398747083e24743a18677173a064c0098c0100e224ac2c08433025e08a421580c303e20b24249855509c614b407f88e10c8e1eec531816f0f9e251c54981a3154213dc48884a304590b2618180710b02030c0f88495095a12dc049803302961eec53187cf128e2a4c29581a317562a844888173045b0f4c483830505920aec3f889b880cb0c0c000801b004a106c539800f180224ac2c08433032604bc114842b018607c427385dd0b6a123c25684b71622024c3a0803302961eec54980ef1221004e36e89fd0cd6325427185dd0ada1d1c1d5822d00120d043118b90801f003c00d8025083615ec36d8001083629cc3a186810e8e10cc097842b09ce004c21481dd0aa61492009c9170dae1b6c0f8801d00ca004a007c4330036064c012841b000229cc2bd818509ce17742f08c950b6a12b425b800f0e820d164218698801f245c36b86db0002106c53987071256160421580c303e200743a2868100de01c41a2882d105e20c44ad87cf127a1ef40d183f10296003c50a842c868b01c436b841b0e0e24ac2c08433032604bc114842b018607c400e84430606024c019814b0f721eec4ad87cf128e2a4c0d184f7068a005c216c91d065a023a0c2c6db13fa325446184e30bba1a042b68747075608b40c28428883724ac061801d125e072c4178be281731b744ef841a804b15d4000802514e6091c00d81930aea000453980b9124e078c06181f1003a32541cd84390e3a19fc265856f0d320c0c15ac443105e251c5d642478dba165c2e989fd0d0e1d0a05cc1e3053e1b742eb8a2b173a109c1cd85970b65009600d81f1125e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26bc182830715821e1c46b88950faa189c3148465049e0b143ba80b50345072e48081cb122d09b61448ba28397003c49580ef03e2072c48e81c90a763174137827108ea1c0400f81b90dae003c49580ef0e3e35c449286cb0cc607c40cc87b90f9a20b444888d1028a052422186290c4e02cc05a8039058a116c3b888b50f3a06dc13685bd038a067c150856f0d6e143a150c70101f2132c09a83ab11922e743a18d2b09261a1c4b28089097109b623a86d70a3a33b443b867d039a1b940cb8712826b1d1409a8746839324944938d250a8a31fa0dcc6d7001e24ac077871f1ae207c41f183ed07de0fac29d847518ba0da413781b9007205243dc886d1a3e296428e41b98f421e1c43f8775016a136467b8b490dce173201ac1ff03720722008c035002105f60078925120e05f436385b104da196414bc75b13f909b61ea891104aa0f0c48e895314a107062a88bd482fb241c0be892f038224441368701052d09b60be8907125e070448882550cc609b44a9875704aa198c5558c8884db241c49781c1122209b414bc91d027b0c9c09e426d925e241c0e0891104aa198c1368927083e1b7438f8d710e8a19dc31484751a3e2242136c41f04a724ac38f83748373199c32f83270dd21d5c1838305058e16fc52889ad0ffa1e0c2b9881d106206e44dc424d908e1b9c6244161915e05820e4c6670cbe14e43ab81ff042e0c1c18282c70b7e07243fe88050f0621b4531888b106217ec53e8a57038e147423d814883931d5c0ff834f18621a8c42385731359004629c875703fe07240088c6e839314e43ab81ff042e0c1c182824d03921ff43c1886d1062235c53e870f1846295c3508d50849b14e43ab81ff042e1a8c352870f11a22374436883514fa308c6a88a568393085c1a8834f018a09345e58c370b8a094c0e4870e84a714e446888dd11b621b43c6888b0a3a052423d85fa806b0c9c37487570e1e297c46888dd060e0c1440e8835132e06e44b78a510f3a031405b80348383003c49286dd07761b2c19a80f3123a2d741b081f70dd22fc40bd866304a61bfc37e84930b5e0702129c17b001e249436e86c5038215bc2d285af0b3a069c389892b0926270c46e81ff0eae19340918835088e178c6ec41c180de092c285850f08b618b444a88d70e1e1d5c49588430afa00a41458cf082fb0704483891707aa24441238911001e249436381930e0e36a448b86f508661ff44ad875b078605f448e8abb124d091e12a8d8283931b9c639870f0e2a1a8c2c181c8802320bc4d78a5f002224f42c185730d461b940e4c84702c30d4405b8160838307040ff8907122e24bc3ab82471222085c1928253060e0c1463a826d06e2111c082882f127a0722129c75703fe31bc417893d12ce2a7c4a68c73049a094c05b87750efa3124373807f1286160c4d7426d87de0fb41838c7112e60722123c75703fe0eec48e83e50dd2111c417896713e908b633181df84aa18a20e4ca9f049a08b20e0c1df120e24ac0e4892f087e070448e8917001e03bc33186e9065a1b5c1b8880b103e224c4b3884b07460e9431387130142156414a829319f5070648b81c1125d072648b892b125e241c0e4891d065a0f9400780ef048e1b5c1b842478dd2202c4ad881f12ce20b44bb422d953e094c61b41df920e072448b892f001e24ac077891d03971ba419683e50dae198c1b8880b12b6207c449882d074618a415c84428393245c497890703830eec0b6c91102970c9409ec66304aa254c4be413987c635343a281358b7a19dc6764121888e257444040ef924a03fc08489271a4a15144e740dd84b231e2056c6dd04f210941c840598c1e01da012c1091375005e01f82630061003e0008931002e003c0328399018e1c1c02c842b125615fc3ab80ad124e134406e802512020f4448386630e2a235c432893681bb005c0568927001e0e64063805912560b8435486ab01ba1d1c2de8acd198902b600780170732031c032805912561d5c38380ad004a24041e889070cc61f0a056c00f002e0b843548399018e016449587570afe07fc21586af09ce04bc056841f123a1ba44d685bd0aa6148a056c00f002e1aa41cc80c700b224ac3ab857f08561aac3a385bd18b2221c2308aee80b31ac417080650732031c3548059015a037620f891d0dd214d426886d508ea11843f687e7027a20e424240ad826a0e2202cc6b10d521aac05c831f0ec22d740638059124e175c0778b9d01ba03fc091837f12022fc40f880c30b1a0a34019854108c22d1c0a140658732244202cc76107b50076493812f01fe32a45a58b4903ca07c41d78900802f005c4938059125e00740078065015a1aac35480c90242107c156891c82431d6c0908746815b0d1c1cf405980ca0d1c2c8876100ca03241a38017001e1aac35486b1003a139c097839f124e02e4268853500d604e420f891d015a15bc2c689010432016209cc0b900d201ac493853509a21d8465284010e8901960078065018f287c4884065818e16443838064818f244400786ab018e245c05c806b0ec21aa409c80c31202176400781390186240400b86ab018e245c05c812f0ba6052c20f891d0dd20864035876109ce0f4448380590cc615bc67c414b8d5602e4034806b124e14d426885eb0d521ac40008401059d04e60078017159a1aac06389170172) (ReplayFast.packedGroup 6 0x644057838a810b0fa41f3832700220adc504893b00e201ec05c8abf0a7224aa039c0110026009448883bf123a0c9c374800f027224ac0ff875700e6111c416882f103a24f44b383a3074a25bc52889f10e1e08cc3218097018a2e6a039c00f027224ac3ab81ff124a137400883170026009448886dd056e0f8c1df891d07ce01cc1f480850d7e1aac37f86fd092616bc33980ef0166031405b850f08da12ac1c5869902461a040058a71045e038a077c32714120aa456340858022004c1df891d07d20f9c0128911064e003c09c892b0eae07fc15b8c0100e224ec6378a09105e031449e8c65186d01ce008801307c60efc48e83e7001e04e4495875703fe144c01289110dba0d8c15b80ff038e01cc0388c010d7e0e2a039cd55127602dc50440258dba003c492812f0d960cd413083d106c2240405980f501c207c4005827717ee27a453488f701fe0f8c541803302821ef44188be3027224aa009c0110026003c49283d7120207c436386f5122e10cc338831713fa0f044a083d30b5a36cc48e892b12222c1433f83e5018213342a18945004a28843a2403787ca2f22009c91700e6249c4978085122203bc35486b70d660c940088317021214ec23a801318ba2404138826f026624ac0ff8757121a07f455e80371a6904ce62e826f04e209ac23a853b064a042400789250b4a04d455e8133016600cc287828d08b6092c403413582121b640f581fb077e24741f28b8f033203143fe8c3682672b1c35380b3186503be0088325062e249c08486d90a7603bc6b988c11016204406280b7127a207c531885d069e092c12887750f8e04cc019814903d607a448083bf123a1ba41d281770ac2157c28c4133851a09ac62e40ef87c60f9448e870102690216008891700e6249c49780850d660f44480801383e2042436c8011056e14ec23a8c5d04e209bc01b80ef07de06e43ab8b8703fa330c00940ef8a7607c408486d903321ee441681450292110c05a803918f60c2201bc465006e1a9a042c073124e245c29d8011097e07c408486d9056e317423a827104de03bc3dc8145029202fc05a803907721dd448e87f70612361a039c92f122e0044039808512210486060894c810b00440428783129a03040908900810b0214495875703fe1b6c41888d718de29f463883e51a9a01c448e85e10e0203e2090c0851256150c007892509ba1b6c0b0875703fe0c940908ac314fa03fc080813304de20bc419852d157e259c44585bd018a32442fb8499188d05861f283bf12390216007813880e724bc0078917027224ac25f8bc900771d5c1f28acb12d22f8a009c6d70b0e1d5c4698715135e130446888dd12be20d463e8ac112750046042817d002600443ad800f124a10cc01d86c70dea1b744a483d90e8e1d1433f8db313fa325426f856b161e202445b403b801e2494219812f066a1b1c37a86dd17ee37ac1b0826503ee1b1401d81610b3601ca0b0c6c70c9227f2039cdb300e60d4c5ce403b8d8e168c0f1803588e2143a008c013124e05f44808907001e249404283630e3e10cc097892f006a00ec48880111ae100ee36e86cb17ee0f7c68b84b3195237ac45b81f70562194c5874035925e004c0be8907010a10cc097803b12222404060866304aa254c1ab4011818207c429c87570b0e00446b58035135100ee36e8bf707be1c0420f84b30e8a32a4664401382fa021401d875b02fa021401d800f124a1b1c37a86dd02c225243a28dd30025058637a86c709ba1b7419a86c5002636cc3108deb06c22fc414089e2807700ec3a7892f120207c4483800f124a0d8c38f84331ae2161c0b08911018235ac027882f089a0c1c182816b14ae070c46a87d10f121e0c46d8d6882d727c44b9896e82c31b74365833507be107c1c48a69050237ac1b0403b925e144c48081f1120e003c49283630e3e10cc09c892b0eae161c01d852f02c224440608d6b009e20bc3dd8887037a11340a28d03060a32046348a5714c223744f8416189ba1b7436583df0e02107c587874514d2090201dc901125e003c09c892b0b0e1d5c49284dd03e2241c36e8433025e00ec48880c11ad6013c417844d1ad6221c3dd854317c2329c640880502c104e628981c88077137428986dd0e3e1b2c1ef84b30e02107c587803b14d201cc68a40ef821221b4155851d0b7a3532042c1cb02fa241c480891701de021448880c1064a085c0f8824704aa150c3fe8805003e2afc403895b12be298c01c8479011e0514078c36b0c71021648080ef0bd61d6c48081f1001e249448b86f5086604bc2a180f1124e15440848c5d08ea09c40fe80850d6e07042b7859b1b66325431f867f077a24746c383e506060aac34c8839110a12ec2fa848108be16fa042c927021211d40fe8c5d04de09c42a185eb0eb6003c49286c70dea04e415587b917ea02cc05f80b5010a1dd464a878713fa06dc6d985e3173903c63ad86c70dea1b6c0c285ad0b3636cc64a867f173a1d142f083bd08c503be3ad81f1001e249436389170dea1c1c38f8433125603bc4a085a301e2325449384df0ba615b40b582a1123a0ef4488832501822af2150c6d903e2361c1f2832d06e2202c4ad87cf103e20b41d0844705260aec3ac819b11da02fc62841cb920e245c497816d122e05f4483892f0396240433185870eae1c5446e883503e2)) (q (ReplayFast.packedGroup 6 0x1c4a039c02300e504de4a38967166504d62e1851c82671b7434d411387fe0e940e2872e81eb0c9c4be40f3802223e2077c3a905ee0aba071c3fd07460b9c39640b9891a124433a40af800a002408a826901b2057a04bc2771505020e19a817880ef0c3c17a828c80e734cc0b2402981e61b2c041802903ee143a014c0f3066a1b2c1b0802f0776020c0148471091a12ac03b80728107020c07981f6810716bc2ce80f3012e00142388082812f1b7419a86cb09261bf436286210016021619a8d3881070cd407986cb09c2143c28680830246069c4e14083866a169407981a71386045c2a8407b83a204a203bc0f3066a1b2c5ae8361034a06ac34f893903ee099412e850b0016270c091855080e71b7419a81b514ca0e2c1c689df04fa09fc049405d866a0e2202ccd5b0cf900de1f683050889009636e870105f222da00ec341164d004e0168bcc8023004c3ad8010802b1774415401180261d3c008892f006e1b7402c8911002a007449581ff00ba24741df802512010056009871f059a0f8c497801100261d3c01b86dd00b224441b1800f124a1c7c09780150d7e1aac35e86e10e021bfc37e891d09260f9c1f481b3125601cc05980c1018a02dc45489010b5e143c23685510a260e2c03b812319fe2e2c005407380261c7c00a8701123a06cc0394015925e0044009874f006e1b7402c891106c61c7c00e892b00f603042c38d6b02d620bc22682df002a23745198351100a1e244e982c111a9005616f80c1132e1f541ab835113a62354194801500ea070c61b407b80260074495892f00221d3c01b86dd00b2244415b8901077e2474374832707ce0fa404189270a72021406280b7012e02bc1a788050f06298c4458831089a24ec603807b029214544e540af9b9224aa04bc5390022004c3a780370dba01644888217056e234446e88db106a1e34445844d127601ec60381490a2a260a041c011006e004c00e8901077e24741f483e7125e1ba4495874f0dba01644888363001e1c7c2898073018a02dc03b89f10ae633fc3ba84db04a2272a03bc0b7056e237446d88350f1a222c226893b00f601dc2a1814880ef020c09b8113180e17f43d9855710fa173a039c013125600443a780370dba016448882b70a8602ba02cc00f124a1b2c19a826107a20d8448080b301ea03840f8800b04ee27a453488f701fe0f8c54189c50066256201bc013006e1c7c1664037922e24bc009874f002200dc02c891100ba0e14398891c80b3245c497874f088e20b4417895b103a1f3c4b3876112560c5c02c82b707722474374832d074a0e8c04b83d11202161c56480bf0e2a0dbc321823505c62ad202cc26100b22474374832d07460a3c1e889010b0e068c38a80470cb20b5a02cc2b715bd00de48b892f003a00dc495404f8ffe253201bc011006e24441f2891d009e0304398404f80220f9448e80130e9e253440287830f1220c446b844d18e201d44e98730803b1d84009c01100261b7400e83d3009e244202bc2630af1013e00789250dea0f0448e83d7120203040f886c70ce20c5c4fe89410ade36cc4958b05173a12ec2de85430bea223c4b740258182161c027401d8022004c497802512221b74007812f062e015c0f880c100b2249c039801d0eae24ac03b86bf0e021bfc37e891d092625bc33984c50a76201434c8a630e7a170203bc92f00e600743ab892b025e003c0088013004a244402b81f1018201640c982b7017201dc038841f123a1ba4193896f0ffa1e0c40e883107460e94221816f04e50076097800f0022004c012891100ae07c4060805900ba013c48e85870e02107c00e892a80e704bc0078011002624bc012891100ae07c40608059124e064c36e83e300e61d5c49580770d7e1c0448e896f0a7620145b5838a80ef24bc0128433003a0f72039c12f001e004400980251222015c0f880c100b2249c15b80730e02247429d80ae80e70f8c097800f0022004c012891100ae07c40608059124e1b743a380850b7a247400e892b0b0e14e46b5888712fd007619e86dd0e8a1d1c2de867f124e00944888217001e249469580b90bb60a7c29d838b01fe00743528abc80b3064c18b86dd086604e449582290eae161c0b5804f123a0f8c380833d0e8a1d1c600867f0bba124c02d84c9115a024a02bc01100260094488800f124a04bc48083bf123a01cc02b892b03fe1d5c02c805c80af0c5c02b86ff0dfa124c339860f098a1a6439e807680af169418b8057017208642658965160a1d042e983190925017619386e9088e20b4417881d127a259c1d183a512de29444f8870f0466190c04b855b018a217a02cc90100e6004400986dd001e249409783e300ba1d5c4958ca500ae1bf402c849280af1b741df874700ae176c06f8b4b067e0e2a02ec3e3120201cc493801100260efc48e80251222003c49282b7025e017435586bd0dfe1bf424985af0ce614ec05780b3119e143c255855109e611f2057c3e907ce0c9c50481bb157d0176008801312020efc48e83e907ce0f8c0398927004a244419386e90dba003c49282b70e8a1d1c33f86810b7a021405980b700ae24ac29c89ad0ade15cc2c1805d00de01c449d87a1137231bc52f87c90c8620b40bb881d074d01762ef81db03aa124c02e81b480af1b743a286810e8e02e42d28939194a176c02b81b514ca) (ReplayFast.packedGroup 6 0x13140b342cf85920b340a9814f14b611645078283098a321a142c28505990b261668279029e0b22166c14f0b5e0c8422782cc850b053c0a9827904ee07d4142804102be0b2608d837f1bc90a160a9814f0016045c18e8a3b05b5054e17b815282af053c1428b45082a296a0a7c76312620ebc3b4892f02ae053c13b827905920a146ee82cf124e11dc2db42cf823e377c2d142c99bba0cbc1648162829f0b3c146804315e60e1c0a7828515f21aa435b8819168a055c49389310b7e1154102892488ab11dc1d741578a5e1d3c1d7815707c62bcc20a840908aa010c48e828d04ee0dfc1c08dcd147624c448080b303ea16dc3778581098a1da449785b516320de6471869c82af0ebc1428d9102ae09ac1bc80ff0b7116fe3b4892e8b7314bc49384750b66229442e813515d116ce4f5892686f3055c13b82851b220ebc0aa84c503ea286a0abc2cf070e055c146430d8ac6120a142c5b3050a0a340a9837d06f21164186815e8b6f07d449245b58b1a04da186c33f067a0cd40a38911123a07d44928db112021d3c3b4892f14ee28dc12042858d720a1418645b380822f322d7c28d02a6010c16d4591883a137436d85908937128424d84808b4b087c106806e8aeb1b6c20d85750e86149c2d284428b570adc1ec45a98d52169e3a187470b4b277c51682ff024d10162a7844285d312341eb844503c217a2126c4d9021614620bdc01902f5051e1d7822108b105160d3865b127a224c4b3834f0c563064126407986d60ba4060894d100a298c0a28147009e01e420240358d96001407080348b471b7c5798af71a3112e61d784b889db1a6433b8475181a18a20bdc6650cba05ea066c947112613bc27b84d309aa0334276817b849e250a06bc11701ae382c0bd806e8b431b1c1cf871c8b3f19fc5ce83e909d1086610c806e8a970c84227854a8b3b10bc2ccc3c309250bc619a8de2836b0bcc178891b0369165e19084588b2b20740ed459382e205cc4a1459187b6148a2bec20f044601ba2bdc3f3089912e61f9840105b511ce02d84b908e600bc0038d108af31ba44ba45758db60f6c3a34571929e18b22b4c56b093102d60b880b50339154e6bb89248aa30f5c21f454d8db60f6c20d85228a970fa43a440d389ba034a2a4c3d707aa11022a2c3f31425149e22180910881145636d83db1739140e1cf84410d122f5435b874289e70f6c3a1408f8dae023a0d9c3470365070e36a81c283d71ba40f540e38dde038a089c6ef0225013e1ca804e855b0e4c15641a9842e06a2266c3931be1132e36a8d9a82fb0e540be41358da204d2012c41f00490666369819883f71b4c0fd44c9872a35ca263c3950f810ad63b182b4870b1da41c244c58bd6153225fc5eb0aa5089e2f58226845717ac11544af8bd616e2251c5eb0aa1127e2f584cc893317ac2f244838bd6178a23ec5eb0bcd118e2f585b6889b187449544458c3624aa221c6191255110630a892a887f187c495421f843e24aa111c22312550826104892a841b0834495420f841e24aa21ec5d1125510e62cc892a885f165c495442d8c2224aa215c5951255109e306892a8443088449544258c0e24aa20ec5451255106e2a4892a880f181449544038c1224aa200c61312550fe6263892a87e7132c49543f18c0624aa1f5c60112550fa62ed892a87cf174c49543db8bae24aa1ebc4c512550f562d0892a87a316a449543c38b4e24aa1e0c5a51255085610a892a8433086449543bf8b5624aa1ddc5ff12550ebe3b5892a875b182c49543a18a9624aa1cfc5a312550e6e3b3892a87231d94495421b843624aa1c2c75b00a90dd600081aa80ab015449040f78012001c07b4303955e0c0a0a9cddd04f2054c4ec4003800619f21b6c11709650da60218b4486b7299c16b43578682364a1a9c6e905f10cce19c825d06c106161968184865f0874585432980820e3a184cd3d0c510c1e19e8132860b2454037430392a60d5217ec17303390be62c68d5885ef082c19042f5813e16ea0edc1bf03b50bbe38c845885db1adc3618ddd043a104457c42df8ed22b5216dcaf308b108a620a8228859f115419082cd82360e1a164c11b00dd0b1e01580f6858b11d436a8aeb19de2a520e1c6ef07fa19ec0e142c18b86050215dc6df0686047c2a48df8856b1a0420b87488563163406782b106aa20143c1897111ae2a8438942b18d461a9454842ad864a033c56842ab8aee185a087c6db021d0aa63b1874685430bfc342429f8dba1bd420a875f0e8d09ce27d850302d109062bf89f082ab37740aa89d8846703744234229863a1d8c59a86dd14b637746b28b4483ff085c5ab41fd867627220fdc6ef1379028e0b880a2828b04140f3814483e307e422641eb874a2634387413183e604c20f4c86110da11d457541e3842e0c9c377898283b71bbc1d28a3f02de05c450c41cb8ea232e451241c99126212c69481c680e7337c286800500e5071e26c84d717a233ec64d41c593d6258431441c396e21cd20e0c25502ee0d5422f84650ffa2f44684411186e60dbc0e38110837b1bf466a874483771aa455c41b9829a02945ef41b58dfa2f1a0d9cd0f02120eb20d5c0111261069e6d58de083331bbc5cc41918e8a0bdc32b41858dd2260a0bec0c117e905e62308177938e0d520b5c5bd183505864b9897c828307cc627413997d6))) (q (q (ReplayFast.packedGroup 6 0xf40308921000224c40fa8317010a010413181530d3e1b740298b4513be01bc35f81d505462c82029c09100a600c423683dd0eb619c45828d4b0925016e00b803d00c2248400089310dba00340028341022e0db41ab80ad168a280448e826b0d3e087c480805b03ea270c0c6848d08e227ac52a889f125e259c3ab8aca80b70034289806112420004498801706822d1410f8117062a010c49284c502ca02cc0d74017807a018449080011262003428980170682045c5a2804302be059c06d84c5012d00f60308921000224c419f836902a1005e00582630082018449081550f6e0c5413580171bea03a41dc808500b5005e00684750a262b34030892102aa01044888097002e249426281691b621fe40548900802f003423a8513159a010401e81f502be005c3fc883882ab01041318153001a144c037811b190e025c0af80eb09890546004833f04ee1edc5a240fd87ce10bc222409781fa087c1068001012e283c4ef893081fb003407e8001012e059c0af83a10166249449889df070e09ac5a84097822e046c0378097086e054a07ec0fd000224c436e83a1124a01a404b800d02aa002c08b835702be09ac0598b50802f14bc0348097062a045c0a8800b00a6005c049845b053503f607e811700d2025c0058155862a05520d7cd3f16a2092c1c7415580a60fcc0494135843e010c0498169026a06bc21f40d9874203ac0b240d7906e318a063c17302de26e2006c285124e08a42a3852f04fe00340e086df023e14b42de81e1018e0d044f1815504f2035c06c8001124a24c448087390e82177415d8887128e0af2063c927023e1b7c4f4800b124e047c36f82850a5a010400681e10b7a249c11485470a5e09fc0e086df023e27a40008925126212cc4ef87390e82177448e8dcd12020aec4438947057a0d1c19a8d3b018e1ba461542bd924a29dc48842bb8b0207e44d285f50eae12ec42182ba850b249c114852f04fe070436f811f13d21b0c35784cf09ca2064005826b04f234ec31e80011a4a24444988901042e12cc06781f90b022474278886110d6219c4af89970faa253c57181a30a5605cc0b88461152a18d452484a7046508a64938b17001a08a44ee8927050a305436f811f13b6024410880b303a609fc0e085bd0686138c24c87390e82133c6928901179e22843ab82bb96ca24ba142cb09124d08a60068927023e059c0218b09103209e4114427f801a249c08f841b1612206413c80fd045301bc0f08b1681fb010c10f8166801b249c6c8800d08362c22006c92714da247407e811f191a07041c382791b221b7c00e89e91222002c492800d0c7a24040fc82290b02033c10b826b064614bc2308a7719ba05dc430886b10ce21942de825112be1f544a788890c6a14ac0d185f5149212742c942299612364202dc05b08dd035e60a841b023e139406b80b11a0a07642b58569096606320e0c061124106c614686dd063e3114347869713be1afc3a241578d9234ea02dc48f0962016c1ad40e981d2055a0d6c6cb1765055e029801682ab0d0440c84e504f2035a0a9c30b0fc502163658084804f0c7c10f83f3004e17520a7c6e3194104d6592843e81cf117c3328b52815321842984061829e092c0308c8d023e1b7c50889d902a627a448e8ddd02ce057c297841b016600ac4928df51b622f340058349122224045ca85a3015234141f18413042e0c9c2c0893100e20aec2de83550dde15543fe8805103a268c4b883a50e6a13dc0b786790cf61172030c14f04960d8c03080ff022e046c19080e70a5e05544938acd17e211d4488814d124a0e840ab800b045e096c4838b351262170c09a8c1d10de21cc449883f10b618a41168d29093618cc32e892f0cf62f441e783b70e56240448e832b017605c43cd415782ae08a44984157829e098c483800d01ce092c03080ff0a5e2b344938117029a24941d08bf1122211d40aa811b064204d443b886f104a224c116892f0ed20f3c1db8459120224741f18af3064e01c40ed414d88ea2bac6778c2e81cf06b4073821d15e601840a682ed0426088408b814f0496249c5f88901122206c457c8a690d62027c2868156836311d43548cad147a2f0c49241ad8516053a0abcd3f1249039e030815715e606b4073415782ae06b60b4806102360c8459a8505029e00ac0598061022e03fc1258363124e2f3c5f8800b126211d4488822f04b6170c09a890710de21cc60e889310b618a469486330c8219ec0e0832b0e55055e0b4806102360c8408b80e706fe0ebc1f987b7087e06c459240e782360c840a3406193b237740a98167029e039c030838704fa051a030c0e7029e27646ee815302be00ac5e68b9515e60c6c0a789d91bba054c0af802b075e12e43a582d5035a0182073c14f13b237740a9815f00562f345ca8931124e131428084ff03ea039c06d825b13d2278448386b307c6104c20481cb08fa0624497882b0ed20af20a9c14f04fe010c5798386829f0a140a982c9059e057c0b382cd04ee053c0ab831d08b22bcc20480b3126216dc6fa8dcd123a24044938911083611841938a7502ee219412a88d7120e2f041e6892e850b054c16482cf02be02cc166826b16a20a12030c061096e0ba2142c2cf02a60b240b3828507422492167c2cd02a6053c021828305b50a1628982c902a60a141678af30086) (ReplayFast.packedGroup 6 0x1054038840908260f8c27f84fd09f2008c1ea83c108560eb4201818d092619b4274864f0ca219343628a270706270a011c91d064e24c437182170ea227c4468881d1346044c1d18b4301c61cb4322892700ce278c3f58c25001500860318907122223e41c380ff013e0e2435886c3179a098c68d828d00660084011803d0a1a14bc05c84a314e2148401482b5126100a601480ab87962402014c0c10051027e4888063120e0ecc48e8327070e23e435486b70dbe1b744938931079624040608097013e02ac05c850d08b602dc05640b9875a109c22c40b789f6309a055c387013e244447c890101820ecc48e83270a1e116c0558005015a011404580a8815b0a341258176815701ec054c3af08b1027e07b80a50016098c1a5409b805a373c2854081812e0304193821708ea147443b8873132e1e3441f835504960a3401981c3090e12140a18081092e079c23440978a720b02031c91109ce085c47c866300c6249c36f8d21123a0c9c37480971122226c44a881d1306265c46b8d5f0e26030406280b70ab207fc3eb87c71b420a4c424409783be2442031c911056e144c031809b012e1d3c1188ae881370f8c20a81cb1261025e1c3845900f600140048269051a022c0224063856e1c1c1d78097082a0c1c0314097922209541d785130cc60adc3838217010e104c579840908a20fcc1f083c1088a13b405c85e8810f0e1c22c807b0446001400482691b39018e22c821b07c1017600a8093171224c46eb805d049609845f8825d120e278c4938063124a37ac1d883c9123a24bc3778663155a0f2449783c712021384365856f0b0e142c28783af006a12e425884ec80c7005402e8bf113c6249c1308907171224c400b88f90a6a13441e389010186018a042c5350cc633ca031c3b107922474497858d0dde32fa02ec015171224c41e4892f0dc6017402d8925078a0f1c48382f91201017600a83350126005c004805d0d6a1b7c12483c50762018c159806d02522762031c0070012024c00a828d0c96194403189e115e6114c046869880c71b7c049828d002e04a4034804480bb001c146803307922e2419a88f900ba0e345fb804501fe02341e28453078e24044838513125e24c4371833505f2249469286cb035a02cc03182a10d3219d425a84b10a0e14bc014841c80c7188432a86c4805307cc65d8bc0802b024c00b88f91242000400780271262249448886dd0d960cd40148b5d00c60c1c47b838900de02140d680e1169a37ac0c484dd002a0f7c1468087012e1b145c8877309261cf439b8318812f318431082d70ce61a4434388c30925005626e86f5002a1b143108db3192a0a5a042c06312420004498801711f2009c4888307001e249401483350d961b741308bf106be099412e83df13c6138466f86f509461b143ad86490b41018e00b88f91242009c4888335001e24943658001126209dc6f5808506c2002c6658261002e23e4490800f124a009c4888001126200a43658bf109c2018c1ef84b3161e02ac63088b680c7138401483350d961b7437a83bd0d8a08fc248864d031a07f41bf8123037a018c3a64093863a005c47c89210002003c0138931124a244436e8335012623dc421409384ee09f402dcdeb0359016601785ba807b2f34446802b0695009e00083990355005e00b8027007a00342898acd120e0184490891d000224c45e7847500b209ac13c827713d6227c452889310ba2b8402d891105e2210c03780930086249426281af13e630bc56e817a81270cd40308921000224c417886dd03ea00a404286cb03ee06b400583df022e270c37a818d0d8a124411f405b93d6229442e889f1126229c4cb847504aa0c9c0ef8d2906aa199432e8add109a1df4149823680b3005c013803d001a241c0308921000224c436e835700b20cd419f8bcd1222010412a81b1013e00ac02d838702be277c10883d880b71afc2898bcf159a1b7407f811b06f60534492888d061a0b9202cc0611242000449886dd06ae00342898017004e2f3c01e8acd120e24745a2838d071201c402180ff07c631141258bf1029a244449280590cb2198c49786c7052e16c44a44059864e11d40e281df112220744368d1f0a36147417586a10b8a2bf402c405394aa02e2013c00d0a262b340308921000224c436e8d7100a6009c5a2838d00860c7c1f980ff188a04d4125852f07420534492402780c2248400089310dba1afc5e680410362009c4ef83870e8a046c6e1405384d600342898acd120e01844908001126211d44f5889f114a251c449885d00a62d1418f83f3026a14bc1d0892509a227cc230876f185e060c332865d09de2b7400c824f0aae250a029c26b001a27ac44f8893066a2f341be891100820364028c255185e249201ec90700c224840008931001a0cf4259870106da04cc20f803d168a03fc135827700820c7c0298931083e1c0436e8d7107e6087c3a38025012601440eb405388ea144c566800112621b745e78c1d19ae1fe42de88d10e8e1d6c3a789f5125d00f65e6806112420004498836d1c1a04ca00bc03d00b6002c131804100c2248400089310dba003400b8053067a12cc3808133083e025c07f826b183a16f404d8746802f005c0a9869f1202003449284d10a66118418b828d04d627ac5a8889f019e251c48884ef07a616344974053802e)) (q (ReplayFast.packedGroup 6 0x36e2c381f9135d03661798744818b21b426b89830aba132a05cc4c30f2637a205bc41d132902b635e8252815707b4100879c815313542698942813f1bbc1d281bf0b25027610482188127343c47c4091879e2482045c54311f1021e00d89168107095431740818b0e225a033cd6f0a29018e1988aec80b71d8c15a857d0889015e20e8c1680930cd436586dd0d8a1d6c2d08649066a002412289b4808b166c37c84df17a900fe04e810909b500ce0258049065a076a017c02f074a156c2b08138805f208440e884f11a2156438940298cf20a543ef8825147d006e00d8281002a006c00e801304ee016c49283c712020f144838931079224bc012c6e305f10076009801b04ee00540498415003a020c5f88763079224bc02d8925066a0f1465a8907076224041a9891c803b00942de801500260cd45ca80ff0126006c13c8415003a09ac60e8926804b00540098415079224bc049801b04f2007436e826b166a0aa410383c50dc2240448385870cc61c4c468895f0b661b7400a841505521af4049801b04f200740098277002e020c5f8805b097e148a009c01b002a024c00b8013005d00761c880628027244401489250ec6105413c8b35040e00fc590806f11f2240406080670dba085c13b826b00260d2400e80450bba075c02b89e70cee19fc31a8493114e265c0198907004a095403dcae3123900ce1d9803280af1bd437e87010e76124c18c83e0808b09e459a8763164201bc10384150dba0a7c3a38b9d0dfe1c0424983e10067299c339805680271d8c20a86dd094600cc33f80130e8e1afc37f8b9509262d2c4544013924e16f41868c1d01fe2e543588012806710544f387490dfe120a017c0170126005400d802911f224c4488826b006624bc1c283cf079a0edc4808907123a030412a86ef15c61ff43d180c104aa2b8c401894f100a1e243fe881d064e077c00f802f0cba12842c983a7074a0b0c1f18c6b033500ce498892504f209ac0198751008a08c402e403384d60ebc2be845907c60e041bf8af3081201c41f9891d00f6240406080810066249a040c3270dc6085c4f588a7113e265c412884b15c60e9451f84d709b2094406e816f053212240e4407b87960f04483843f0cc6095420e81c5124d019e1d780638afa1162022c5430ea2085c06080970b0e07cc6278bc1124e34942de8cad11a2237446d852d12be1e3444580ff0c72050c23d85fc807f1b0c35b84e109ba01ec1c54033883a269a014c04511f2244406484e704ee09e413580290dba105459a820701f60a045a88927003a0d2459a8763164201bc0458089012215f41038463006211bc246848f0962062c239802507c100a6022892f11f2244406489310dc600a43a783af0a7e15fc0318045125e00a41d7857f11f214fc3a789311222032423b8829029e249c46e88d704960d243ea8865007e24041da891d079600ca01fc57f0a7e0324273819303e6050407d85bd16e600fc66e85a2805324c4022892f11f2244406484e704f200a429f857f0ea2019c22c81e5040e11dc414814f120203ec49388dd11ae092c1a487d510ca0a1c5b9406792621d442bf86e300c70f8c1c0837f08ee2c6409b8379124d00a6064857d08b2102448e832708c200a4017858d00bb02ac4834029864e00a2022c91111f203241db80628067241c193802188c200ba00dc093002a01744888021124a005c2a980450066006a031c91d064e1184017803d879a241a019c91108122474193803c8037244410b88f9070e0e2407f86df124e14d401983cd125e0f2c48081e9003500ce1c486df124e134447c85350dba24c468e891100c600cc2b78b3b076e21840f1891c80c70e2436e8931125e1b8c1c380ff122223e436f892717de02a4483892f11f2249c10d8085120100ce36f86dd0d661adc35483870066074422b871d010e325423e856c808b01740108911002e154c492801506460cf448e803d88c200bc48383cd125e00a42c680aa805f09540bb40298dd211843128ceb02ee134c26a80238cb61984119402180ba0054049801711f200844978029070e008c0178341067e2f34022812505ea00f417785b1044e0e7a022c341070e01ec019402f870e1b1c1c485a30d6e1acc01981d100f62d2c0028045051a00bc3b4839f0b42334c2588d8e805f07443638066804723e40148911125e018c0348071070e1b1c27388f900ce34841c4891d06461b0c1a08bcd0252346c596802b005e241c1258bc3007a14842b782ef1b6636a414f81e50c7e0304498835502ee008c402845f07fa0ffc3c482fd1371019e35b86df09462d2c094800519bd018e11180338ed21162014c92f12220f8c5798415081201c4498891d079e24041e6890700470304193825506aa007c2ca87fc8043017448880150126005c47c8063120e00841f1841315e61054208840900e224c448e80290046088c1d783cb12020fcc22280c1087e16f4297841d124e17a4248847501021a14081810703861e1c06e86990f0a2b8a011c9070046161c0554023920e346c03880228053102420a890715e6346c03883e30ade00a4011856f082a24c43718409123a2bcc20983e3042e0f542158223092600cc4f888d113461cb433b83af07e62c0a019cd1b179a1d3c1f9866d089a13a42f486510c9a278c51340298ade241c5798d1b179a) (ReplayFast.packedGroup 6 0xedc03d40558736004c02a83a10089015600880130df20edc1e7890104be19641e4803d11f2244448e80c104aa2b8c401894f03bd0046008805480fb0a4c14a894280430e840a94013802224c413383cf1202004c1db891c8027004c33586f70792097c01e8911064e2494067802080270e6c64a849307860f3c01e83b70792240448e891104aa0c9c00982210aa20e8449280cf02f1004e1e48911076e2474193803d04aa0f3c4808495002224c447c80c106aa1ff4401881d129e019403e8925044e004c04f407d876e24741cd83cf12020f241e1803d15ae1254008825f0d8e1af403e852f0482026c4d3407d922223e4060832700fa07bc01c8abf0173006c687407d9222095419380c106aa200c4a780650ffa207400889310dde016c009c3fb0026245a032c65d0c51016e1d183a50522031a024c295013d00661e782631299004600c801107ce3252008c04900220e6c02d854501cd012600c842f1929006606680650022012411080cd073603f42cc839b00220064024805b07d20c8403786990e82296a024c0110dea096c1cd807d003215f4024807d0736004400c857d01fa03342cc407d819a01961eb8065085e124a032c01107e6284c37a839b052e039c35483e90609012602d843f07b6153a00cc3111635004637a839b0032012403e83c307ae2b5c2a8829701721b242d288f91242019400840b98d02036434c407d819a01f4249409d8886149c2d4407d8092006437a839b07ce10bc22185270b520a5a024c0190dea0e6c64a83e7085e140c22084430a4e039c49284bb0d12169c142853302150066066804907ce2cf437a804907b6096c2a7804907b6249c1cd86f504b62494024812f07760a5c2de86a90b92060c43788930172006461740498a5e033437a839b009212ec1eb83f30806035c04e83a101ce249408587430d121a0414b806f0d5e076403e410b87361aa439f89fd050a1964081c47517ad039e37a87470e921aa434489fc81af1b74081409d8dea012420183d7019a124c087804907361bd42018401080a1a4c12d407d8ada124a024c6f500920e6c3a387490d520e6c066859d0d0e27f2024c92100fa0e6c0668049001e027447c404980fa03341cd8049013b087c2ce8444809303341cd804902162492024c07d00d60e6c066866f0386124c07e809d009224941d5882a80931bd44a289250b22137c02485aa80fb033437a839b00fa24941cf825b0742111433781d3044a0694415849280fb03342ce86f50736248400788f913be28b429784450b4e2774093821502ba1cfc34c82d905f624041428659051a092c23a84d108c20b144f28b5516a6162c03e8917021a11a2066c6f5073619fc335825b03221d0c35489fd019a100c06b8924819b19fc1cd81910e9203341308a12819b0e6c33f86f503221d0c36e89170dea0e6c0c8867f0cd6096c3a487430d6a195c1d48925050a351436e8127089a11d429984d109761aa44fe83bf120215bc31f8921055a24445f2846101ce1204066883a832319ac33f839b07d20d141f4866b0dea0e6c1f583f3052e01bc35686a90321035e37a839b0cd61a640da863f050a14cc268819b0e3e1d0c3a48acd08ea1ad435c86a90dba152c32b89fd075208340ed856f077e10a411d85ab036e0d840598917123a0cb42788c0508c221845ff80c50cca035a142c39b0dea066c493428182d2057c2908c4084ff085c369890a80ff1ba441088d707460e94389829102e605bc03f40e58166039453a8900824b0954092427d819e1e4213bc48b0fd509a610a8900814b010c0528d2c84cf00044904143885e050a132c3c11201098e06089008437086c4804261844615ea12fc7690b41096e3ad85a084a70fcc1084249883a10ac21e80d30d5226520b0c3ef07da0c9449d816118e10326064858d09ee262c263424587f62472120c2410a0d01fe3d2807e848300b4238848d07ae15245fe843e847f198c23080c904aa08fc6d186a512a233a211fc2550cc615c4433423781ea24720a0c4610a7a08a2092c6630561044e1b080e503a9042e38f8d4b024a124a001c475064a085c38f8255048e201c3fe846512b6257c08983710c6609bc138810b000502e6230853308ea08640838141094a20e452180b9090108a606780a8813302643d542078c42081c32b422788d618aa10cc4d108c2041c7084053856e014a09ac2b702690846274890681c3038448340ef856e03ba057c2b7015d0836168890684130a9c4834207854a241a0ffc2d3120d07a615b867483b70adc15741d785ae241a0eac2b707bd074615b83e0839719b448341c58ce6241a0e1c671120d070612d8906837b097c48341b184ce241a0d7c317120d06b6130890683570f2c483419b8db613ca0c7c41b0885062e5d387128153163427b886b132e02a4571418981820e5446040a990ca235c430825104b2085c3748327139a260c32d8661015105ee12882591569059e269840d1c2502960b380a502d105561e2890682a716942a84151897a039a0a7ccf50a2d050e21e844282832a54083889082731d5c12041379ade0f6c3a4413387b615d2092c6c70b5a0a5a091c3fb0395046e371818e822f0cb41fd8a3e82271b5c3fc41078daa11d4436895f178a060a081c9df0e8d03ee2d682de81ef0ecc48340e98b0e17e2070c66d0b3d)))) (q (q (q (ReplayFast.packedGroup 6 0x352211ec6c5032204dc311423b8836061c6634209897a082211bc9430b261bcc1d2422b8286060c22c4229867209ea09ac147036e102c1f98134844f029c09281a4816f029c09280b6844b0044497421988c208a210ac2391399084e2158492825b05ac0b3806e8057000c4884005800a0104146802b02d2057c20d812c81e703cc47c40038006245a106c11f0286066a104c6650b0a013422f87a8840f0fec37787fd100620744a783a5037e01940b8817319f618aa0f7c32506a9077e12a80cf141629d20edc3c91221076620e80a70a4907561d0892904ca142a0e8c53b15b5072e09c8190839304dc34c4193832616aa0e2c19303a906f60c9822a8377064c25741b7832607420c6c193031906d61098900836716c448041b1878e24020d6c71f086106ae38f85e8834b1d0c498419b8e8e24c20c8c7451261063e3a48930830f0fa44984183872224c20c0c683126105ee210893082f3108c498416b883224c20b3c417126105862ee893082a71784498414d881e24c20a1c415126104e63408930826f19fc49841338e8224c2093c6fd1261049636d8930823f1b74498411b886a0582017c6e7005d00a63788028821f09540bd40c58daa0312086c3630365042e29a8cf2820f0e5409040c7865a031a010c6f1004103a63ab80e881d71b54075403589c200d2081c533058903ee36380fa81fb1b6412640f98d96061a05cc347017103ce170892081d714cc0a640e785ce2cba070c58f0bd9037e1f3893081b3249400788f881af032c05d8942809706740d1804b0b25012619683fb11ae20840aa83c70236045c480858f009103266ee854703ea22e200ac23d09ce16dc00a40c787ca0dba055c36f05ba02aa056c75b1261029e1ed8930813b1afc5584091818201de048890080db244448b8d0f1299005e053806d17ca24bc0de890912020274076892501660ce400b8917086600044988adf123a0cb43748077018e249c20d83db0a9a1494360811d015a324c21440c788c214cc45e409d80da06f4484890117ca24bc19c836102aa2b7c35486ab0d5e1b2c490891d124a005c04e891680db01b4053c155124101b60368be5125e37d400b8917121206b448083610d521aac35786cb15be249448e809d8b1a0004498807700aa153404e892680ef1b5c37484610b1a1d5c0fc81390a7a1f0c5dc8a3911a2236c32d8661103a257c445884d0fa631f4681816f0f4901b60008931086637d400b86b90d7e2ec419d81b1121206bc020828d04f601ac036807705f61a046b8874d04560a0204ec5330431019e2b7811a804319743f0401d9ada22fc6f84015847a037c053835d058d004e1d183a5053a05cc13b4003868e2484499805504ce24c400980c70006019c20d83db09260f5c22684410b4a12d4340869913ba04da001c2671262000c00e89168007004c001849307ae249c06382671262248410b8055002224bc23a814b038a00844538997002a01b43408210804311d43198677035e1a6200ac5a5038a0f5c10b8055035e1a6433b8633114a217400a80210aa21114492852f02d500561ea83d1124a1334480400380aa099c498809d162a0f8c5ce83e90b7a00444978921018e249c00a8917064a1bf433f863f042e000c07081cb040e0fcc1f5840701f201bc48e8d430dd21ab436080c904de07244378183124a16dc28540c993d6203c43a409d802224bc1338921124e005448b89310dfa19fc35a809d04a209bc6c18b5b13d50276192863f042e02743fe8803129e08b469481c70396260c32b86e90412247204ec3250c7e085c1a7824704b2072c32b828f0412247437483e50746208444a81c7109d004e133893107ce1bfc24680550026249421580c70742110c293809d0b4e03ac23881ba818f099c49880f31241027621583e70dfe02744ea4055875e099c6b8401388c2139c00987fd107201542a980cf1202085421c80c7124e14cc064844509763342064c3e71262099c0d583b5046d031e21e818e80ab21843fe8011125e25bc3b7891d124e015447c823f001e02a607b892080ab10f420d8525023e253448b401388c20044497895b002623e402a84390ac6240406780c7019224c413380f7123a02a42978533124e149407f811f146a245a064c05508722404067801311f215942b3854d124e041c40a86dd122d031e331825512a209f202ac01311f221b402a891d018e088406480cd876a2402064c011125e03242de843d0306249a064c4430a5e049407b40c78e0a00444978267124224c41f38133124e134429981070d6e1b740c08917120216341564055802623e410b8011125e1ba4193805504ce24c437f8133151e249a02ac32700aa03d41a880cf00b9015600988f9002224bc374881d12b611843c188d7018e006c48b809b04aa0c7402a409b8b12198438940558f06235c402897104420c9c374845903560f8c48083a51102163406789cd02de13d432d816680271184008892f047e003c2a089210036245c064805c8023004401e83c900aa004c47c8911124a095405c809b123a2ddc063c803129e30ba009c011079e004a03dc103124d004e009841b00220f2402a803d12022444493892504aa033c3b7886b0136265c03d409b876e0042009c39b0026004401e83c900aa08840a183cf12022444493892504aa033c3b7886b132e) (ReplayFast.packedGroup 6 0x1b5c0fc8581099a033c3fe88050f06256c3c48831018e14ac0d189fb04e205bc03a893a80b70494493403b89462f62006c92f1242003400180271222021c48983970076302a006c92f12420034001402d8eae161c38a400d80b60254330865b001a244410b8087064a24cc3ab802d0b0e15cc38580790cc2196c10b8325127a05144a68203046501e641b8757105e202c6218079010a111a016c0950cc2196c0068911010e24cc3ab807f11a2237446d895b106a265c3ea888b1b06253412c8251011a07e40f88b8301ae046c2608075005901fe330865b010e1d5c626807f013a35ac0a2825101ad02763ab8c4d0ef221fc41788871582310c5c18c711a06130429b85cf01d101fe3ab89f100fd02560068911010e24cc3ab81a7012a0034488825104b2021c49987570b0e027446888dd12b6265c046894c813b161c49f807e812b0034488825104b2021c49987570e2a234446e88db12b620d44cb87d511162b044a6808d03f2036c5c180bb0236037468184c100ea21f429b80e9033e157c2e7408d801a2444043893301aa0254440808587ca01fe4ce891c80b7003448880871266016a03cc43b0155016e2bf87570a7a11844298bb919c2196c3308233100d00b650b819e804714f44f2400f94e636cc18681370349000e008892f0046003c0018183031e00b409c857c805b060c0164035818616342a08461031500b618e8458801f000c011801b010e060c1f1814d02d604b448e832100e2088c374832d005a01e449381090db2027400781550cc6021449280a306ee09ac01a856f07aa01fc3898213112a234431f881d1826016a01ac44507f2023401a8ab681471ba4405880d103e01fc1d1858f01b1027602e81b11222343c26488bf01e901e6038891d0036021c03c800f02aa027405b8924813b198c19686e90186163403f871310ca234446e88db103a028c3ea83a3074a2eac14982950522255c02d879d032a119c3b884f704ae04fc3bd400f923a0cb437489111a1e06dc10b8189020e003c3fe8783124a256c40e88d706de0e8c4e6809b013901e60d889111a1e01e204ec23505c6196c009407980e2060c03c841d04ca149a03cc217025e0cb437489250aa615042308b771626290443887fd100a1e0c082880b103a25c446b836f07460aac04d82e3196100b6001814d123a1ba40968223003623e40168927026a02941d0892509a2118403c81470b1a244410f866302a901e626880870db2000c0a6891d065a1ba402e81b10cc6244412a8308805b000c011812d0306106c0c040238006061c1908023013a08aa011c103025e000c0c3832101be029c0c1812b004601e422c821b0afa088c1f88425010e249c68781550762198c48e818d0dd20cb4085892503fa2fc43658087025e14ec0bf84cf01f200b413a8d9c80f3000c08180230b7a029c0c3832101fa01e437489270266021449280df073a0634043832d0db204bc09581830a7606dc36581fd08b22fc42128c5d08ea09ac0a7828d099e05646ed41338006029c0818079036204f44884079924e021c36c8109086624741d88911064a25f43fe895b15120dcc066853b00f103f605380030206249c04385bd02aa017448880c1021a041c3fe8805100621b4531894f01ee247436c81090a76074407e851d007211e41fb80dd0c55008e08180a700060f8c0a6812d123a008c09989271a1e14ec37480030362021c19686d9021201c42de817f08ea007c26c879f0a3a317c3b8887704e21e740f3816f039904ce001814d123a008c33186e9025a01c41f181030266021c015832d101624f440f896701ea0e8c3898911052a06c42c7805a8267029c49340238006040c01181551a1d008e001814d123a0f8c08180a70b7a04cc49380870056042436c832d1016204442e80fd0a32135c011814382aa2442011c93d0226008c52841338206029c29d89268207061c00181830206165c11088f88207000c0c381430266198c053812d02da23e411180a5074224940438103124d05b600180a7030e050c0968135029a2474374813311f2088c33180a507422494043892709a2118410f858d036205b20a1c183028602742cb41338266000a0a3c0a5074208644924135844614bc05288f88267061c19080df030622ec47c8147025a04cc12941138dd224f440f896712de0e94389819700b9036614a805a80f70f542a8402b87c605345068a88801f03fc08481d9124d003600b88f880070044043800312420d8c47c80f306e9000e00683a1003600ac00189110d9603b40fb850b0a1a0754102820d04e607142d2842d02f50036008892101b22494007807b024a106c0538b010a260034001891117e2044c289800d0836029c0928d710302089c0cd8135027208ec21441138d7e1aac165811280f7006c4978d71122e000c488807b0b1a072c493407b924e134433182690a6609040e5856f088a12ec03d42418db216f444c891d065a1ba423a814e843f2e94389400f801e24820c0c21f0af5003e492800f11f2006c015c017005505ee1f8817b0302063a09ac0a7024a0b2c11381350335040e081836713e5083e363892e841b0f5410941cb89a214cc331846117fd04d617f817900dd04a6165817b0395047e1d08134813b050c0c18061023e083c2be827913b20e2404e8341041a029c094423f8df2)) (q (ReplayFast.packedGroup 6 0x127c2558b110a11008e497800b007a001a010c00700ba002e003802300160ec448e400b8046000c003800b11f200e4497808715d20c740d88041124a1b2c015858703e6198c374871311ba1f5405a86d711a2061446b889511b2011400f86290412189c127845b0eee012c01086771622009c24881ba804f24bc2c386630dd21c4c46881f311ba1f5405a801f11b2082446b88950c52093c01086770eee236c44586d7030a07a424986990aaa12ec3d58027010100864af881d065a1b5c010863506ca08da015c003001623e401681270a8600aa016c0230006002c47c8039125e021c0038ae903621b5c2c386630dd21c4c46881850082249436581f311ba1f5405a84cf11ae225440e88d9065a0114015848f092218fc09b81bb0076007c3148209024a093c016402b8046000c00588f9007224bc043800715d20c740d886d70b0e198c374871311a206144ad8041124a1b2c0f988dd0faa02d446b88950f1a236400f86290412189c127845b0eee012c02686771622124c2aa85630f5600ac0c7404d92be207419686d7004218d4319823708f20dac0a4404b899e141c28784a30166144c0ce81730f5501162a180028083198c37480348073001c1e48022806f0d1c0ed40238016008c018c911010e24bc00d80930295008e00580070866000c011891104aa085c47c80870036024c045801f012207cc192897d026205dc02787fd007211e44ad895f01e2023a011c637000d003e48880870126154c54d400b8006001c007802303620ec44978587123a0c7433186e90e26234446b895f112a18a454a86270496249422d85110d9603b42a3815b0666249c005832913d5008e00783c9000d005612a858103be1a94011400f92220954003800300c2021c18e8ae9064a00dc0ef8925001e24bc331822d0b0e224444a830310da235c05987130d421ba448e814d1302296c03781390252063c35486b7024a16f403989270a5e132a007c91100060c94003831d15d200dc0ef892500c2095453983b70d8e03ec48e80410c521964032823f0e3a01a410e8a5b0086124c09b80150a2600c400784ff0d6a228c32b800901dd0056021806b124a349449381250192151c1218621065e0a3400a86c48083000c1928007063a2ba401b81df124a0954448889b103a257c4cb897d03de02cc06580bb008214bc2a3892708ea27ac06281510f3e0d944a1807d16710106363800715d20c74001832f008a32540324037864a085c0da863708b224bc06683e30cc608b40a5891d005e224444a86e9103a061446b83a3074a24fc3898295014215fc2f885830ef2009c3d5403180c20874052402d83220f8c11b4007800e2482013c95f13d621b440e847502a20cb4062836706ca146c28e86a109b217bc1d18b5308ca01f2006c04d097a12a2003c02700a20034001800703f2021c00d892f0eae198c016858711ba235c46d88350f1a2254445803111f2022c07988d31a0600dc3148627003e093c23f8a9d029100c64978663005a235c44a8031124a03b436581c5066e35d41b040318cc608e40164007800e23e4043839706e9001e01386c9015a00c449280ed03ee001c187884300a6012c020826c8097006c3648a73001a012c0ad83610d72066c3d6828080972fc41ac80af022a073c05840318006009c53980ad00360ef448e86c900a200340fc85810096016402d815b06c21ae45d881910336010409c82810f5a00c202dc0030496008c26784d100b601fa018c4e7000629cc364805100ea01e426281250322066c09c813702c2147c290806f0926057c04489ff00fe056c1b08031175d01fe3648a7304ba0d6411e4079803605a40b281bd00d601e41b08229051901e607f824b17e203ac08c892680eb3214262812502a6066a02cc07500a7210c0ee805905060a24029404b8b0202cc6fa80e5045e21ac43387d5129e082454a865d009501d6028800309ce0ef4364807500822ec4145836080eb006c4a28059037a10a40af816905f6131453f828c80b307740e9815e800f03b40018a73015a006c1de86c900ea19bc64a8a5508e2001c0ab80590d721a1c13d82fb032101d6539807880cb29cc38e85ad1b66127c0e44053815a1b2453983610d722ec4020815f051a27743478190804f244401388f900a200340018053125e01d404340539222014c4928193015a09540438d831006253c3fe895f10da256c1c986c714e618a4694820900ca196438e8db3026e01fc35a81250cae249c1d4853713d6063c13785bd17a2132a03fc191034a0f8c0bc8881061a03fc6454053810e244419281de80a301fc2f989211222009c47c800d12220954490807f14e602b404382471006253c02886c7036624a438e8659192a0fd402940519242021c1238803129e014203fc92f001a2484043800300ea226448e83e5065a1ba43ab8663127e234440e83a311ae225403f82b90c5101fe0438075113224741f2832d0dd21d5c331893f11a220741d18293052a0a4446b889511ba20d40f588db089208040f687870c52095c15f877502ea26e42c184bd08be1e9a03ac757122224cc12383250f06248c41888d70b0615cc648896a801b000c006892109d6070c05681af17ca29cc043801b122224cc09d891d00ea249436380798e3a16b46d981370d32127c03489450322063c092830c80eb) (ReplayFast.packedGroup 5 0xc003892f00020f24490400b810e002c49780030002248400380030ea2198c00689250d9603b40fb83b1123a048c493854719c5003600187510f85002e0018001124200dc00340098006000449081b1000f001c0058003010e1c1c00089210062244400186e3064a0034492831d0e0e00241d7811e80130024488400d8cc6033c4e6897319d1002e488892f00060004490800b076e247419386ef124a083c0088007010e006c1fd800d11f2024c060801903e623043fe8805103a078c3c4811700660e9414a81a302e6161401f8846801b000c04383fb12220c9c3778011000e095410b820703de02cc065800d0cca197404f8821112a213c31584cf08b614342a3892708ea1e7c5e8400d80061bbc01486291122225440e83a5013e065c22f800c801724bc0088911002a001e488800300022484043801b000e24bc005805504360084492814b04ca024c1d0892900f614246da81688043000c00089210016086c02a8911000e24bc3718663010e0c9418e8459019a0f8c48e80211122226c44a881d132e235c51f81bf19d2026c3898295017a03442bb894280431184331808280172444003892f0013000c3a88230800f000c00080768007002c01589110012008c00580070006008400d80b90182245c03687fd100a1e0c531878911ae05f401c80c103e6161c0ce82170dd202d42bc817301c2196c3bc818502821eaa004c021122223e401680070046002c001808700362494574831301ee247400481e5043a377410584510272063c2de80270cb21a6424f84ad091a12ac241812509ba151c29481b90a11009e37482170b0e1c4c46888dd11ae236c0c287d5112a222c69486270c52117c1258251004e0d340ce879902e205cc26087770f5614dc2fa40278b0e1ba438988d112be256c1928ae9042e15e405980bb004e1ddc13587b513d60442004cae901ee247437483250626249410b858708b20f8c09680710086002401786590cb6198401d87cd0ffa22446948041016605a451d852f0a8e03fc493847502fe317c13781c680830d541258251051a164c4bd81a1008e075a01dc6e9103a257c0c283a5074605c40b9816f053226e426d827113d500be37482170e2600bc46888d7103a22541d283a30c4e18a40b8816f08be037414c400995d20c4c22c812d0086059c0b583e30dd2161c01d865b0cc201044a68a510166092c4518027001209ea020c3250ffa200c4ad881d129e21d41d28d2904de164a01dc325042e15e408980b31016252c51d402d8016001c016803981ee2472016c0230282000a015c155000d009e189828d008604b422c8ddd02ba04e418081ff0d32))) (q (q (ReplayFast.packedGroup 4 0x124c00780111b1a14946a2811d03590046003800303c20fac0d682ff0421003e03d80030886034c0f086ad0d56350c0d6400d800e0894043801b02aa244447c8d0f09ce003c19280030dc6001c02e80f7001a030448e87fd100606a41fd895b103a253c0c48875074a34a4080826f02e6017a007c0070006017407b824502190036090805c8017000c0008921000e050c49284610006021c369800b0afe003447c801b0ea21b8c1a38553064a29bc5da886110d6196c33080631306265c2698233001d00360058925000e005c4888087064a15fc00187510dc6085c29e84610f8620a44c78bb90cb6198446b84d5112a08cc617400b925e001c0018001007a2482004c58f08be112c389400780120034008801f00061b3c0038019124a1b2c00a86e30cc6002c04383b1123a0cb41fd80490052225442786290c4e093c22d845f038e027c493881d00ae234403340198022000c00686e30cc600d40044011802a23e4003800b0442006449286cb0021006600381b1001a0094001401584ce000a008c3a101da05a407681f70409002e001800d0ea200244fb88dd0faa23444d1881d001623e404b858703e600044908007010e1b4c00883b1123a0fec05a86ed006606fc0d180bf0eee02640c2401180060034004800b11f21b8c3318034801b) (ReplayFast.packedGroup 3 0x21a007c003000224840038154801b0c9c00186ef000e0fec00e811705c608d400940098cc20022002c00304ce08940068087075e001c02e815501ee24741968911035e088422c83e30006018413f83a100f61b8c007892708ea004444888d11a5200142b787130cb6198400a89eb18be227c07f884b02c6071c11781f4802b0cb4138826f00262f445de40058742001c001844303c206b40d582fb09be00145ec84710d5a1ac428481f50382324a008c475065a000c3718007103a257c4c18a3f13d618cc26c84d70c8a09c413780e7021e33ec0658176801f0ebc1d0822100f6001c0d7845901ee018400182491176)) (q (ReplayFast.packedGroup 2 0x24a00ac003000224840038015007a24ba00ac007002e244400186e3010e0c9400980cf0b1a1184312817709a613541288259042a196c42f4013800e000c000805d12410036001800112420034003805c801b0034008c00700060004054400d923a08942c6800f1222033c4b785790ffa196c330881d001a) (q (ReplayFast.packedGroup 1 0x1d445e088d1103a268c008891d07f6038c08b819903f60e9433c8171021e0024455400589ce002c000c005124a0054006800300022484003801b02aa) (ReplayFast.packedGroup 0 0x6c48b800304ce001c01e800f12220c94001827f00260014000892f0dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295635 : (runProg 6 (evenMask 217) (s2295635,get4 s2295635 0) p2295635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h56 h58 h60 h84 h92 h94 h116 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2295635 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,Z778,Z1571,Z2463⟩,⟨⟨(R u7 Z343 7),Z3756,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u116 (R u84 Z1000 84) 116),(R (R u36 Z1839 36) u52 52),(R u120 Z2841 120)⟩,⟨⟨Z496,(R (R Z3977 u60 60) u124 124),Z496,Z496⟩,Z1177,Z2159,(R u121 Z3144 121)⟩,⟨Z635,Z1385,Z2342,Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,Z803,Z1594,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z405 1),Z3787,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1051,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z531,(R (R Z4076 u60 60) u124 124),Z531,Z531⟩,(R u120 Z1228 120),Z2203,Z3213⟩,⟨(R Z677 u30 30),(R Z1468 u30 30),Z2366,Z3386⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3658,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u65 Z849 65),Z1624,(R u37 Z2703 37)⟩,⟨⟨Z452,Z3837,Z452,Z452⟩,Z1083,(R u36 Z2029 36),(R u121 Z2942 121)⟩,⟨Z567,(R u121 Z1277 121),(R u36 Z2238 36),Z3257⟩,⟨(R u7 Z716 7),(R u94 Z1535 94),Z2385,Z3437⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3707,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z901 84),(R u50 (R u36 Z1726 36) 50),(R u50 Z2770 50)⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,(R u7 Z1139 7),(R u121 Z2100 121),Z3105⟩,⟨Z594,(R Z1338 u92 92),(R u37 Z2294 37),(R u120 Z3298 120)⟩,⟨(R u71 Z751 71),(R u94 Z1551 94),Z2427,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1580,Z2472⟩,⟨⟨(R u71 Z362 71),Z3760,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1008 84),(R u37 Z1876 37),(R u120 Z2888 120)⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R (R Z1205 u20 20) u56 56),Z2165,Z3161⟩,⟨(R Z646 u69 69),(R Z1389 u92 92),Z2346,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,Z1600,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1060,Z1931,(R u121 Z2930 121)⟩,⟨⟨(R Z541 u67 67),Z4146,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1244 57),(R Z2220 u99 99),Z3231⟩,⟨(R u94 Z690 94),(R u94 Z1475 94),Z2370,Z3401⟩⟩,⟨⟨⟨Z261,Z3666,Z261,Z261⟩,Z859,(R Z1630 u30 30),(R u101 Z2732 101)⟩,⟨⟨Z456,Z3854,Z456,Z456⟩,Z1092,(R u120 Z2053 120),(R u121 Z2979 121)⟩,⟨Z571,Z1290,Z2256,Z3261⟩,⟨(R u7 Z723 7),(R u94 Z1539 94),Z2394,Z3446⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3713,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z915 u114 114),Z1730,(R Z2777 u56 56)⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,(R u7 Z1146 7),Z2122,(R u57 Z3112 57)⟩,⟨(R Z598 u92 92),Z1352,(R u101 Z2313 101),(R u120 Z3305 120)⟩,⟨Z761,Z1556,(R Z2434 u103 103),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,Z795,Z1584,Z2477⟩,⟨⟨(R u71 Z369 71),Z3775,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1025,(R u101 Z1901 101),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R Z515 u3 3),(R (R Z4031 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u120 Z1217 120),Z2169,(R (R Z3181 u30 30) u58 58)⟩,⟨(R Z651 u69 69),Z1393,Z2351,Z3351⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,(R u1 Z814 1),Z1605,(R u51 Z2613 51)⟩,⟨⟨Z436,Z3809,Z436,Z436⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u121 Z2934 121)⟩,⟨⟨Z547,(R (R Z4166 u60 60) u124 124),Z547,Z547⟩,(R u57 Z1251 57),Z2224,Z3235⟩,⟨(R u94 Z697 94),(R u94 Z1527 94),Z2374,Z3424⟩⟩,⟨⟨⟨Z284,Z3675,Z284,Z284⟩,(R u50 Z873 50),(R u94 Z1635 94),(R u101 Z2742 101)⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R u94 Z1104 94),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨Z576,(R (R Z1311 u30 30) u58 58),(R (R Z2274 u100 100) u124 124),Z3267⟩,⟨(R u71 Z736 71),(R u94 Z1543 94),Z2409,Z3454⟩⟩,⟨⟨⟨Z334,Z3719,Z334,Z334⟩,(R u51 Z935 51),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u120 Z2794 120)⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,(R u71 Z1158 71),(R Z2140 u58 58),(R u57 Z3123 57)⟩,⟨Z605,Z1364,Z2330,Z3319⟩,⟨Z770,Z1560,Z2447,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3585,(R u1 Z43 1),(R u1 Z43 1)⟩,Z799,Z1589,Z2484⟩,⟨⟨(R u1 Z396 1),Z3782,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1038,(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨⟨Z523,Z4056,Z523,Z523⟩,(R u120 Z1224 120),Z2193,(R u94 Z3200 94)⟩,⟨Z665,Z1406,Z2359,Z3375⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3652,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u65 Z840 65),Z1613,(R (R u51 (R Z2618 u49 49) 51) u52 52)⟩,⟨⟨Z444,Z3824,Z444,Z444⟩,Z1077,Z1957,(R u121 Z2938 121)⟩,⟨Z551,(R u121 Z1270 121),Z2230,Z3247⟩,⟨(R u7 Z707 7),(R u94 Z1531 94),Z2379,Z3432⟩⟩,⟨⟨⟨Z288,Z3696,Z288,Z288⟩,(R u50 Z884 50),(R Z1657 u92 92),Z2753⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,Z1129,(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨Z583,(R u94 Z1319 94),(R u37 Z2281 37),(R (R Z3285 u56 56) u60 60)⟩,⟨(R u71 Z745 71),(R u94 Z1547 94),Z2415,Z3469⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3746,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z948 84),(R u36 Z1822 36),(R u51 Z2817 51)⟩,⟨⟨Z488,(R (R Z3957 u60 60) u124 124),Z488,Z488⟩,(R u71 Z1171 71),Z2144,(R u121 Z3137 121)⟩,⟨(R Z625 u5 5),Z1378,Z2336,Z3324⟩,⟨Z774,Z1565,Z2459,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3568,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z780,Z1572,Z2465⟩,⟨⟨(R u7 Z344 7),Z3757,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1002 84),(R (R u36 Z1841 36) u52 52),Z2847⟩,⟨⟨Z497,Z4000,Z497,Z497⟩,Z1182,Z2161,(R u121 Z3149 121)⟩,⟨Z637,Z1386,Z2343,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,Z804,Z1595,(R (R (R Z2537 u97 97) u114 114) u115 115)⟩,⟨⟨Z410,Z3789,Z410,Z410⟩,Z1054,(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨⟨Z535,Z4132,Z535,Z535⟩,Z1235,(R Z2217 u99 99),Z3214⟩,⟨(R Z678 u30 30),(R Z1469 u30 30),Z2367,Z3388⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3661,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u65 Z851 65),(R Z1627 u30 30),(R u37 Z2710 37)⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,Z1086,(R (R Z2035 u39 39) u56 56),(R u121 Z2944 121)⟩,⟨Z568,(R u121 Z1279 121),(R u36 Z2241 36),Z3258⟩,⟨(R u7 Z719 7),(R u94 Z1536 94),Z2388,Z3439⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3708,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z902 84),(R u36 Z1727 36),(R u50 Z2771 50)⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R u7 Z1141 7),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R Z595 u92 92),Z1341,(R u101 Z2304 101),(R u120 Z3299 120)⟩,⟨Z754,Z1553,(R Z2430 u103 103),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3574,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z790,Z1581,Z2473⟩,⟨⟨(R u71 Z365 71),Z3762,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u116 (R u84 Z1012 84) 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨Z509,Z4017,Z509,Z509⟩,(R u84 Z1209 84),Z2166,Z3166⟩,⟨(R Z647 u69 69),(R Z1390 u92 92),Z2347,Z3338⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,Z1601,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z424 65),Z3805,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1062,(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨(R Z544 u67 67),(R (R Z4150 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u57 Z1245 57),(R Z2221 u99 99),Z3232⟩,⟨(R u94 Z694 94),(R u94 Z1476 94),Z2371,Z3403⟩⟩,⟨⟨⟨Z264,Z3668,Z264,Z264⟩,Z864,Z1631,(R u101 Z2736 101)⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,Z1095,(R u120 Z2057 120),(R u121 Z2982 121)⟩,⟨Z572,Z1291,Z2262,Z3262⟩,⟨(R u7 Z725 7),(R u94 Z1540 94),Z2401,Z3449⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3715,(R u71 Z321 71),(R u71 Z321 71)⟩,Z917,(R u50 Z1732 50),(R u120 Z2781 120)⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,(R u7 Z1148 7),Z2124,(R u57 Z3116 57)⟩,⟨Z599,Z1358,(R u101 Z2317 101),(R u120 Z3310 120)⟩,⟨Z764,Z1557,Z2435,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,Z796,Z1585,Z2479⟩,⟨⟨Z386,Z3776,Z386,Z386⟩,Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R Z519 u3 3),Z4034,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u84 Z1219 84),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨Z652,Z1395,Z2353,Z3359⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,(R u1 Z817 1),Z1606,(R (R u51 (R Z2615 u49 49) 51) u52 52)⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,(R Z1073 u69 69),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z548,(R u57 Z1253 57),(R u36 Z2225 36),Z3236⟩,⟨(R u94 Z698 94),(R u94 Z1528 94),Z2375,Z3425⟩⟩,⟨⟨⟨Z285,Z3677,Z285,Z285⟩,Z881,(R u94 Z1636 94),(R u101 Z2745 101)⟩,⟨⟨Z461,Z3874,Z461,Z461⟩,(R u94 Z1111 94),(R u57 Z2070 57),(R u57 Z3012 57)⟩,⟨Z577,(R Z1312 u58 58),(R (R Z2275 u100 100) u124 124),Z3268⟩,⟨(R u71 Z739 71),(R u94 Z1544 94),Z2411,Z3456⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3721,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z938 u3 3) u20 20),(R (R (R Z1762 u97 97) u100 100) u114 114),(R u120 Z2795 120)⟩,⟨⟨Z485,Z3943,Z485,Z485⟩,(R u71 Z1163 71),(R Z2141 u58 58),(R u57 Z3124 57)⟩,⟨Z609,Z1365,Z2332,Z3321⟩,⟨Z771,Z1562,Z2456,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3586,(R u1 Z44 1),(R u1 Z44 1)⟩,Z800,Z1590,Z2485⟩,⟨⟨(R u1 Z398 1),Z3783,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1041,(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨Z525,Z4057,Z525,Z525⟩,(R u84 Z1225 84),Z2194,(R u94 Z3204 94)⟩,⟨(R Z673 u30 30),(R (R Z1418 u20 20) u60 60),Z2361,Z3382⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3653,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u65 Z843 65),Z1614,(R (R u51 Z2619 51) u52 52)⟩,⟨⟨Z446,Z3830,Z446,Z446⟩,Z1079,Z2011,(R u121 Z2939 121)⟩,⟨Z554,(R u121 Z1271 121),(R u36 Z2232 36),Z3251⟩,⟨(R u7 Z710 7),(R u94 Z1532 94),Z2381,Z3433⟩⟩,⟨⟨⟨Z289,Z3701,Z289,Z289⟩,(R u84 Z891 84),Z1712,(R u50 Z2758 50)⟩,⟨⟨Z470,Z3878,Z470,Z470⟩,(R u7 Z1132 7),(R Z2086 u33 33),(R u121 Z3037 121)⟩,⟨Z587,(R u94 Z1320 94),(R u37 Z2285 37),(R u120 Z3292 120)⟩,⟨(R u71 Z746 71),(R u94 Z1548 94),Z2418,Z3471⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3752,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z969 u67 67) u115 115),(R u36 Z1825 36),(R u51 Z2824 51)⟩,⟨⟨Z489,Z3961,Z489,Z489⟩,(R u71 Z1172 71),Z2154,(R u121 Z3138 121)⟩,⟨Z626,Z1379,Z2339,Z3325⟩,⟨Z775,Z1566,Z2460,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,Z785,Z1577,Z2466⟩,⟨⟨Z360,Z3758,Z360,Z360⟩,(R u116 (R u84 Z1003 84) 116),(R (R u36 Z1842 36) u52 52),(R (R Z2858 u103 103) u115 115)⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1184,Z2162,(R u121 Z3150 121)⟩,⟨Z638,Z1387,Z2344,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,Z805,Z1597,(R u50 Z2560 50)⟩,⟨⟨(R u65 Z415 65),Z3791,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z538,(R (R Z4137 u60 60) u124 124),Z538,Z538⟩,(R u57 Z1239 57),(R Z2218 u99 99),Z3219⟩,⟨(R u94 Z681 94),(R Z1470 u30 30),Z2368,Z3390⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3663,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u65 Z853 65),(R Z1628 u30 30),(R u37 Z2716 37)⟩,⟨⟨Z454,Z3840,Z454,Z454⟩,Z1088,(R u120 Z2051 120),(R u121 Z2945 121)⟩,⟨Z569,(R u121 Z1280 121),Z2250,Z3259⟩,⟨(R u7 Z720 7),(R u94 Z1537 94),Z2389,Z3443⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3710,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z904 84),(R u50 (R u36 Z1728 36) 50),(R u50 Z2772 50)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R u7 Z1143 7),(R u121 Z2106 121),(R u57 Z3110 57)⟩,⟨(R Z596 u92 92),Z1346,(R u101 Z2307 101),Z3300⟩,⟨Z758,Z1554,(R Z2432 u103 103),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,Z791,Z1582,Z2474⟩,⟨⟨(R u71 Z367 71),Z3763,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1891 101),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,(R u84 Z1213 84),Z2167,(R Z3179 u58 58)⟩,⟨(R Z649 u69 69),(R Z1391 u92 92),Z2348,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,Z1602,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u65 Z428 65),Z3806,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1067,(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨⟨(R Z545 u67 67),Z4151,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1248 57),(R Z2222 u99 99),Z3233⟩,⟨(R u94 Z695 94),(R u94 Z1481 94),Z2372,Z3412⟩⟩,⟨⟨⟨Z267,Z3670,Z267,Z267⟩,Z869,(R Z1632 u30 30),(R u101 Z2738 101)⟩,⟨⟨Z458,Z3866,Z458,Z458⟩,(R Z1097 u30 30),(R (R Z2059 u100 100) u103 103),Z2999⟩,⟨Z573,Z1302,(R (R Z2270 u100 100) u124 124),Z3263⟩,⟨Z728,(R u94 Z1541 94),(R Z2406 u39 39),Z3451⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3716,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u51 Z930 51),Z1756,(R u120 Z2783 120)⟩,⟨⟨Z482,Z3889,Z482,Z482⟩,(R u7 Z1149 7),Z2126,(R u57 Z3117 57)⟩,⟨Z600,Z1362,Z2325,Z3317⟩,⟨Z768,Z1558,Z2439,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3581,(R u1 Z41 1),(R u1 Z41 1)⟩,Z797,Z1586,Z2482⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1032,Z1905,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R u84 Z1220 84),Z2183,(R (R Z3184 u30 30) u58 58)⟩,⟨Z654,Z1397,Z2356,Z3372⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3619,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u1 Z823 1),Z1611,(R (R u51 (R Z2616 u49 49) 51) u52 52)⟩,⟨⟨Z441,Z3820,Z441,Z441⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨Z549,(R u121 Z1265 121),Z2227,Z3237⟩,⟨Z700,(R u94 Z1529 94),Z2377,Z3427⟩⟩,⟨⟨⟨Z286,Z3689,Z286,Z286⟩,(R u50 Z882 50),Z1641,(R u101 Z2746 101)⟩,⟨⟨Z462,Z3875,Z462,Z462⟩,(R u94 Z1119 94),(R u57 Z2074 57),(R u57 (R u51 Z3013 51) 57)⟩,⟨Z579,(R (R Z1313 u30 30) u58 58),Z2276,Z3274⟩,⟨(R u71 Z740 71),(R u94 Z1545 94),Z2412,Z3458⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3722,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z944 84),(R u51 (R u36 Z1773 36) 51),(R Z2804 u114 114)⟩,⟨⟨Z486,Z3944,Z486,Z486⟩,(R u71 Z1167 71),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨Z618,Z1366,Z2333,Z3322⟩,⟨Z772,Z1563,Z2457,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,Z801,Z1591,Z2486⟩,⟨⟨(R u1 Z402 1),Z3784,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1046 u5 5),(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨Z526,(R (R Z4062 u60 60) u124 124),Z526,Z526⟩,(R u120 (R u84 Z1226 84) 120),Z2195,Z3205⟩,⟨(R Z675 u30 30),Z1447,Z2362,Z3384⟩⟩,⟨⟨⟨Z178,Z3654,Z178,Z178⟩,(R u65 Z845 65),Z1615,(R u51 (R Z2620 u49 49) 51)⟩,⟨⟨Z450,Z3833,Z450,Z450⟩,Z1080,(R u36 Z2022 36),(R u121 Z2940 121)⟩,⟨Z560,(R u121 Z1274 121),(R u36 Z2234 36),Z3252⟩,⟨(R u7 Z713 7),(R u94 Z1533 94),Z2382,Z3434⟩⟩,⟨⟨⟨Z293,Z3703,Z293,Z293⟩,(R u84 Z892 84),(R u36 Z1723 36),(R u50 Z2760 50)⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨Z590,Z1322,(R u37 Z2290 37),Z3293⟩,⟨(R u71 Z748 71),(R u94 Z1549 94),Z2420,Z3477⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3753,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z997 84),(R u36 Z1827 36),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z492,Z3964,Z492,Z492⟩,(R u71 Z1174 71),Z2155,(R u121 Z3142 121)⟩,⟨Z629,Z1381,Z2340,Z3327⟩,⟨Z776,Z1568,Z2461,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,Z787,Z1579,Z2468⟩,⟨⟨(R u71 Z361 71),Z3759,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u116 (R u84 Z1006 84) 116),(R (R u36 Z1843 36) u52 52),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z500,(R (R Z4014 u60 60) u124 124),Z500,Z500⟩,Z1196,Z2164,Z3158⟩,⟨Z641,(R Z1388 u92 92),Z2345,Z3336⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,Z806,Z1598,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z421 65),Z3792,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1058,(R u37 Z1915 37),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R Z540 u67 67),(R (R Z4144 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1242 57),Z2219,Z3225⟩,⟨(R u94 Z688 94),(R Z1472 u30 30),Z2369,Z3393⟩⟩,⟨⟨⟨Z247,Z3665,Z247,Z247⟩,(R u65 Z856 65),(R Z1629 u30 30),(R Z2722 u49 49)⟩,⟨⟨Z455,Z3841,Z455,Z455⟩,Z1089,Z2052,(R u121 Z2978 121)⟩,⟨Z570,Z1288,Z2253,Z3260⟩,⟨(R u7 Z722 7),(R u94 Z1538 94),Z2392,Z3445⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3712,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z907,(R u50 Z1729 50),Z2773⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,(R u7 Z1145 7),Z2117,(R u57 Z3111 57)⟩,⟨(R Z597 u92 92),Z1349,(R u101 Z2310 101),(R u120 Z3304 120)⟩,⟨Z759,Z1555,(R Z2433 u103 103),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,Z794,Z1583,Z2476⟩,⟨⟨(R u71 Z368 71),Z3764,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1023,(R u101 Z1892 101),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R Z514 u3 3),Z4026,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 (R u84 Z1215 84) 120),Z2168,(R (R Z3180 u30 30) u58 58)⟩,⟨(R Z650 u69 69),(R Z1392 u92 92),Z2349,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,Z811,Z1603,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z430 65),Z3808,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1070 u69 69),(R u101 Z1936 101),(R u121 Z2933 121)⟩,⟨⟨Z546,(R (R Z4165 u60 60) u124 124),Z546,Z546⟩,(R u57 Z1250 57),Z2223,Z3234⟩,⟨Z696,Z1499,Z2373,Z3413⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3674,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u50 Z871 50),(R u94 Z1634 94),(R u101 Z2740 101)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R Z1102 u30 30),Z2064,(R u57 (R u51 Z3010 51) 57)⟩,⟨Z574,(R (R Z1310 u30 30) u58 58),(R (R Z2273 u100 100) u124 124),Z3264⟩,⟨(R u71 Z733 71),(R u94 Z1542 94),(R Z2408 u39 39),Z3452⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3718,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u51 Z932 51),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u120 Z2793 120)⟩,⟨⟨Z483,Z3941,Z483,Z483⟩,Z1151,(R Z2138 u58 58),(R u57 Z3118 57)⟩,⟨Z602,Z1363,Z2329,Z3318⟩,⟨Z769,Z1559,Z2443,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3582,(R u1 Z42 1),(R u1 Z42 1)⟩,Z798,Z1588,Z2483⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1034,(R u37 Z1906 37),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z522,(R (R Z4047 u60 60) u124 124),Z522,Z522⟩,(R u120 (R u84 Z1221 84) 120),Z2191,(R u94 Z3193 94)⟩,⟨Z659,Z1400,Z2358,Z3373⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3620,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z833 u49 49),Z1612,(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨Z443,Z3823,Z443,Z443⟩,Z1076,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨Z550,(R u121 Z1268 121),(R u36 Z2228 36),Z3241⟩,⟨Z705,(R u94 Z1530 94),Z2378,Z3430⟩⟩,⟨⟨⟨Z287,Z3690,Z287,Z287⟩,(R u50 Z883 50),(R u94 Z1648 94),Z2748⟩,⟨⟨Z467,Z3876,Z467,Z467⟩,Z1125,(R u57 Z2076 57),(R u57 (R u51 Z3014 51) 57)⟩,⟨Z581,(R (R Z1314 u30 30) u58 58),(R u37 Z2278 37),Z3280⟩,⟨(R u71 Z742 71),(R u94 Z1546 94),Z2414,Z3467⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3724,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z945 84),(R u36 Z1819 36),Z2806⟩,⟨⟨Z487,Z3945,Z487,Z487⟩,(R u71 Z1169 71),(R Z2143 u58 58),(R u121 Z3136 121)⟩,⟨(R Z621 u5 5),Z1367,Z2335,Z3323⟩,⟨Z773,Z1564,Z2458,Z3547⟩⟩⟩,⟨⟨⟨⟨Z61,Z3591,Z61,Z61⟩,Z802,Z1592,Z2487⟩,⟨⟨(R u1 Z404 1),Z3786,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1050,(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R u120 (R u84 Z1227 84) 120),Z2197,Z3211⟩,⟨(R Z676 u30 30),Z1462,Z2365,Z3385⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3656,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u65 Z847 65),Z1616,Z2700⟩,⟨⟨Z451,Z3835,Z451,Z451⟩,Z1082,Z2026,(R u121 Z2941 121)⟩,⟨Z564,(R u121 Z1276 121),Z2236,Z3255⟩,⟨(R u7 Z714 7),(R u94 Z1534 94),Z2383,Z3436⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3706,(R Z296 u69 69),(R Z296 u69 69)⟩,Z895,(R u50 (R u36 Z1724 36) 50),Z2762⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨(R Z593 u92 92),(R u94 Z1331 94),(R u37 Z2291 37),Z3294⟩,⟨(R u71 Z749 71),(R u94 Z1550 94),Z2424,Z3479⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z999 84),(R u36 Z1831 36),(R u120 Z2834 120)⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,(R u71 Z1175 71),Z2156,(R u121 Z3143 121)⟩,⟨Z631,Z1384,Z2341,Z3328⟩,⟨Z777,Z1569,Z2462,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295635 ok2295635)
